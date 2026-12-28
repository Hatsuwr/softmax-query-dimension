module

public import P09Y.Comparison

@[expose] public section

/-! Algebra between the slope and the quotient in the last case of the odd balance lemma.
Inputs are the two logits s+d and s-d with the common scale removed.
No optimality, multiplicity or variational claims are formalized here. -/
noncomputable section
open Real P09X P09Y
namespace P09Z

def L (s d h u v : ℝ) :=
   u*(1-v^2)*(s+h*d) + v*(1-u^2)*(d+h*s)

def P (h u v b : ℝ) :=
   b*(1-u^2*v^2) + (1-h*u*v)*(1-u^2)*(1-v^2)

def dd (s d h u v b : ℝ) :=
   (1-v^2)*(s+h*d*u^2) + b*(s-d*u*v)

def nn (s d h u v b : ℝ) :=
   d*v*((1-u^2)*(s*(1-v^2)*((1-v/d)/v^2)+u+h*s*u*(1-(1-v/d)/v^2)*v)
          + b*(s*((1-v/d)/v^2)+u-s*u^2))

def meanF (s d u v a : ℝ) :=
   ((u+v+a*(s+d))/(1+u*v)+(u-v+a*(s-d))/(1-u*v))/2

def gap (s d u v a : ℝ) := (u+a*s*d/v)/meanF s d u v a - 1

theorem L_pos {s d h u v : ℝ} (hd : 0 < d) (hs : d < s)
    (hh : |h| < 1) (hv : 0 < v) (hu : v < u) (hu' : u < 1) : 0 < L s d h u v := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  have h₁ : 0 < 1-u*v := sub_pos.mpr
    ((mul_lt_of_lt_one_left hv hu').trans (hu.trans hu'))
  have h₂ : 0 < 1+u*v := by have := hv.trans hu; positivity
  have e : 2*L s d h u v =
      (1+h)*(s+d)*(u+v)*(1-u*v)+(1-h)*(s-d)*(u-v)*(1+u*v) := by unfold L;ring
  have a : 0 < 1+h := by linarith
  have b := sub_pos.mpr hr
  have c := sub_pos.mpr hs
  have f := sub_pos.mpr hu
  have hp := hd.trans hs
  have up := hv.trans hu
  have z : 0 < 2*L s d h u v := by rw [e]; positivity
  linarith only [z]

set_option maxHeartbeats 1100000 in
theorem product_mean {s d h u v b : ℝ} (hl : 0 < L s d h u v)
    (hm : 0 < 1-u*v) (hp : 0 < 1+u*v) :
    meanF s d u v (P h u v b / L s d h u v) * L s d h u v = dd s d h u v b := by
  unfold meanF
  field_simp
  unfold P L dd
  ring

set_option maxHeartbeats 1100000 in
theorem product_gap {s d h u v b : ℝ} (hl : 0 < L s d h u v)
    (hd : 0 < d) (hv : 0 < v) :
    (u + P h u v b / L s d h u v * s*d/v) * L s d h u v - dd s d h u v b =
      nn s d h u v b := by
  unfold nn
  field_simp
  unfold P L dd
  ring

def coeff (β s d h : ℝ) :=
  P h (tanh s) (tanh d) (β/(cosh s*cosh d)) / L s d h (tanh s) (tanh d)

def profileJ (β s d h : ℝ) := gap s d (tanh s) (tanh d) (coeff β s d h)

theorem d_scale {s d : ℝ} (hs : 0 < s) (h β : ℝ) :
    dd s d h (tanh s) (tanh d) (β/(cosh s*cosh d)) =
      (D₀ s d h + β*D₁ s d)*(s/(cosh s*cosh d)) := by
  have cs := cosh_pos s
  have cd := cosh_pos d
  unfold dd D₀ D₁ U
  rw [slope_eq d]
  field_simp

set_option maxHeartbeats 1100000 in
theorem n_scale {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (h β : ℝ) :
    nn s d h (tanh s) (tanh d) (β/(cosh s*cosh d)) =
      d*tanh d*(N₀ s d h + β*N₁ s d)*(s/(cosh s*cosh d)) := by
  have cs := cosh_pos s
  have cd := cosh_pos d
  have td := P09X.tanh_pos hd
  unfold nn N₀ N₁ r ell V W U
  rw [slope_eq d, slope_eq s]
  field_simp

theorem identify {s d h β : ℝ} (p : Region s d) (hh : |h| < 1) (hb : 0 ≤ β) :
    profileJ β s d h = J β s d h := by
  have hs := s_pos p
  have hd := p.dpos
  have hu := P09X.tanh_pos hs
  have hv := P09X.tanh_pos hd
  have hl := L_pos hd p.gt hh hv (tanh_strict p.gt) (tanh_lt_one s)
  have hm : 0 < 1 - tanh s*tanh d :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hv (tanh_lt_one s)).trans (tanh_lt_one d))
  have hp : 0 < 1 + tanh s*tanh d := by positivity
  have dpos := D₀_pos p hh
  have dpos' := D₁_pos p
  have cs := cosh_pos s
  have cd := cosh_pos d
  have m := product_mean (b := β/(cosh s*cosh d)) hl hm hp
  rw [d_scale hs] at m
  have n := product_gap (b := β/(cosh s*cosh d)) hl hd hv
  rw [d_scale hs,n_scale hs hd] at n
  unfold profileJ gap coeff J
  rw [← mul_div_mul_right _ _ hl.ne',m,div_sub_one (by positivity)]
  rw [n,mul_div_mul_right _ _ (by positivity),mul_div_assoc]

def fromLevels (s d h β u v c : ℝ) :=
  c * ((2*β + (1+h)*c/(1+u*v)+(1-h)*c/(1-u*v)) /
    ((1+h)*(s+d)*(u+v)/(1+u*v)+(1-h)*(s-d)*(u-v)/(1-u*v)))

set_option maxHeartbeats 900000 in
theorem coeff_eq {s d h β : ℝ} (p : Region s d) (hh : |h| < 1) :
    fromLevels s d h β (tanh s) (tanh d) (1/(cosh s*cosh d)) = coeff β s d h := by
  have hs := s_pos p
  have hd := p.dpos
  have hu := P09X.tanh_pos hs
  have hv := P09X.tanh_pos hd
  have hl := L_pos hd p.gt hh hv (tanh_strict p.gt) (tanh_lt_one s)
  have hm : 0 < 1 - tanh s*tanh d :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hv (tanh_lt_one s)).trans (tanh_lt_one d))
  have hp : 0 < 1 + tanh s*tanh d := by positivity
  have cs := cosh_pos s
  have cd := cosh_pos d
  have e : (1+h)*(s+d)*(tanh s+tanh d)/(1+tanh s*tanh d) +
      (1-h)*(s-d)*(tanh s-tanh d)/(1-tanh s*tanh d) =
        2 * L s d h (tanh s) (tanh d) / ((1+tanh s*tanh d)*(1-tanh s*tanh d)) := by
    field_simp
    unfold L
    ring
  unfold fromLevels coeff P
  rw [e, slope_eq s, slope_eq d]
  field_simp
  ring

def endpointJ (β s d h : ℝ) :=
  gap s d (tanh s) (tanh d)
    (fromLevels s d h β (tanh s) (tanh d) (1/(cosh s*cosh d)))

theorem endpoint_eq {s d h β : ℝ} (p : Region s d) (hh : |h| < 1) (hb : 0 ≤ β) :
    endpointJ β s d h = J β s d h := by
  unfold endpointJ
  rw [coeff_eq p hh]
  exact identify p hh hb

theorem endpoint_order {sY dY sX dX h β : ℝ}
    (hp : 0 < h) (hh : h < 1) (hb : 0 ≤ β)
    (hd : 0 < dY) (hsY : dY < sY) (hsX : dX < sX) (hy : dY < dX)
    (he : sY^2 + dY^2 - 2*h*sY*dY = sX^2 + dX^2 + 2*h*sX*dX)
    (region : V dY ≤ U sY) :
    endpointJ β sY dY (-h) < endpointJ β sX dX h := by
  have py : Region sY dY := ⟨hd,hsY,region⟩
  have x := hd.trans hy
  have y := hd.trans hsY
  have sx := x.trans hsX
  have e : sX ≤ sY := by
    by_contra! ht
    have a : 0 < 2*h*sX*dX := by positivity
    have b : 0 < 2*h*sY*dY := by positivity
    nlinarith [sq_lt_sq' (by linarith : -dX < dY) hy,
      sq_lt_sq' (by linarith : -sX < sY) ht]
  have px := advance py e hy.le hsX
  rw [endpoint_eq py (by rwa [abs_neg,abs_of_pos hp]) hb,
    endpoint_eq px (by rwa [abs_of_pos hp]) hb]
  exact rebalancing_quotient hp hh hb hd hsY hsX hy he region

/-- The quotient from the two logit levels. We evaluate F/λ and f directly
at each logit. Both halves in the formula for A have been cleared. -/
def A (β s d h : ℝ) :=
  (2*β+(1+h)/cosh (s+d)+(1-h)/cosh (s-d)) /
    ((1+h)*(s+d)*tanh (s+d)+(1-h)*(s-d)*tanh (s-d))
def F (a p : ℝ) := cosh p + a*p^2/2
def f (a p : ℝ) := tanh p + a*p/cosh p
def original (β s d h : ℝ) :=
  let a := A β s d h
  ((F a (s+d)-F a (s-d))/(sinh (s+d)-sinh (s-d))) /
    ((f a (s+d)+f a (s-d))/2) - 1

theorem conversions {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    tanh (s+d) = (tanh s + tanh d)/(1+tanh s*tanh d) ∧
    tanh (s-d) = (tanh s - tanh d)/(1-tanh s*tanh d) ∧
    cosh (s+d) = cosh s*cosh d*(1+tanh s*tanh d) ∧
    cosh (s-d) = cosh s*cosh d*(1-tanh s*tanh d) := by
  have cs := cosh_pos s
  have cd := cosh_pos d
  have hu := P09X.tanh_pos hs
  have hv := P09X.tanh_pos hd
  have hm : 0 < 1 - tanh s*tanh d :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hv (tanh_lt_one s)).trans (tanh_lt_one d))
  have hp : 0 < 1 + tanh s*tanh d := by positivity
  have ep : cosh (s+d) = cosh s*cosh d*(1+tanh s*tanh d) := by
    rw [cosh_add,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh d]
    field_simp
  have em : cosh (s-d) = cosh s*cosh d*(1-tanh s*tanh d) := by
    rw [cosh_sub,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh d]
    field_simp
  refine ⟨?_,?_,ep,em⟩
  · rw [tanh_eq_sinh_div_cosh (s+d),ep,sinh_add,← div_div]
    congr 1
    rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh d]
    field_simp
  · rw [tanh_eq_sinh_div_cosh (s-d),em,sinh_sub,← div_div]
    congr 1
    rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh d]
    field_simp

theorem original_eq {s d h β : ℝ} (hs : 0 < s) (hd : 0 < d) :
    original β s d h = endpointJ β s d h := by
  obtain ⟨tp,tm,cp,cm⟩ := conversions hs hd
  have cs := cosh_pos s
  have cd := cosh_pos d
  have sd := P09X.sinh_pos hd
  have hu := P09X.tanh_pos hs
  have hv := P09X.tanh_pos hd
  have hm : 0 < 1 - tanh s*tanh d :=
    sub_pos.mpr ((mul_lt_of_lt_one_left hv (tanh_lt_one s)).trans (tanh_lt_one d))
  have hp : 0 < 1 + tanh s*tanh d := by positivity
  have co : fromLevels s d h β (tanh s) (tanh d) (1/(cosh s*cosh d)) =
      A β s d h / (cosh s*cosh d) := by
    unfold fromLevels A
    rw [cp,cm,tp,tm]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc]
    ring
  have sec (a : ℝ) : (F a (s+d)-F a (s-d))/(sinh (s+d)-sinh (s-d)) =
      tanh s + (a/(cosh s*cosh d))*s*d/tanh d := by
    unfold F
    rw [cosh_add,cosh_sub,sinh_add,sinh_sub,tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh d]
    ring_nf
    field_simp
  have av (a : ℝ) : (f a (s+d)+f a (s-d))/2 =
      meanF s d (tanh s) (tanh d) (a/(cosh s*cosh d)) := by
    unfold f meanF
    rw [tp,tm,cp,cm]
    field_simp
  unfold original endpointJ gap
  dsimp only
  rw [co,sec,av]

theorem logit_order {sY dY sX dX h β : ℝ}
    (hp : 0 < h) (hh : h < 1) (hb : 0 ≤ β)
    (hd : 0 < dY) (hsY : dY < sY) (hsX : dX < sX) (hy : dY < dX)
    (he : sY^2 + dY^2 - 2*h*sY*dY = sX^2 + dX^2 + 2*h*sX*dX)
    (region : V dY ≤ U sY) :
    original β sY dY (-h) < original β sX dX h := by
  have x := hd.trans hy
  have y := hd.trans hsY
  have sx := x.trans hsX
  rw [original_eq y hd, original_eq sx x]
  exact endpoint_order hp hh hb hd hsY hsX hy he region

end P09Z
