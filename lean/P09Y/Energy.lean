module

public import P09X.Legs

@[expose] public section

/-! Coordinates for the rebalancing argument. The energy parameter E is T².
Eliminating h affects both partial derivatives of the denominator. -/
noncomputable section
namespace P09Y
open P09X Real Set

def energy (s d h : ℝ) := s^2 + d^2 + 2*h*s*d

def tilt (E s d : ℝ) := (E - s^2 - d^2) / (2*s*d)

def D₀ (s d h : ℝ) := cosh s / cosh d * (1 + h*d*tanh s^2/s)

def N₀ (s d h : ℝ) := cosh d / cosh s * (r d + U s + h*tanh s*ell d)

def D₁ (s d : ℝ) := 1 - d*tanh d*U s

def N₁ (s d : ℝ) := W d + U s - tanh s^2

def J (β s d h : ℝ) :=
  d*tanh d * ((N₀ s d h + β*N₁ s d) / (D₀ s d h + β*D₁ s d))

def Ds (s d h : ℝ) :=
  cosh s / cosh d * tanh s^3 * (W s + h*d/s*(2*W s-1))

def Dd (s d h : ℝ) :=
  -tanh d * D₀ s d h - cosh s / cosh d * (d*tanh s^2/s^2)

def speed (s d h a b : ℝ) := -(a*(s+h*d)+b*(d+h*s))/(s*d)

theorem tilt_eq {E s d h : ℝ} (hs : 0 < s) (hd : 0 < d) (e : energy s d h = E) :
    tilt E s d = h := by
  rw [← e]
  unfold tilt energy
  field_simp
  ring

theorem sinh_as_tanh (x : ℝ) : sinh x = cosh x * tanh x := by
  rw [tanh_eq_sinh_div_cosh,mul_div_cancel₀ _ (cosh_pos x).ne']

theorem dU_factored {s : ℝ} (hs : 0 < s) :
    HasDerivAt U (-U s * ell s) s := by
  apply (dU hs).congr_deriv
  have ht := tanh_pos hs
  unfold ell V W U
  field_simp
  ring

theorem dtilt {s d : ℝ → ℝ} {a b t : ℝ} (E : ℝ) (hs : 0 < s t) (hd : 0 < d t)
    (ds : HasDerivAt s a t) (dd : HasDerivAt d b t) :
    HasDerivAt (fun x => tilt E (s x) (d x))
      (speed (s t) (d t) (tilt E (s t) (d t)) a b) t := by
  have hp : 0 < 2*s t*d t := by positivity
  refine ((((hasDerivAt_const t E).fun_sub (ds.fun_pow 2)).fun_sub
    (dd.fun_pow 2)).fun_div ((ds.const_mul 2).fun_mul dd) hp.ne').congr_deriv ?_
  unfold speed tilt
  norm_num
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem dD_path {s d h : ℝ → ℝ} {a b t : ℝ}
    (hs : 0 < s t) (hd : 0 < d t)
    (ds : HasDerivAt s a t) (dd : HasDerivAt d b t)
    (dh : HasDerivAt h (speed (s t) (d t) (h t) a b) t) :
    HasDerivAt (fun x => D₀ (s x) (d x) (h x))
      (Ds (s t) (d t) (h t)*a + Dd (s t) (d t) (h t)*b) t := by
  have cd := cosh_pos (d t)
  have u := tanh_pos hs
  have cs := (dcosh (s t)).comp t ds
  have cc := (dcosh (d t)).comp t dd
  have du := (dtanh (s t)).comp t ds
  refine ((cs.fun_div cc cd.ne').fun_mul ((hasDerivAt_const t (1:ℝ)).fun_add
    (((dh.fun_mul dd).fun_mul (du.fun_pow 2)).fun_div ds hs.ne'))).congr_deriv ?_
  simp only [Function.comp_apply, sinh_as_tanh, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold Ds Dd D₀ W U speed
  field_simp
  ring

theorem dD_s {s d : ℝ} (E : ℝ) (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (fun x => D₀ x d (tilt E x d)) (Ds s d (tilt E s d)) s := by
  have a := hasDerivAt_id' s
  have b := hasDerivAt_const s d
  have hh := dtilt (s := fun x => x) (d := fun _ => d) (t := s) E hs hd a b
  have z := dD_path (s := fun x => x) (d := fun _ => d) (t := s)
    (h := fun x => tilt E x d) hs hd a b hh
  rw [mul_one, mul_zero, add_zero] at z
  exact z

theorem dD_d {s d : ℝ} (E : ℝ) (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (fun x => D₀ s x (tilt E s x)) (Dd s d (tilt E s d)) d := by
  have a := hasDerivAt_const d s
  have b := hasDerivAt_id' d
  have hh := dtilt (s := fun _ => s) (d := fun x => x) (t := d) E hs hd a b
  have z := dD_path (s := fun _ => s) (d := fun x => x) (t := d)
    (h := fun x => tilt E s x) hs hd a b hh
  rw [mul_one, mul_zero, zero_add] at z
  exact z

theorem D_partial_signs {E s d : ℝ} (hd : 0 < d) (hs : d < s)
    (hh : |tilt E s d| < 1) :
    0 < deriv (fun x => D₀ x d (tilt E x d)) s ∧
      deriv (fun x => D₀ s x (tilt E s x)) d < 0 := by
  rw [(dD_s E (hd.trans hs) hd).deriv, (dD_d E (hd.trans hs) hd).deriv]
  exact D_signs hd hs hh

end P09Y
