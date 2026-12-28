module

public import P09X.Signs

@[expose] public section

/-! Signs of the five displayed expressions in the two legs of the comparison.
These are algebraic sign statements. Identification with the five partial
derivatives of D₀ and N₀ and the path argument are separate steps. -/
noncomputable section
namespace P09X
open Real Set

theorem tanh_strict : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(dtanh x).deriv, slope_eq]
  have := cosh_pos x
  positivity

theorem r_pos {x : ℝ} (h : 0 < x) : 0 < r x :=
  div_pos (by linarith [W_large h]) (sq_pos_of_pos (cosh_pos x))

theorem cosh_sq_r (x : ℝ) : cosh x ^ 2 * r x = W x := by
  have := cosh_pos x
  unfold r
  field_simp

theorem D_control {w b : ℝ} (hw : |2*w-1| < w) (hb : |b| < 1) :
    0 < w + b*(2*w-1) := by
  have h1 : |b*(2*w-1)| ≤ |2*w-1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.le
  linarith [neg_le_abs (b*(2*w-1))]

theorem D_signs {s d h : ℝ} (hd : 0 < d) (hs : d < s) (hh : |h| < 1) :
    let u := tanh s
    let v := tanh d
    let D₀ := cosh s / cosh d * (1+h*d*u^2/s)
    0 < cosh s / cosh d * u^3 * (W s + h*d/s*(2*W s-1)) ∧
      -v*D₀ - cosh s / cosh d * (d*u^2/s^2) < 0 := by
  have sp := hd.trans hs
  have u := tanh_pos sp
  have v := tanh_pos hd
  have cs := cosh_pos s
  have cd := cosh_pos d
  have b : |h*d/s| < 1 := by
    rw [abs_div,abs_mul,abs_of_pos sp,abs_of_pos hd,div_lt_iff₀ sp]
    nlinarith
  have e : 0 < 1+h*d*tanh s^2/s := by
    have e' := (abs_lt.mp b).1
    have cl : 0 < h*d/s*tanh s^2 + tanh s^2 := by
      nlinarith [mul_pos (show 0 < h*d/s+1 by linarith) (sq_pos_of_pos u)]
    rw [show h*d*tanh s^2/s = h*d/s*tanh s^2 by ring]
    nlinarith [tanh_lt_one s]
  dsimp only
  constructor
  · exact mul_pos (by positivity) (D_control (W_control sp) b)
  · apply sub_neg.mpr
    exact lt_trans (mul_neg_of_neg_of_pos (neg_neg_of_pos v) (by positivity)) (by positivity)

theorem N_first {s d h : ℝ} (hd : 0 < d) (hs : d < s) (hh : |h| < 1)
    (region : V d ≤ U s) :
    -(cosh d / cosh s) * tanh s *
      (r d + (tanh s + ell s) * (1/s + h*ell d) + ell d/d) < 0 := by
  have sp := hd.trans hs
  have h1 : U s < 1/s := div_lt_div_of_pos_right (tanh_lt_one s) sp
  have ep := (ell_bounds hd).1
  have lt : ell d < V d := mul_lt_of_lt_one_right
    (lt_trans (r_pos hd) (V_gt_r hd)) (tanh_lt_one d)
  have key : 0 < 1/s + h*ell d := by nlinarith [(abs_lt.mp hh).1]
  have hr := r_pos hd
  have cs := cosh_pos s
  have cd := cosh_pos d
  have es := (ell_bounds sp).1
  have u := tanh_pos sp
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) u)
    (by positivity)

theorem N_second {s d h : ℝ} (hd : 0 < d) (hs : d < s) (hp : 0 < h) (hh : h < 1)
    (region : V d ≤ U s) :
    let u := tanh s
    let v := tanh d
    (-u)*r d - (u+ell s)*U s + h*ell d*(1-2*u^2) < 0 ∧
    0 < (deriv W d - v*W d)/cosh d + sinh d*U s +
      h*u*deriv (fun t => cosh t*ell t) d := by
  have sp := hd.trans hs
  have u := tanh_pos sp
  have l := (ell_bounds sp).1
  have k := (ell_bounds hd).1
  have us : 0 < U s := div_pos u sp
  have rd := r_pos hd
  have cd := cosh_pos d
  have sd := sinh_pos hd
  dsimp only
  constructor
  · have low : 1-2*tanh s^2 < U s := by
      exact lt_of_le_of_lt (by nlinarith : 1-2*tanh s^2 ≤ 1-tanh s^2)
        ((lt_div_iff₀ sp).mpr (by rw [mul_comm]; exact slope_lt sp))
    have mid : h*ell d < tanh s :=
      (mul_lt_of_lt_one_left k hh).trans ((ell_bounds hd).2.trans (tanh_strict hs))
    have step := mul_lt_mul_of_pos_left low (mul_pos hp k)
    linarith [mul_lt_mul_of_pos_right mid us, mul_pos u rd, mul_pos l us]
  · have h0 : tanh d*W d/cosh d = sinh d*r d := by
      rw [tanh_eq_sinh_div_cosh,r]
      ring
    rw [sub_div, h0]
    linarith [div_pos (dW hd).1 cd,
      mul_lt_mul_of_pos_left ((V_gt_r hd).trans_le region) sd,
      mul_pos (mul_pos hp u) (product_deriv hd)]

#print axioms D_signs
#print axioms N_first
#print axioms N_second
end P09X
