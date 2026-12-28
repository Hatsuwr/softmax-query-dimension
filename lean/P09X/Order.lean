module

public import P09X.Hyperbolic

@[expose] public section

/-! Monotonicity and sign estimates for the two-level comparison on (0,∞).
The estimate for W uses explicit cubic bounds in place of an integral. -/
noncomputable section
namespace P09X
open Real Set

theorem dU {x : ℝ} (h : 0 < x) :
    HasDerivAt U (((1 - tanh x ^ 2) * x - tanh x) / x^2) x := by
  have hd := (dtanh x).div (hasDerivAt_id' x) h.ne'
  rw [mul_one] at hd
  exact hd

theorem U_decreasing : StrictAntiOn U (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ))
  · exact fun _ hx => (dU hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    change 0 < x at hx
    rw [(dU hx).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr (by rw [mul_comm]; exact slope_lt hx)) (by positivity)

theorem W_small {x : ℝ} (h : 0 < x) : W x < 1 := by
  have ht := tanh_pos h
  unfold W U
  field_simp
  linarith [slope_lt h]

theorem W_large {x : ℝ} (h : 0 < x) : 1/3 < W x := by
  have ht := tanh_pos h
  have hh : 0 < 3*(x - tanh x) - x * tanh x^2 := by
    refine positive (f := fun t => 3*(t - tanh t) - t*tanh t^2) (by simp)
      (fun t => (((hasDerivAt_id' t).sub (dtanh t)).const_mul 3).sub
       ((hasDerivAt_id' t).mul ((dtanh t).fun_pow 2))) ?_ h
    intro t h'
    norm_num
    nlinarith [mul_pos (tanh_pos h') (sub_pos.mpr (slope_lt h'))]
  unfold W U
  field_simp
  linarith

theorem W_control {x : ℝ} (h : 0 < x) : |2*W x - 1| < W x := by
  rw [abs_lt]
  constructor <;> linarith [W_small h, W_large h]

theorem W_slope {x : ℝ} (h : 0 < x) :
    0 < tanh x^2 + x*tanh x*(1-tanh x^2) - 2*x^2*(1-tanh x^2) := by
  have h1 : 0 < sinh x ^ 2 + x * tanh x - 2*x^2 := by
    have ha := poly_sinh h
    have hb := mul_lt_mul_of_pos_left (poly_tanh h) h
    have hc := mul_lt_mul_of_pos_left ha (by positivity : 0 < x + x^3/6)
    have hd := mul_lt_mul_of_pos_left ha (sinh_pos h)
    linarith [show 0 ≤ x^6 by positivity]
  have hc := cosh_pos x
  rw [slope_eq, show tanh x ^ 2 = sinh x ^ 2 / cosh x ^ 2 by
    rw [tanh_eq_sinh_div_cosh, div_pow]]
  field_simp
  linarith

theorem dW {x : ℝ} (h : 0 < x) : 0 < deriv W x ∧ DifferentiableAt ℝ W x := by
  have ht := tanh_pos h
  have hh := ((hasDerivAt_const x 1).sub (dU h)).div ((dtanh x).fun_pow 2)
    (by exact pow_ne_zero 2 ht.ne')
  refine ⟨?_,hh.differentiableAt⟩
  have hh' : HasDerivAt W _ x := hh
  rw [hh'.deriv]
  simp only [Pi.sub_apply,U]
  norm_num
  field_simp
  nlinarith [W_slope h]

theorem W_increasing : StrictMonoOn W (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0:ℝ))
  · exact fun _ hx => (dW hx).2.continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ hx => (dW hx).1

#print axioms U_decreasing
#print axioms W_increasing
#print axioms W_control
end P09X
