module

public import P09X.Order

@[expose] public section

/-! Auxiliary inequalities for the monotonicity step of the rebalancing argument. -/
noncomputable section
namespace P09X
open Real Set

theorem r_eq {x : ℝ} (h : 0 < x) : r x = U x - V x := by
  have h1 := tanh_pos h
  have h2 := cosh_pos x
  unfold r V W
  rw [div_eq_mul_one_div _ (cosh x ^ 2), ← slope_eq]
  field_simp
  ring

theorem ell_eq {x : ℝ} (h : 0 < x) :
    ell x = 1/x - 1/(cosh x*sinh x) := by
  have h1 := sinh_pos h
  have h2 := cosh_pos x
  unfold ell V W U
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [congrArg (fun z : ℝ => x * z) (cosh_sq x)]

theorem ell_bounds {x : ℝ} (h : 0 < x) : 0 < ell x ∧ ell x < tanh x := by
  have t := tanh_pos h
  unfold ell V
  exact ⟨mul_pos (by linarith [W_small h]) t, (mul_lt_of_lt_one_left t (by linarith [W_large h]))⟩

theorem sinh_cosh {x : ℝ} (h : 0 < x) :
    2*x < sinh x * cosh x + tanh x := by
  apply sub_pos.mp
  refine positive (f := fun t => (sinh t * cosh t + tanh t) - 2*t) (by simp)
    (fun t => (((dsinh t).mul (dcosh t)).add (dtanh t)).sub
      ((hasDerivAt_id' t).const_mul 2)) ?_ h
  intro t ht
  nlinarith [cosh_sq t, sinh_gt ht, tanh_lt ht, tanh_pos ht]

theorem V_gt_r {x : ℝ} (h : 0 < x) : r x < V x := by
  rw [r_eq h]
  have hs := sinh_pos h
  have hc := cosh_pos x
  have H := sinh_cosh h
  rw [tanh_eq_sinh_div_cosh] at H
  field_simp at H
  unfold V W U
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [cosh_sq x,congrArg (fun z : ℝ => x*cosh x*z) (cosh_sq x),
    congrArg (fun z : ℝ => sinh x*z) (cosh_sq x)]

theorem ell_product (x : ℝ) :
    cosh x * ell x = cosh x / x - 1 / sinh x := by
  have hc := cosh_pos x
  by_cases hz : x = 0
  · simp [hz,ell]
  have hs : sinh x ≠ 0 := by
    rw [sinh_eq]
    exact div_ne_zero (sub_ne_zero.mpr (exp_injective.ne (by intro hh; apply hz; linarith)))
      (by norm_num)
  unfold ell V W U
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [congrArg (fun z : ℝ => x * z) (cosh_sq x)]

theorem product_deriv {x : ℝ} (h : 0 < x) :
    0 < deriv (fun t => cosh t * ell t) x := by
  have hc := cosh_pos x
  have hs := sinh_pos h
  have hh := ((dcosh x).div (hasDerivAt_id' x) h.ne').sub
      ((hasDerivAt_const x 1).div (dsinh x) hs.ne')
  rw [show (fun t => cosh t * ell t) = (cosh / (fun t => t) - (fun _ => 1) / sinh) by
        funext t
        exact ell_product t, hh.deriv]
  have hp : 1 < x*tanh x + x^2 / sinh x^2 := by
    have h1 := mul_lt_mul_of_pos_right (tanh_lt h) (tanh_pos h)
    have h2 : 1 / cosh x^2 < x^2 / sinh x^2 := by
      have ht := tanh_lt h
      rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ hc] at ht
      field_simp
      nlinarith [mul_pos (sub_pos.mpr ht) (add_pos (mul_pos h hc) hs)]
    linarith [slope_eq x]
  rw [tanh_eq_sinh_div_cosh] at hp
  field_simp at hp ⊢
  linarith

#print axioms V_gt_r
#print axioms ell_bounds
#print axioms product_deriv
end P09X
