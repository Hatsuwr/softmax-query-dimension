module

public import P09Y.Energy

@[expose] public section

/-! Numerator derivatives. The first leg varies the tilt at fixed d.
The second leg holds the tilt fixed and changes both s and d. -/
noncomputable section
namespace P09Y
open Real P09X Set

def NsE (s d h : ℝ) :=
  -(cosh d / cosh s) * tanh s *
    (r d + (tanh s + ell s) * (1/s + h*ell d) + ell d/d)

def Ns (s d h : ℝ) :=
  -tanh s * r d - (tanh s + ell s)*U s + h*ell d*(1-2*tanh s^2)

def Nd (s d h : ℝ) :=
  (deriv W d - tanh d*W d)/cosh d + sinh d*U s +
    h*tanh s*deriv (fun x => cosh x * ell x) d

theorem dN_s_energy {s d : ℝ} (E : ℝ) (hs : 0 < s) (hd : 0 < d) :
    HasDerivAt (fun x => N₀ x d (tilt E x d)) (NsE s d (tilt E s d)) s := by
  have cs := cosh_pos s
  have u := tanh_pos hs
  have hr := dtilt (s := fun x => x) (d := fun _ => d) (t := s) E hs hd (hasDerivAt_id' s) (hasDerivAt_const s d)
  refine (((hasDerivAt_const s (cosh d)).fun_div (dcosh s) cs.ne').fun_mul
    (((hasDerivAt_const s (r d)).fun_add (dU hs)).fun_add
    ((hr.fun_mul (dtanh s)).mul_const (ell d)))).congr_deriv ?_
  unfold NsE speed
  rw [sinh_as_tanh s]
  rw [show ell s = (1-(1-U s)/tanh s^2)*tanh s by rfl]
  unfold U
  field_simp
  ring

theorem dN_s_fixed {s : ℝ} (d h : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => N₀ x d h) (cosh d / cosh s * Ns s d h) s := by
  have cs := cosh_pos s
  refine (((hasDerivAt_const s (cosh d)).fun_div (dcosh s) cs.ne').fun_mul
    (((hasDerivAt_const s (r d)).fun_add (dU_factored hs)).fun_add
    (((dtanh s).const_mul h).mul_const (ell d)))).congr_deriv ?_
  unfold Ns
  rw [sinh_as_tanh s]
  field_simp
  ring

theorem product_slope {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x => cosh x * ell x)
      (deriv (fun x => cosh x * ell x) d) d := by
  have h : DifferentiableAt ℝ (fun x => cosh x * ell x) d :=
    (dcosh d).differentiableAt.mul
      (((differentiableAt_const (1:ℝ)).sub (dW hd).2).mul (dtanh d).differentiableAt)
  exact h.hasDerivAt

theorem N_decomposition (s d h : ℝ) :
    N₀ s d h = ((W d / cosh d + cosh d * U s) +
      h*tanh s * (cosh d * ell d)) / cosh s := by
  unfold N₀ r
  have cd := cosh_pos d
  have cs := cosh_pos s
  field_simp

theorem dN_d_fixed {d : ℝ} (s h : ℝ) (hd : 0 < d) :
    HasDerivAt (fun x => N₀ s x h) (Nd s d h / cosh s) d := by
  have cd := cosh_pos d
  simp_rw [N_decomposition]
  refine (((((dW hd).2.hasDerivAt.fun_div (dcosh d) cd.ne').fun_add
    ((dcosh d).mul_const (U s))).fun_add
    ((product_slope hd).const_mul (h*tanh s))).div_const (cosh s)).congr_deriv ?_
  unfold Nd
  congr 1
  rw [sinh_as_tanh d]
  field_simp

theorem N_partial_first {E s d : ℝ} (hd : 0 < d) (hs : d < s)
    (hh : |tilt E s d| < 1) (region : V d ≤ U s) :
    deriv (fun x => N₀ x d (tilt E x d)) s < 0 := by
  rw [(dN_s_energy E (hd.trans hs) hd).deriv]
  exact N_first hd hs hh region

theorem N_partials_second {s d h : ℝ} (hd : 0 < d) (hs : d < s)
    (hp : 0 < h) (hh : h < 1) (region : V d ≤ U s) :
    deriv (fun x => N₀ x d h) s < 0 ∧ 0 < deriv (fun x => N₀ s x h) d := by
  rw [(dN_s_fixed d h (hd.trans hs)).deriv, (dN_d_fixed s h hd).deriv]
  obtain ⟨a,b⟩ := N_second hd hs hp hh region
  exact ⟨mul_neg_of_pos_of_neg (div_pos (cosh_pos d) (cosh_pos s)) a, div_pos b (cosh_pos s)⟩

end P09Y
