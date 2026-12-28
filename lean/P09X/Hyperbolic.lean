module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar estimates underlying the two-level rebalancing lemma. -/
noncomputable section
namespace P09X
open Real Set

def U (x : ℝ) := tanh x / x
def W (x : ℝ) := (1 - U x) / tanh x ^ 2
def V (x : ℝ) := 1 - W x
def ell (x : ℝ) := V x * tanh x
def r (x : ℝ) := W x / cosh x ^ 2

theorem positive {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (h : ∀ t, HasDerivAt f (g t) t) (hpos : ∀ t, 0 < t → 0 < g t)
    {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
    · exact (show Continuous f from continuous_iff_continuousAt.mpr
        fun z => (h z).continuousAt).continuousOn
    · rw [interior_Ici]
      intro t ht
      rw [(h t).deriv]
      exact hpos t ht
  simpa only [h0] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

theorem sinh_pos {x : ℝ} (h : 0 < x) : 0 < sinh x := by
  rw [sinh_eq]
  exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)

theorem cosh_gt {x : ℝ} (h : 0 < x) : 1 < cosh x := by
  nlinarith [cosh_sq x, cosh_pos x, sq_pos_of_pos (sinh_pos h)]

theorem tanh_pos {x : ℝ} (h : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos h) (cosh_pos x)

theorem dsinh (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  have h := ((hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).div_const 2
  convert h using 1
  · funext t
    exact sinh_eq _
  · rw [cosh_eq]
    simp only [Pi.neg_apply]
    ring

theorem dcosh (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  have h := ((hasDerivAt_exp x).add (hasDerivAt_id' x).neg.exp).div_const 2
  convert h using 1
  · funext t
    exact cosh_eq _
  · rw [sinh_eq]
    simp only [Pi.neg_apply]
    ring

theorem dtanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (dsinh x).div (dcosh x) (cosh_pos x).ne'
  convert h using 1
  · funext t
    exact tanh_eq_sinh_div_cosh _
  · rw [tanh_eq_sinh_div_cosh]
    have := cosh_pos x
    field_simp

theorem slope_eq (x : ℝ) : 1 - tanh x ^ 2 = 1 / cosh x ^ 2 := by
  rw [tanh_eq_sinh_div_cosh, div_pow]
  have := cosh_pos x
  field_simp
  linarith [cosh_sq x]

theorem sinh_gt {x : ℝ} (h : 0 < x) : x < sinh x := by
  apply sub_pos.mp
  exact positive (f := fun t => sinh t - t) (by simp)
    (fun t => (dsinh t).sub (hasDerivAt_id' t))
    (fun _ ht => sub_pos.mpr (cosh_gt ht)) h

theorem tanh_lt {x : ℝ} (h : 0 < x) : tanh x < x := by
  apply sub_pos.mp
  exact positive (f := fun t => t - tanh t) (by simp)
    (fun t => (hasDerivAt_id' t).sub (dtanh t))
    (fun t ht => by linarith [sq_pos_of_pos (tanh_pos ht)]) h

theorem slope_lt {x : ℝ} (h : 0 < x) : x * (1 - tanh x ^ 2) < tanh x := by
  rw [slope_eq, tanh_eq_sinh_div_cosh]
  have := cosh_pos x
  field_simp
  nlinarith [sinh_gt h, cosh_gt h, sinh_pos h]

theorem poly_sinh {x : ℝ} (h : 0 < x) : x + x^3/6 < sinh x := by
  have ht : ∀ t : ℝ, 0 < t → 0 < cosh t - (1+t^2/2) := by
    intro t hh
    refine positive (f := fun z => cosh z - (1 + z^2/2)) (by simp)
      (fun z => (dcosh z).sub ((hasDerivAt_const z 1).add
        (((hasDerivAt_id' z).fun_pow 2).div_const 2))) ?_ hh
    intro z hz
    norm_num
    linarith [sinh_gt hz]
  apply sub_pos.mp
  refine positive (f := fun t => sinh t - (t + t^3/6)) (by simp)
    (fun t => (dsinh t).sub ((hasDerivAt_id' t).add
      (((hasDerivAt_id' t).fun_pow 3).div_const 6))) ?_ h
  intro t hh
  norm_num
  linarith [ht t hh]

theorem poly_tanh {x : ℝ} (h : 0 < x) : x - x^3/3 < tanh x := by
  apply sub_pos.mp
  refine positive (f := fun t => tanh t - (t - t^3/3)) (by simp)
    (fun t => (dtanh t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).fun_pow 3).div_const 3))) ?_ h
  intro t hh
  norm_num
  nlinarith [tanh_lt hh,tanh_pos hh]

end P09X
