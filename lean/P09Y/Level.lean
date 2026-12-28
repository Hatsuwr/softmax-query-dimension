module

public import P09Y.Ratio
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The positive branch of the energy equation, including its two slopes.
Use E = T² throughout. -/
noncomputable section
namespace P09Y
open P09X Real Set

def level (E d h : ℝ) := √(E-(1-h^2)*d^2) - h*d

theorem beyond {s d h : ℝ} (hd : 0 < d) (hs : d < s) (hh : -1 < h) :
    2*(1+h)*d^2 < energy s d h := by
  have t : -d < h*d := by simpa only [neg_one_mul] using mul_lt_mul_of_pos_right hh hd
  unfold energy
  nlinarith [mul_pos (sub_pos.mpr hs) (by linarith : 0 < s+d+2*h*d)]

theorem level_recovers {E s d h : ℝ} (hd : 0 < d) (hs : d < s) (hh : -1 < h)
    (e : energy s d h = E) : level E d h = s := by
  have t : -d < h*d := by simpa only [neg_one_mul] using mul_lt_mul_of_pos_right hh hd
  have p : 0 < s+h*d := by linarith
  have z : E-(1-h^2)*d^2 = (s+h*d)^2 := by rw [← e, energy]; ring
  rw [level,z,sqrt_sq p.le,add_sub_cancel_right]

theorem radicand_pos {E d h : ℝ} (e : 2*(1+h)*d^2 < E) :
    0 < E-(1-h^2)*d^2 := by
  nlinarith only [e,sq_nonneg ((1+h)*d)]

theorem level_gt {E d h : ℝ} (e : 2*(1+h)*d^2 < E) : d < level E d h := by
  rw [level,lt_sub_iff_add_lt]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

theorem energy_level {E d h : ℝ} (e : 2*(1+h)*d^2 < E) :
    energy (level E d h) d h = E := by
  unfold energy level
  nlinarith only [sq_sqrt (radicand_pos e).le]

theorem level_pos_shift {E d h : ℝ} (e : 2*(1+h)*d^2 < E) :
    0 < level E d h + h*d := by
  rw [level,sub_add_cancel]
  exact Real.sqrt_pos_of_pos (radicand_pos e)

theorem dlevel_h {E d h : ℝ} (e : 2*(1+h)*d^2 < E) :
    HasDerivAt (fun x => level E d x)
      (-(level E d h*d)/(level E d h + h*d)) h := by
  have u := hasDerivAt_id' h
  have t := (hasDerivAt_const h E).fun_sub
    (((hasDerivAt_const h (1:ℝ)).fun_sub (u.fun_pow 2)).mul_const (d^2))
  refine ((t.sqrt (radicand_pos e).ne').fun_sub (u.mul_const d)).congr_deriv ?_
  have z := Real.sqrt_pos_of_pos (radicand_pos e)
  unfold level
  rw [sub_add_cancel]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize √(E-(1-h^2)*d^2) = q at z ⊢
  field_simp
  ring

theorem dlevel_d {E d h : ℝ} (e : 2*(1+h)*d^2 < E) :
    HasDerivAt (fun x => level E x h)
      (-(d+h*level E d h)/(level E d h + h*d)) d := by
  have u := hasDerivAt_id' d
  have t := (hasDerivAt_const d E).fun_sub ((u.fun_pow 2).const_mul (1-h^2))
  refine ((t.sqrt (radicand_pos e).ne').fun_sub (u.const_mul h)).congr_deriv ?_
  have z := Real.sqrt_pos_of_pos (radicand_pos e)
  unfold level
  norm_num
  field_simp
  ring

theorem level_h_decreases {E d h k : ℝ} (hd : 0 < d) (hk : h < k)
    (e : 2*(1+k)*d^2 < E) : level E d k < level E d h := by
  have bound : ∀ x ∈ Icc h k, 2*(1+x)*d^2 < E := by
    intro x hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [hx.2]) (sq_nonneg d)) e
  have anti : StrictAntiOn (fun x => level E d x) (Icc h k) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x hx => (dlevel_h (bound x hx)).continuousAt.continuousWithinAt
    · intro x hx
      have q := bound x (interior_subset hx)
      rw [(dlevel_h q).deriv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hd.trans (level_gt q)) hd))
        (level_pos_shift q)
  exact anti (left_mem_Icc.mpr hk.le) (right_mem_Icc.mpr hk.le) hk

theorem level_d_decreases {E d y h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (e : 2*(1+h)*y^2 < E) : StrictAntiOn (fun x => level E x h) (Icc d y) := by
  have bound : ∀ x ∈ Icc d y, 2*(1+h)*x^2 < E := by
    intro x hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hd.le.trans hx.1) hx.2 2) (by positivity)) e
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x hx => (dlevel_d (bound x hx)).continuousAt.continuousWithinAt
  · intro x hx
    have q := bound x (interior_subset hx)
    have xp := hd.trans_le (interior_subset hx).1
    rw [(dlevel_d q).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (add_pos xp (mul_pos hh (xp.trans (level_gt q)))))
      (level_pos_shift q)

end P09Y
