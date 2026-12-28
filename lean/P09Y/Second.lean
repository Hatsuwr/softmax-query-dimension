module

public import P09Y.First

@[expose] public section

/-! The second leg keeps h positive and fixed. The denominator decreases
on the energy curve. For the numerator we can compare along two sides of
a rectangle, using the partial derivatives at fixed h. -/
noncomputable section
namespace P09Y
open P09X Real Set

theorem N_second_comparison {s d x y h : ℝ} (p : Region s d)
    (hp : 0 < h) (hh : h < 1) (hx : x < s) (hy : d < y) (hxy : y < x) :
    N₀ s d h < N₀ x y h := by
  have dx := hy.trans hxy
  have xp := p.dpos.trans dx
  have u : StrictAntiOn (fun z => N₀ z d h) (Icc x s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun z hz => (dN_s_fixed d h (xp.trans_le hz.1)).continuousAt.continuousWithinAt
    · intro z hz
      have zz := interior_subset hz
      have q := advance p zz.2 le_rfl (dx.trans_le zz.1)
      exact (N_partials_second p.dpos q.gt hp hh q.band).1
  have v : StrictMonoOn (fun z => N₀ x z h) (Icc d y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun z hz => (dN_d_fixed x h (p.dpos.trans_le hz.1)).continuousAt.continuousWithinAt
    · intro z hz
      have zz := interior_subset hz
      have q := advance p hx.le zz.1 (zz.2.trans_lt hxy)
      exact (N_partials_second q.dpos q.gt hp hh q.band).2
  exact (u (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx).trans
    (v (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy)

theorem speed_fixed {s d h : ℝ} (hs : 0 < s) (hd : 0 < d) (hp : 0 < h) :
    speed s d h (-(d+h*s)/(s+h*d)) 1 = 0 := by
  have a : 0 < s+h*d := by positivity
  unfold speed
  rw [div_mul_cancel₀ _ a.ne',one_mul,neg_add_cancel,neg_zero,zero_div]

theorem dD_second {E d h : ℝ} (hd : 0 < d) (hp : 0 < h)
    (e : 2*(1+h)*d^2 < E) :
    HasDerivAt (fun x => D₀ (level E x h) x h)
      (Ds (level E d h) d h * (-(d+h*level E d h)/(level E d h+h*d)) +
        Dd (level E d h) d h) d := by
  have sp := hd.trans (level_gt e)
  have a := dlevel_d e
  have b := hasDerivAt_id' d
  have z := hasDerivAt_const d h
  rw [← speed_fixed sp hd hp] at z
  have q := dD_path (s := fun x => level E x h) (d := fun x => x) (h := fun _ => h)
    (t := d) sp hd a b z
  rw [mul_one] at q
  exact q

theorem D_second_decreases {E d y h : ℝ} (hd : 0 < d) (hp : 0 < h) (hh : h < 1)
    (e : 2*(1+h)*y^2 < E) : StrictAntiOn (fun z => D₀ (level E z h) z h) (Icc d y) := by
  have bound : ∀ z ∈ Icc d y, 2*(1+h)*z^2 < E := by
    intro z hz
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hd.le.trans hz.1) hz.2 2) (by positivity)) e
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun z hz => (dD_second (hd.trans_le hz.1) hp
      (bound z hz)).continuousAt.continuousWithinAt
  · intro z hz
    have ee := bound z (interior_subset hz)
    have zp := hd.trans_le (interior_subset hz).1
    have sp := zp.trans (level_gt ee)
    have ht : |h| < 1 := by rwa [abs_of_pos hp]
    obtain ⟨a,b⟩ := D_signs zp (level_gt ee) ht
    rw [(dD_second zp hp ee).deriv]
    exact add_neg (mul_neg_of_pos_of_neg a (div_neg_of_neg_of_pos
      (neg_neg_of_pos (add_pos zp (mul_pos hp sp))) (level_pos_shift ee))) b

theorem second_leg {E d y h β : ℝ} (p : Region (level E d h) d)
    (hp : 0 < h) (hh : h < 1) (hb : 0 ≤ β) (hy : d < y)
    (e : 2*(1+h)*y^2 < E) :
    J β (level E d h) d h < J β (level E y h) y h := by
  have ht : |h| < 1 := by rwa [abs_of_pos hp]
  have a := left_mem_Icc.mpr hy.le
  have b := right_mem_Icc.mpr hy.le
  have lt := level_d_decreases p.dpos hp e a b hy
  have dn := N_second_comparison p hp hh lt hy (level_gt e)
  have dd := D_second_decreases p.dpos hp hh e a b hy
  exact J_lt p ht ht hb lt.le hy.le (level_gt e) dn dd

end P09Y
