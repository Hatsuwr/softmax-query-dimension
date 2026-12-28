module

public import P09Y.Level

@[expose] public section

/-! Comparison along the first leg, with d fixed. Parametrize the segment
by s and use the energy-constrained derivatives for both terms. -/
noncomputable section
namespace P09Y
open P09X Real Set

theorem tilt_bound {E s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    |tilt E s d| < 1 ↔ (s-d)^2 < E ∧ E < (s+d)^2 := by
  have pos : 0 < 2*s*d := by positivity
  rw [tilt,abs_lt,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem first_comparison {E s x d h k β : ℝ} (p : Region s d)
    (hh : |h| < 1) (hk : |k| < 1) (hb : 0 ≤ β)
    (es : energy s d h = E) (ex : energy x d k = E)
    (hs : x < s) (hx : d < x) : J β s d h < J β x d k := by
  have hd := p.dpos
  have xp := hd.trans hx
  have u := tilt_eq (s_pos p) hd es
  have v := tilt_eq xp hd ex
  have lo := ((tilt_bound (E:=E) (s_pos p) hd).mp (by rwa [u])).1
  have hi := ((tilt_bound (E:=E) xp hd).mp (by rwa [v])).2
  have domain : ∀ z ∈ Icc x s, Region z d ∧ |tilt E z d| < 1 := by
    intro z hz
    have dz := hx.trans_le hz.1
    refine ⟨advance p hz.2 le_rfl dz, (tilt_bound (hd.trans dz) hd).mpr ⟨?_,?_⟩⟩
    · exact lt_of_le_of_lt (pow_le_pow_left₀ (sub_nonneg.mpr dz.le)
        (by linarith [hz.2]) 2) lo
    · exact hi.trans_le (pow_le_pow_left₀ (add_pos xp hd).le (by linarith [hz.1]) 2)
  have dn : StrictAntiOn (fun z => N₀ z d (tilt E z d)) (Icc x s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun z hz => (dN_s_energy E (xp.trans_le hz.1) hd).continuousAt.continuousWithinAt
    · intro z hz
      obtain ⟨pp, hq⟩ := domain z (interior_subset hz)
      exact N_partial_first hd pp.gt hq pp.band
  have dd : StrictMonoOn (fun z => D₀ z d (tilt E z d)) (Icc x s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun z hz => (dD_s E (xp.trans_le hz.1) hd).continuousAt.continuousWithinAt
    · intro z hz
      obtain ⟨pp,hq⟩ := domain z (interior_subset hz)
      exact (D_partial_signs hd pp.gt hq).1
  have a := dn (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  have b := dd (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs
  simp only [u,v] at a b
  exact J_lt p hh hk hb hs.le le_rfl hx a b

theorem first_leg {E d h k β : ℝ} (p : Region (level E d h) d)
    (hh : |h| < 1) (hk : |k| < 1) (hb : 0 ≤ β) (ht : h < k)
    (e : 2*(1+k)*d^2 < E) :
    J β (level E d h) d h < J β (level E d k) d k := by
  have f : 2*(1+h)*d^2 < E :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) e
  exact first_comparison p hh hk hb (energy_level f) (energy_level e)
    (level_h_decreases p.dpos ht e) (level_gt e)

end P09Y
