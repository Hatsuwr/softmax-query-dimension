module

public import P09M.Best

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

variable (g : Grid ι)

theorem positive_part (s : Finset ι) (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0)
    (k : ℕ) (hc : s.card ≤ k) (j : ι) (σ : ℝ) (hs : |σ| ≤ 1) :
    best g k j (moments g s w) σ = max 0 (σ*w j) := by
  apply le_antisymm
  · apply best_le
    intro v hv
    rcases hv with rfl|⟨c,b,_,hp,hb,hr,rfl⟩
    · exact le_max_left _ _
    have h := (signed _ _ hs).trans (remainder g s w ws j k hc c hp hb hr)
    apply le_trans _ (le_max_right _ _)
    rw [mul_sub] at h
    linarith
  · have h0 := best_ge g k j (moments g s w) σ hs (zero_score _ _ _ _ _)
    refine max_le h0 ?_
    by_cases hj : j ∈ s
    · obtain ⟨c,hc',hp,he,hr⟩ := witness g s w ws j hj k hc
      exact best_ge g _ _ _ _ hs (Or.inr ⟨c,0,hc',hp,le_rfl,
        fun t _ => by rw [hr,abs_zero],by rw [he,mul_zero,sub_zero]⟩)
    · rw [ws j hj,mul_zero]
      exact h0

/-- Every signed vector supported on at most k grid points is decoded
exactly from its first 2k moments, even for a missing target node. -/
theorem exact_readout (s : Finset ι) (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0)
    (k : ℕ) (hc : s.card ≤ k) (j : ι) :
    readout g k j (moments g s w) = w j := by
  unfold readout
  rw [positive_part g s w ws k hc j 1 (by norm_num),
      positive_part g s w ws k hc j (-1) (by norm_num),one_mul,neg_one_mul]
  rcases le_total 0 (w j) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]

end P09M
