module

public import P09M.Guess

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

/-! Soft threshold at the (k+1)st largest absolute value. Using
best uniform error outside a set of k indices handles ties and k=0. -/
variable [Fintype ι]

def tailSet (w : ι → ℝ) (s : Finset ι) :=
   insert (0:ℝ) ((univ \ s).image fun i => |w i|)

def tailErr (w : ι → ℝ) (s : Finset ι) :=
  (tailSet w s).max' (insert_nonempty _ _)

theorem tail_nn (w : ι → ℝ) (s : Finset ι) : 0 ≤ tailErr w s :=
  le_max' _ _ (mem_insert_self _ _)

theorem tail_member (w : ι → ℝ) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    |w i| ≤ tailErr w s :=
  le_max' (tailSet w s) _ (mem_insert_of_mem (mem_image_of_mem (fun j => |w j|) (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))

theorem tail_le (w : ι → ℝ) (s : Finset ι) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, i ∉ s → |w i| ≤ b) : tailErr w s ≤ b := by
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl|hm
  · exact hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  exact h i (mem_sdiff.mp hi).2

theorem tail_min (k : ℕ) (w : ι → ℝ) :
    ∃ s : Finset ι, s.card ≤ k ∧ ∀ t : Finset ι, t.card ≤ k → tailErr w s ≤ tailErr w t := by
  let f := univ.filter (fun s : Finset ι => s.card ≤ k)
  have hn : f.Nonempty := ⟨∅,by simp [f]⟩
  obtain ⟨s,hs,h⟩ := exists_min_image f (tailErr w) hn
  exact ⟨s,(mem_filter.mp hs).2,fun t ht => h t (by simp [f,ht])⟩

def radius (k : ℕ) (w : ι → ℝ) := tailErr w (tail_min k w).choose

theorem radius_nn (k : ℕ) (w : ι → ℝ) : 0 ≤ radius k w := tail_nn _ _

theorem radius_shift (k : ℕ) (w v : ι → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ i, |w i-v i| ≤ δ) : radius k w ≤ radius k v + δ := by
  let s := (tail_min k v).choose
  apply ((tail_min k w).choose_spec.2 s (tail_min k v).choose_spec.1).trans
  apply tail_le _ _ (add_nonneg (radius_nn _ _) hd)
  intro i hi
  have a : |v i| ≤ radius k v := tail_member v s i hi
  linarith [h i,abs_sub_abs_le_abs_sub (w i) (v i)]

def soft (k : ℕ) (w : ι → ℝ) (i : ι) :=
  max (w i-radius k w) (min 0 (w i+radius k w))

theorem soft_zero (k : ℕ) (w : ι → ℝ) (i : ι) (h : |w i| ≤ radius k w) :
    soft k w i = 0 := by
  rw [soft,min_eq_left (by linarith [(abs_le.mp h).1]),max_eq_right (by linarith [(abs_le.mp h).2])]

theorem soft_sparse (k : ℕ) (w : ι → ℝ) :
    ∃ s : Finset ι, s.card ≤ k ∧ ∀ i, i ∉ s → soft k w i = 0 :=
  ⟨_,(tail_min k w).choose_spec.1,fun i hi => soft_zero _ _ i (tail_member _ _ _ hi)⟩

theorem soft_exact (k : ℕ) (w : ι → ℝ) (s : Finset ι) (hc : s.card ≤ k)
    (h : ∀ i, i ∉ s → w i=0) : soft k w = w := by
  have ht : radius k w = 0 := le_antisymm
    (((tail_min k w).choose_spec.2 s hc).trans
       (tail_le w s (le_refl 0) (fun i hi => by rw [h i hi,abs_zero]))) (radius_nn _ _)
  funext i
  rw [soft,ht,sub_zero,add_zero,max_eq_left (min_le_right _ _)]

theorem soft_shift (k : ℕ) (w v : ι → ℝ) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ i, |w i-v i| ≤ δ) (i : ι) : soft k w i ≤ soft k v i + 2*δ := by
  have h₁ := radius_shift k w v δ hd h
  have h₂ := radius_shift k v w δ hd (fun j => by rw [abs_sub_comm]; exact h j)
  have h₃ := (abs_le.mp (h i)).2
  unfold soft
  rw [←max_add_add_right,←min_add_add_right]
  exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))

end P09M
