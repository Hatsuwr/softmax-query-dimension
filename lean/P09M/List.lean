module

public import P09M.Threshold

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

/-! Correctness of the list decoder at 2k−1 coordinates. -/
variable (g : Grid ι) [Fintype ι]

def candidate (k : ℕ) (z : Seq) (j : ι) := soft k (guess g k j z)

theorem list_sparse (k : ℕ) (z : Seq) (j : ι) :
    ∃ s : Finset ι, s.card ≤ k ∧ ∀ i, i ∉ s → candidate g k z j i = 0 := soft_sparse _ _

theorem list_exact [Nonempty ι] (k : ℕ) (s : Finset ι) (hc : s.card ≤ k)
    (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0) :
    ∃ j : ι, candidate g k (moments g s w) j = w := by
  have h : ∃ j, (s.erase j).card ≤ k-1 := by
    by_cases he : s.Nonempty
    · obtain ⟨j,hj⟩ := he
      exact ⟨j,by have e := card_erase_lt_of_mem hj; omega⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨Classical.arbitrary ι,by simp⟩
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  rw [candidate,guess_exact g s w ws k j hj,soft_exact k w s hc ws]

def inverseCost (k : ℕ) := 2 * lip g (k-1) * (1+g.M)

omit [Fintype ι] [DecidableEq ι] in
theorem ipos (k : ℕ) : 0 ≤ inverseCost g k := by
  have ha := charge_nn g (k-1)
  have hb := drift_nn g (k-1)
  have he := g.nonneg
  unfold inverseCost lip
  positivity

omit [Fintype ι] [DecidableEq ι] in
theorem lower_near (k : ℕ) (z z' : Seq) (δ : ℝ)
    (h : ∀ t < 2*k-1, |z t-z' t| ≤ δ) (j : ι) :
    Near (k-1) (lowered g j z) (lowered g j z') ((1+g.M)*δ) := by
  intro t ht
  rw [lowered,lowered,sub_sub_sub_comm,←mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add (h _ (by omega))
    (mul_le_mul (g.bound j) (h _ (by omega)) (abs_nonneg _) g.nonneg)

omit [Fintype ι] [DecidableEq ι] in
theorem entry_near (k : ℕ) (z z' : Seq) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ t < 2*k-1, |z t-z' t| ≤ δ) (j i : ι) (hi : i ≠ j) :
    |readout g (k-1) i (lowered g j z) / (g.x i-g.x j) -
     readout g (k-1) i (lowered g j z') / (g.x i-g.x j)| ≤ inverseCost g k*δ := by
  rw [← sub_div, abs_div]
  apply (div_le_self (abs_nonneg _) (g.sep _ _ hi)).trans
  have hδ := mul_nonneg (show 0 ≤ 1+g.M from by linarith [g.nonneg]) hd
  apply (readout_lipschitz g i hδ (lower_near g k z z' δ h j)).trans
  unfold inverseCost lip drift charge
  exact le_of_eq (by ring)

theorem whole_near (k : ℕ) (hk : 1 ≤ k) (z z' : Seq) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ t < 2*k-1, |z t-z' t| ≤ δ) (j i : ι) :
    |guess g k j z i - guess g k j z' i| ≤
      (1+((Fintype.card ι:ℝ)-1)*inverseCost g k)*δ := by
  let s := univ.erase j
  have card : (s.card:ℝ) = (Fintype.card ι:ℝ)-1 := by
    have hp : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
    rw [show s.card=Fintype.card ι-1 from by rw [show s=univ.erase j from rfl,
      card_erase_of_mem (mem_univ _),card_univ],Nat.cast_sub hp,Nat.cast_one]
  unfold guess
  dsimp only
  rw [←card,add_mul,one_mul,mul_assoc]
  split
  · rw [sub_sub_sub_comm,←sum_sub_distrib]
    apply (abs_sub _ _).trans
    refine add_le_add (h _ (by omega)) ((abs_sum_le_sum_abs _ _).trans ?_)
    rw [← nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun l hl => entry_near g k z z' δ hd h j l (mem_erase.mp hl).1)
  · rename_i hij
    have hm : (1:ℝ) ≤ s.card := by
      exact_mod_cast show 1 ≤ s.card from card_pos.mpr ⟨i,mem_erase.mpr ⟨hij,mem_univ _⟩⟩
    exact (entry_near g k z z' δ hd h j i hij).trans ((le_mul_of_one_le_left
      (mul_nonneg (ipos _ _) hd) hm).trans (le_add_of_nonneg_left hd))

/-- Each of the |ι| sparse candidates is Lipschitz on all codes, and
its value only depends on the first 2k−1 entries. -/
theorem list_lipschitz (k : ℕ) (hk : 1 ≤ k) (z z' : Seq) (δ : ℝ) (hd : 0 ≤ δ)
    (h : ∀ t < 2*k-1, |z t-z' t| ≤ δ) (j i : ι) :
    |candidate g k z j i - candidate g k z' j i| ≤
       2*(1+((Fintype.card ι:ℝ)-1)*inverseCost g k)*δ := by
  have hu := whole_near g k hk z z' δ hd h j
  have hn := (abs_nonneg _).trans (hu i)
  have a := soft_shift k _ _ _ hn hu i
  have b := soft_shift k (guess g k j z') (guess g k j z) _ hn
     (fun l => by rw [abs_sub_comm]; exact hu l) i
  unfold candidate
  rw [abs_le,mul_assoc]
  constructor <;> linarith

end P09M
