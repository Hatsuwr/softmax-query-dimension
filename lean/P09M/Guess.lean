module

public import P09M.Lipschitz

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

/-! The one-fewer-moment construction up to the final soft threshold.
The input data here are sequences. Only the first 2k−1 moments are
needed, as expressed by guess_local. -/
variable (g : Grid ι)

def lowered (j : ι) (z : Seq) : Seq := fun t => z (t+1)-g.x j*z t

def killed (w : ι → ℝ) (j : ι) := fun i => (g.x i-g.x j)*w i

theorem lower_eq (s : Finset ι) (w : ι → ℝ) (j : ι) :
    lowered g j (moments g s w) = moments g (s.erase j) (killed g w j) := by
  funext t
  unfold lowered moments
  rw [mul_sum,←sum_sub_distrib]
  have h : ∑ i ∈ s, killed g w j i * g.x i ^ t =
           ∑ i ∈ s.erase j, killed g w j i * g.x i ^ t := by
    by_cases hj : j ∈ s
    · conv => lhs; rw [←add_sum_erase _ _ hj]
      simp [killed]
    · rw [erase_eq_of_notMem hj]
  rw [←h]
  refine sum_congr rfl (fun i _ => ?_)
  unfold killed
  rw [pow_succ]
  ring

omit [DecidableEq ι] in
theorem readout_local (k : ℕ) (i : ι) (z z' : Seq) (h : ∀ t < 2*k, z t=z' t) :
    readout g k i z = readout g k i z' := by
  have a := readout_lipschitz g i (le_refl 0) (show Near k z z' 0 from
    fun t ht => by rw [h t ht,sub_self,abs_zero])
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at a
  exact a

variable [Fintype ι]

def guess (k : ℕ) (j : ι) (z : Seq) (i : ι) : ℝ :=
  let entry (l : ι) := readout g (k-1) l (lowered g j z) / (g.x l-g.x j)
  if i=j then z 0 - ∑ l ∈ univ.erase j, entry l else entry i

theorem guess_local (k : ℕ) (hk : 1 ≤ k) (j : ι) (z z' : Seq)
    (h : ∀ t < 2*k-1, z t=z' t) : guess g k j z = guess g k j z' := by
  have e (i : ι) : readout g (k-1) i (lowered g j z) =
       readout g (k-1) i (lowered g j z') := by
    apply readout_local
    intro t ht
    rw [lowered,lowered,h (t+1) (by omega),h t (by omega)]
  funext i
  simp only [guess,e,h 0 (by omega)]

theorem guess_exact (s : Finset ι) (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0)
    (k : ℕ) (j : ι) (hc : (s.erase j).card ≤ k-1) :
    guess g k j (moments g s w) = w := by
  have ws' (i : ι) (hi : i ∉ s.erase j) : killed g w j i = 0 := by
    by_cases hj : i=j
    · simp [killed,hj]
    · rw [killed,ws i (fun h => hi (mem_erase.mpr ⟨hj,h⟩)),mul_zero]
  have h (i : ι) (hi : i ≠ j) :
      readout g (k-1) i (lowered g j (moments g s w)) / (g.x i - g.x j) = w i := by
    have nz := abs_pos.mp (zero_lt_one.trans_le (g.sep i j hi))
    rw [lower_eq,exact_readout g _ _ ws' _ hc,killed,mul_div_cancel_left₀ _ nz]
  funext i
  unfold guess
  dsimp only
  split
  · rename_i hij
    rw [sum_congr (g:=w) rfl (fun l hl => h l (mem_erase.mp hl).1),hij]
    have he : moments g s w 0 = ∑ l, w l := by
      simp only [moments,pow_zero,mul_one]
      exact sum_subset (subset_univ _) (fun i _ hi => ws i hi)
    rw [he,←add_sum_erase _ _ (mem_univ j),add_sub_cancel_right]
  · exact h i (by assumption)

end P09M
