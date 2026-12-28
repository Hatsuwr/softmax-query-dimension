module

public import P09M.Moments

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

variable (g : Grid ι)

def charge (k : ℕ) := (k:ℝ) * g.cost k

omit [DecidableEq ι] in
theorem charge_nn (k : ℕ) : 0 ≤ charge g k := mul_nonneg (Nat.cast_nonneg _) (cost_pos g k).le

theorem remainder (s : Finset ι) (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0) (j : ι)
    (k : ℕ) (hc : s.card ≤ k) (c : Seq) (hp : pol k c (g.x j) = 1)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ t < k, |R k c (moments g s w) (g.x j) t| ≤ b) :
    |H k c (moments g s w) 0 - w j| ≤ charge g k * b := by
  rw [separate g s w k c j ws hp]
  rw [residual] at h
  have hc' := (card_erase_le (a:=j) (s:=s)).trans hc
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s.erase j, g.cost k * b := by
      refine sum_le_sum (fun i hi => ?_)
      apply le_trans _ (recover g _ _ k hc' hi b hb h)
      rw [diff,mul_assoc,abs_mul (g.x i-g.x j)]
      exact le_mul_of_one_le_left (abs_nonneg _) (g.sep i j (mem_erase.mp hi).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,charge,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (mul_nonneg (cost_pos g _).le hb)

theorem witness (s : Finset ι) (w : ι → ℝ) (ws : ∀ i, i ∉ s → w i = 0) (j : ι) (hj : j ∈ s)
    (k : ℕ) (hc : s.card ≤ k) :
    ∃ c, (∀ l < k, |c l| ≤ g.cost k) ∧ pol k c (g.x j)=1 ∧
       H k c (moments g s w) 0 = w j ∧ ∀ t, R k c (moments g s w) (g.x j) t=0 := by
  obtain ⟨c,hm,hp,hz⟩ := cardinal g (s.erase j) j (notMem_erase _ _) k
    ((card_erase_lt_of_mem hj).trans_le hc)
  refine ⟨c,fun l hl => (mass_term c l hl).trans hm,hp,sub_eq_zero.mp ?_,?_⟩
  · rw [separate g s w k c j ws hp]
    exact sum_eq_zero fun i hi => by rw [hz _ hi,mul_zero]
  · intro t
    rw [residual,moments]
    exact sum_eq_zero fun i hi => by rw [diff,hz _ hi,mul_zero,zero_mul]

end P09M
