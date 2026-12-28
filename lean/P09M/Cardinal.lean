module

public import P09M.Stencil

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*}

structure Grid (ι : Type*) where
  x : ι → ℝ
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ i, |x i| ≤ M
  sep : ∀ i j, i ≠ j → 1 ≤ |x i-x j|

variable (g : Grid ι)

def Grid.cost (k : ℕ) : ℝ := (1+g.M)^(k-1)

theorem cost_ge (k : ℕ) : 1 ≤ g.cost k :=
   one_le_pow₀ (by linarith [g.nonneg])

theorem cost_pos (k : ℕ) : 0 < g.cost k :=
  zero_lt_one.trans_le (cost_ge g k)

def singleOne : Seq := fun l => if l=0 then 1 else 0

theorem first_mass (k : ℕ) (hk : 0 < k) : mass k singleOne = 1 := by
  unfold mass singleOne
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · simp
  · intro i _ h
    simp [h]

theorem first_pol (k : ℕ) (hk : 0 < k) (x : ℝ) : pol k singleOne x = 1 := by
  unfold pol applyAt singleOne
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hk)]
  · simp
  · intro i _ h
    simp [h]

variable [DecidableEq ι]

theorem cardinal (s : Finset ι) (j : ι) (hj : j ∉ s) (k : ℕ) (hc : s.card < k) :
    ∃ c, mass k c ≤ g.cost k ∧ pol k c (g.x j)=1 ∧
      ∀ i ∈ s, pol k c (g.x i)=0 := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have hk : 0 < k := by simpa using hc
    exact ⟨singleOne,(first_mass k hk).le.trans (cost_ge g k),
      first_pol k hk _,fun i h => (notMem_empty i h).elim⟩
  | @insert i s hi ih =>
    rw [mem_insert,not_or] at hj
    obtain ⟨hji,hj⟩ := hj
    rw [card_insert_of_notMem hi] at hc
    cases k with
    | zero => omega
    | succ k =>
      have hk : 0 < k := by omega
      obtain ⟨c,hm,hp,hz⟩ := ih hj k (by omega)
      have sep := g.sep j i hji
      have nz : g.x j-g.x i ≠ 0 := by
        exact abs_pos.mp (zero_lt_one.trans_le sep)
      refine ⟨up k c (g.x i) (g.x j-g.x i), ?_, ?_, ?_⟩
      · apply (up_mass _ _ _ _ sep).trans
        have e : g.cost (k+1) = (1+g.M)*g.cost k := by
          simp only [Grid.cost,Nat.add_sub_cancel]
          conv => lhs; rw [←Nat.sub_add_cancel hk,pow_succ']
        rw [e]
        exact mul_le_mul (by linarith [g.bound i]) hm
          (sum_nonneg (fun _ _ => abs_nonneg _)) (by linarith [g.nonneg])
      · rw [up_pol,hp,mul_one,div_self nz]
      · intro u hu
        rcases mem_insert.mp hu with rfl|h
        · rw [up_pol,sub_self,zero_mul,zero_div]
        · rw [up_pol,hz u h,mul_zero,zero_div]

theorem mass_term {k : ℕ} (c : Seq) (l : ℕ) (hl : l < k) : |c l| ≤ mass k c :=
  single_le_sum (f:=fun i => |c i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hl)

theorem apply_bound (k : ℕ) (c z : Seq) (A : ℝ) (h : ∀ l < k, |z l| ≤ A) :
   |applyAt k c z| ≤ mass k c*A := by
  unfold applyAt mass
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (abs_nonneg _)

end P09M
