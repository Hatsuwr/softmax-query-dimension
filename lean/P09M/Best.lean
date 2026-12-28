module

public import P09M.Error

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι]
variable (g : Grid ι)

def scores (k : ℕ) (j : ι) (z : Seq) (σ : ℝ) : Set ℝ :=
   {v | v = 0 ∨ ∃ (c : Seq) (b : ℝ), (∀ l < k, |c l| ≤ g.cost k) ∧ pol k c (g.x j)=1 ∧
     0 ≤ b ∧ (∀ t < k, |R k c z (g.x j) t| ≤ b) ∧ v=σ * H k c z 0-charge g k*b}

def best (k : ℕ) (j : ι) (z : Seq) (σ : ℝ) := sSup (scores g k j z σ)

def readout (k : ℕ) (j : ι) (z : Seq) := best g k j z 1 - best g k j z (-1)

theorem mass_bound (k : ℕ) (c : Seq) (hc : ∀ l < k, |c l| ≤ g.cost k) :
    mass k c ≤ charge g k := by
  calc
    _ ≤ ∑ _i ∈ range k, g.cost k := sum_le_sum (fun i hi => hc i (mem_range.mp hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,charge]

theorem zero_score (k : ℕ) (j : ι) (z : Seq) (σ : ℝ) :
    0 ∈ scores g k j z σ := Or.inl rfl

theorem signed (σ e : ℝ) (hs : |σ| ≤ 1) : σ * e ≤ |e| := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

theorem scores_bounded (k : ℕ) (j : ι) (z : Seq) (σ : ℝ) (hs : |σ| ≤ 1) :
    BddAbove (scores g k j z σ) := by
  let b := ∑ l ∈ range k, |z l|
  have hb : 0 ≤ b := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨charge g k*b, ?_⟩
  intro x hx
  rcases hx with rfl|⟨c,u,hc,_,hu,_,rfl⟩
  · exact mul_nonneg (charge_nn _ _) hb
  apply (sub_le_self _ (mul_nonneg (charge_nn g k) hu)).trans
  apply (signed _ _ hs).trans
  have h (l : ℕ) (hl : l<k) : |z (0+l)| ≤ b := by
    rw [zero_add]
    exact single_le_sum (f:=fun i => |z i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hl)
  exact (apply_bound _ _ _ b h).trans (mul_le_mul_of_nonneg_right (mass_bound _ _ _ hc) hb)

theorem best_ge (k : ℕ) (j : ι) (z : Seq) (σ : ℝ) (hs : |σ| ≤ 1) {v : ℝ}
    (h : v ∈ scores g k j z σ) : v ≤ best g k j z σ :=
  le_csSup (scores_bounded _ _ _ _ _ hs) h

theorem best_le (k : ℕ) (j : ι) (z : Seq) (σ A : ℝ)
    (h : ∀ v ∈ scores g k j z σ, v ≤ A) : best g k j z σ ≤ A :=
   csSup_le ⟨0,zero_score _ _ _ _ _⟩ h

end P09M
