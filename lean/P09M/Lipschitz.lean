module

public import P09M.Perturb
public import P09M.Exact

@[expose] public section

/-! Global perturbation bound even for inconsistent observations.
No uniqueness or continuity of the optimizing polynomial is required. -/
noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]


omit [DecidableEq ι]
variable (g : Grid ι) {k : ℕ} {z z' : Seq} {δ : ℝ}

def lip (k : ℕ) := charge g k * (1+drift g k)

theorem best_transfer (j : ι) (σ : ℝ) (hs : |σ| ≤ 1)
    (hd : 0 ≤ δ) (h : Near k z z' δ) :
    best g k j z σ ≤ best g k j z' σ + lip g k*δ := by
  apply best_le
  intro v hv
  rcases hv with rfl|⟨c,b,hc,hp,hb,hr,rfl⟩
  · exact add_nonneg (best_ge g _ _ _ _ hs (zero_score _ _ _ _ _))
      (mul_nonneg (mul_nonneg (charge_nn g _) (by linarith [drift_nn g k])) hd)
  have h' : σ * H k c z' 0 - charge g k*(b+drift g k*δ) ≤ best g k j z' σ :=
    best_ge g _ _ _ _ hs (Or.inr ⟨c,_,hc,hp,
      add_nonneg hb (mul_nonneg (drift_nn g k) hd),transfer g hc hd h hr,rfl⟩)
  have he := (signed _ _ hs).trans (H_change g hc hd h 0 (Nat.zero_le _))
  unfold lip
  linarith

/-- The exact stated full-space Lipschitz constant for the two programs. -/
theorem readout_lipschitz (j : ι) (hd : 0 ≤ δ) (h : Near k z z' δ) :
    |readout g k j z - readout g k j z'| ≤
      2*k*g.cost k*(1+(1+g.M)*(k*g.cost k))*δ := by
  have f (σ : ℝ) (hs : |σ| ≤ 1) :
      best g k j z σ ≤ best g k j z' σ + lip g k*δ ∧
      best g k j z' σ ≤ best g k j z σ + lip g k*δ :=
    ⟨best_transfer _ _ _ hs hd h,best_transfer _ _ _ hs hd (near_symm h)⟩
  obtain ⟨p,q⟩ := f 1 (by norm_num)
  obtain ⟨r,s⟩ := f (-1) (by norm_num)
  unfold lip drift charge at *
  unfold readout
  rw [abs_le]
  constructor <;> linarith

end P09M
