module

public import P09M.Best

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι]
variable (g : Grid ι) {k : ℕ} {c z z' : Seq} {δ : ℝ}

def Near (k : ℕ) (z z' : Seq) (δ : ℝ) := ∀ i < 2*k, |z i-z' i| ≤ δ

theorem near_symm (h : Near k z z' δ) : Near k z' z δ := by
  intro i hi
  rw [abs_sub_comm]
  exact h i hi

theorem H_change (hc : ∀ i < k, |c i| ≤ g.cost k) (hd : 0 ≤ δ)
    (h : Near k z z' δ) (t : ℕ) (ht : t ≤ k) :
    |H k c z t - H k c z' t| ≤ charge g k*δ := by
  have e : H k c z t - H k c z' t = applyAt k c (fun i => z (t+i)-z' (t+i)) := by
    simp only [H,applyAt,mul_sub,sum_sub_distrib]
  rw [e]
  exact (apply_bound _ _ _ δ (fun i hi => h _ (by omega))).trans
     (mul_le_mul_of_nonneg_right (mass_bound _ _ _ hc) hd)

def drift (k : ℕ) := (1+g.M)*charge g k

theorem drift_nn (k : ℕ) : 0 ≤ drift g k :=
   mul_nonneg (by linarith [g.nonneg]) (charge_nn _ _)

theorem R_change (hc : ∀ i < k, |c i| ≤ g.cost k) (hd : 0 ≤ δ)
    (h : Near k z z' δ) (j : ι) (t : ℕ) (ht : t < k) :
    |R k c z (g.x j) t - R k c z' (g.x j) t| ≤ drift g k*δ := by
  unfold R
  rw [sub_sub_sub_comm,←mul_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,drift,add_mul,one_mul,add_mul,mul_assoc]
  exact add_le_add (H_change g hc hd h _ ht)
    (mul_le_mul (g.bound j) (H_change g hc hd h _ ht.le) (abs_nonneg _) g.nonneg)

theorem transfer (hc : ∀ i < k, |c i| ≤ g.cost k) (hd : 0 ≤ δ)
    (h : Near k z z' δ) {j : ι} {b : ℝ} (hr : ∀ i < k, |R k c z (g.x j) i| ≤ b) :
    ∀ i < k, |R k c z' (g.x j) i| ≤ b+drift g k*δ := by
  intro i hi
  have hh := (abs_sub_abs_le_abs_sub (R k c z' (g.x j) i) (R k c z (g.x j) i)).trans
    (R_change g hc hd (near_symm h) j i hi)
  linarith [hr i hi]

end P09M
