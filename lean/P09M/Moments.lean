module

public import P09M.Cardinal

@[expose] public section

noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]

variable (g : Grid ι)

def moments (s : Finset ι) (w : ι → ℝ) : Seq := fun l => ∑ i ∈ s, w i * g.x i ^ l

def H (k : ℕ) (c z : Seq) (t : ℕ) := applyAt k c (fun i => z (t+i))

def R (k : ℕ) (c z : Seq) (u : ℝ) : Seq := fun t => H k c z (t+1) - u * H k c z t

omit [DecidableEq ι] in
theorem expand (s : Finset ι) (w : ι → ℝ) (k : ℕ) (c : Seq) (t : ℕ) :
    H k c (moments g s w) t = ∑ i ∈ s, w i * g.x i^t * pol k c (g.x i) := by
  simp only [H,applyAt,moments,pol,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [pow_add]
  ring

theorem separate (s : Finset ι) (w : ι → ℝ) (k : ℕ) (c : Seq) (j : ι)
    (ws : ∀ i, i ∉ s → w i = 0) (h : pol k c (g.x j) = 1) :
    H k c (moments g s w) 0 - w j = ∑ i ∈ s.erase j, w i * pol k c (g.x i) := by
  simp only [expand,pow_zero,mul_one]
  by_cases hj : j ∈ s
  · conv => lhs; lhs; rw [←add_sum_erase _ _ hj]
    rw [h,mul_one,add_sub_cancel_left]
  · rw [erase_eq_of_notMem hj,ws _ hj,sub_zero]

def diff (w : ι → ℝ) (j : ι) (k : ℕ) (c : Seq) (i : ι) :=
  (g.x i - g.x j)*w i*pol k c (g.x i)

theorem residual (s : Finset ι) (w : ι → ℝ) (k : ℕ) (c : Seq) (j : ι) :
    R k c (moments g s w) (g.x j) = moments g (s.erase j) (diff g w j k c) := by
  funext t
  unfold R
  rw [expand,expand,moments,mul_sum,←sum_sub_distrib]
  have h : ∑ i ∈ s, diff g w j k c i * g.x i ^ t =
           ∑ i ∈ s.erase j, diff g w j k c i * g.x i ^ t := by
    by_cases hj : j ∈ s
    · conv => lhs; rw [←add_sum_erase _ _ hj]
      simp [diff]
    · rw [erase_eq_of_notMem hj]
  rw [←h]
  refine sum_congr rfl (fun i _ => ?_)
  unfold diff
  rw [pow_succ]
  ring

theorem recover (s : Finset ι) (w : ι → ℝ) (k : ℕ) (hk : s.card ≤ k)
    {i : ι} (hi : i ∈ s) (b : ℝ) (hb : 0 ≤ b) (h : ∀ t < k, |moments g s w t| ≤ b) :
    |w i| ≤ g.cost k * b := by
  obtain ⟨c,hm,hp,hz⟩ := cardinal g (s.erase i) i (notMem_erase _ _) k
    ((card_erase_lt_of_mem hi).trans_le hk)
  have e : H k c (moments g s w) 0 = w i := by
    simp only [expand,pow_zero,mul_one]
    rw [←add_sum_erase _ _ hi,hp,mul_one,sum_eq_zero (fun j hj => by rw [hz _ hj,mul_zero]),add_zero]
  rw [←e]
  exact (apply_bound k c _ b (fun l hl => by simpa using h l hl)).trans
     (mul_le_mul_of_nonneg_right hm hb)

end P09M
