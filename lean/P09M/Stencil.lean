module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Lagrange interpolation with a dimension-free coefficient bound.
Represent degree < k polynomials by their first k real coefficients. -/
noncomputable section
namespace P09M
open Finset
variable {ι : Type*} [DecidableEq ι]


abbrev Seq := ℕ → ℝ

def applyAt (k : ℕ) (c z : Seq) : ℝ := ∑ l ∈ range k, c l * z l

def pol (k : ℕ) (c : Seq) (x : ℝ) : ℝ := applyAt k c (fun l => x^l)

def mass (k : ℕ) (c : Seq) : ℝ := ∑ l ∈ range k, |c l|

def shifted (c : Seq) : Seq
  | 0 => 0
  | l+1 => c l

def up (k : ℕ) (c : Seq) (a b : ℝ) : Seq :=
   fun l => (shifted c l - a * (if l<k then c l else 0))/b

theorem up_at (k : ℕ) (c z : Seq) (a b : ℝ) :
   applyAt (k+1) (up k c a b) z =
   (applyAt k c (fun l => z (l+1)) - a * applyAt k c z)/b := by
  simp only [applyAt,up,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←sum_mul]
  congr 1
  simp only [sub_mul,mul_assoc a,sum_sub_distrib,
    ←mul_sum]
  rw [sum_range_succ' (fun i => shifted c i * z i),
      sum_range_succ (fun i => (if i<k then c i else 0)*z i)]
  simp only [shifted,zero_mul,add_zero,lt_self_iff_false,ite_false]
  rw [sum_congr (s₂:=range k) (f:=fun i => (if i<k then c i else 0)*z i) (g:=fun i => c i*z i) rfl
    (fun i h => by rw [ite_eq_left (mem_range.mp h)])]

theorem up_pol (k : ℕ) (c : Seq) (a b x : ℝ) :
    pol (k+1) (up k c a b) x = (x-a)*pol k c x/b := by
  unfold pol
  rw [up_at,sub_mul]
  simp only [applyAt,pow_succ',←mul_sum,mul_left_comm (c _) x]

theorem up_mass (k : ℕ) (c : Seq) (a b : ℝ) (hb : 1 ≤ |b|) :
    mass (k+1) (up k c a b) ≤ (1+|a|)*mass k c := by
  unfold mass
  calc
    _ ≤ ∑ i ∈ range (k+1), (|shifted c i| + |a| *(if i<k then |c i| else 0)) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [up,abs_div]
      apply (div_le_self (abs_nonneg _) hb).trans
      apply (abs_sub _ _).trans
      rw [abs_mul]
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib, ←mul_sum, sum_range_succ' (fun i => |shifted c i|),
        sum_range_succ (fun i => if i<k then |c i| else 0)]
      simp only [shifted,abs_zero,add_zero,lt_self_iff_false,ite_false]
      have h : (∑ i ∈ range k, (if i<k then |c i| else 0)) = ∑ i ∈ range k, |c i| :=
        sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
      rw [h,add_mul,one_mul]

end P09M
