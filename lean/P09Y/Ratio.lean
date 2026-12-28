module

public import P09Y.Numerator

@[expose] public section

/-! Positivity, persistence of the comparison region, and the strict
comparison of the quotient from componentwise estimates. -/
noncomputable section
namespace P09Y
open P09X Real Set

structure Region (s d : ℝ) : Prop where
  dpos : 0 < d
  gt : d < s
  band : V d ≤ U s

theorem s_pos {s d : ℝ} (p : Region s d) : 0 < s := p.dpos.trans p.gt

theorem advance {s d x y : ℝ} (p : Region s d) (hx : x ≤ s) (hy : d ≤ y)
    (hxy : y < x) : Region x y := by
  have yp := p.dpos.trans_le hy
  have xp := yp.trans hxy
  have hv : V y ≤ V d :=
    sub_le_sub_left (W_increasing.monotoneOn p.dpos yp hy) 1
  exact ⟨yp,hxy,hv.trans (p.band.trans (U_decreasing.antitoneOn xp (s_pos p) hx))⟩

theorem N₀_pos {s d h : ℝ} (p : Region s d) (hh : |h| < 1) : 0 < N₀ s d h := by
  have u := tanh_pos (s_pos p)
  have e := (ell_bounds p.dpos).1
  have r0 := r_pos p.dpos
  have a : 0 < V d := r0.trans (V_gt_r p.dpos)
  have q : ell d < V d := mul_lt_of_lt_one_right a (tanh_lt_one d)
  have g : -1 < h*tanh s := by
    nlinarith [(abs_lt.mp hh).1, tanh_lt_one s]
  have h0 : -ell d < h*tanh s*ell d := by
    simpa only [neg_one_mul] using mul_lt_mul_of_pos_right g e
  exact mul_pos (div_pos (cosh_pos d) (cosh_pos s)) (by linarith [p.band])

theorem N₁_pos {s d : ℝ} (p : Region s d) : 0 < N₁ s d := by
  have a : 1 - W d ≤ U s := p.band
  unfold N₁
  nlinarith [tanh_pos (s_pos p),tanh_lt_one s]

theorem D₀_pos {s d h : ℝ} (p : Region s d) (hh : |h| < 1) : 0 < D₀ s d h := by
  have sp := s_pos p
  have d0 := p.dpos
  have h0 : -d < h*d := by
    simpa only [neg_one_mul] using mul_lt_mul_of_pos_right (abs_lt.mp hh).1 d0
  have t : tanh s ^ 2 < 1 := by nlinarith [tanh_pos sp,tanh_lt_one s]
  have e : h*d*tanh s^2/s > -1 := by
    rw [gt_iff_lt, lt_div_iff₀ sp]
    nlinarith [p.gt,mul_le_mul_of_nonneg_right h0.le (sq_nonneg (tanh s))]
  exact mul_pos (div_pos (cosh_pos s) (cosh_pos d)) (by linarith)

theorem D₁_pos {s d : ℝ} (p : Region s d) : 0 < D₁ s d := by
  have sp := s_pos p
  have v : 0 < d*tanh d := mul_pos p.dpos (tanh_pos p.dpos)
  have a : d*tanh d < d := mul_lt_of_lt_one_right p.dpos (tanh_lt_one d)
  unfold D₁ U
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ sp,one_mul]
  exact (mul_lt_of_lt_one_right v (tanh_lt_one s)).trans (a.trans p.gt)

theorem prefactor_le {d y : ℝ} (hd : 0 < d) (hy : d ≤ y) :
    d*tanh d ≤ y*tanh y :=
  mul_le_mul hy (tanh_strict.monotone hy) (tanh_pos hd).le (hd.trans_le hy).le

theorem N₁_le {s d x y : ℝ} (p : Region s d) (hx : x ≤ s) (hy : d ≤ y)
    (hxy : y < x) : N₁ s d ≤ N₁ x y := by
  have pp := advance p hx hy hxy
  apply sub_le_sub
  · exact add_le_add (W_increasing.monotoneOn p.dpos pp.dpos hy)
      (U_decreasing.antitoneOn (s_pos pp) (s_pos p) hx)
  · exact pow_le_pow_left₀ (tanh_pos (s_pos pp)).le (tanh_strict.monotone hx) 2

theorem D₁_le {s d x y : ℝ} (p : Region s d) (hx : x ≤ s) (hy : d ≤ y)
    (hxy : y < x) : D₁ x y ≤ D₁ s d := by
  have pp := advance p hx hy hxy
  apply sub_le_sub_left
  exact mul_le_mul (prefactor_le p.dpos hy) (U_decreasing.antitoneOn (s_pos pp) (s_pos p) hx)
    (div_pos (tanh_pos (s_pos p)) (s_pos p)).le (mul_pos pp.dpos (tanh_pos pp.dpos)).le

theorem J_lt {s d h x y k β : ℝ} (p : Region s d) (hh : |h| < 1) (hk : |k| < 1)
    (hb : 0 ≤ β) (hx : x ≤ s) (hy : d ≤ y) (hxy : y < x)
    (hn : N₀ s d h < N₀ x y k) (he : D₀ x y k < D₀ s d h) :
    J β s d h < J β x y k := by
  have pp := advance p hx hy hxy
  have g := add_pos_of_pos_of_nonneg (N₀_pos p hh) (mul_nonneg hb (N₁_pos p).le)
  have h0 := add_pos_of_pos_of_nonneg (D₀_pos pp hk) (mul_nonneg hb (D₁_pos pp).le)
  have a := add_lt_add_of_lt_of_le hn (mul_le_mul_of_nonneg_left (N₁_le p hx hy hxy) hb)
  have b := add_lt_add_of_lt_of_le he (mul_le_mul_of_nonneg_left (D₁_le p hx hy hxy) hb)
  have c := (div_lt_div_of_pos_left g h0 b).trans (div_lt_div_of_pos_right a h0)
  exact (mul_lt_mul_of_pos_left c (mul_pos p.dpos (tanh_pos p.dpos))).trans_le
    (mul_le_mul_of_nonneg_right (prefactor_le p.dpos hy) (div_pos (g.trans a) h0).le)

end P09Y
