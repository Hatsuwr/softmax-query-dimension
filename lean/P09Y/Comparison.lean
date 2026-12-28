module

public import P09Y.Second

@[expose] public section

/-! Combine the paths using the two actual endpoints. In the notation of
the rebalancing lemma the initial point belongs to Y and the final point
to X. The comparison concerns the displayed quotient for J. -/
noncomputable section
namespace P09Y
open P09X Real Set

theorem two_legs {s d x y h k β : ℝ} (p : Region s d)
    (hxy : y < x) (hy : d < y) (hh : |h| < 1) (hk : k < 1) (kp : 0 < k)
    (ht : h < k) (hb : 0 ≤ β) (he : energy s d h = energy x y k) :
    J β s d h < J β x y k := by
  let E := energy x y k
  have hd := p.dpos
  have yp := hd.trans hy
  have q : 2*(1+k)*y^2 < E := beyond yp hxy (by linarith)
  have z : 2*(1+k)*d^2 < E :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hy.le 2)
      (by positivity)) q
  have left : level E d h = s := level_recovers hd p.gt (abs_lt.mp hh).1 he
  have right : level E y k = x := level_recovers yp hxy (by linarith) rfl
  have p' : Region (level E d h) d := by rwa [left]
  have mid := advance p' (level_h_decreases hd ht z).le le_rfl (level_gt z)
  have a := first_leg p' hh (by rwa [abs_of_pos kp]) hb ht z
  have b := second_leg mid kp hk hb hy q
  rw [left] at a
  rw [right] at b
  exact a.trans b

/-- The last case of the rebalancing argument, expressed using only the
endpoint conditions. In particular neither persistence of the band nor
positivity of the quotient along the two paths is assumed. -/
theorem rebalancing_quotient {sY dY sX dX h β : ℝ}
    (hp : 0 < h) (hh : h < 1) (hb : 0 ≤ β)
    (hd : 0 < dY) (hsY : dY < sY) (hsX : dX < sX) (hy : dY < dX)
    (he : sY^2 + dY^2 - 2*h*sY*dY = sX^2 + dX^2 + 2*h*sX*dX)
    (region : V dY ≤ U sY) :
    J β sY dY (-h) < J β sX dX h := by
  apply two_legs ⟨hd,hsY,region⟩ hsX hy _ hh hp (by linarith) hb
  · unfold energy
    linarith
  · rwa [abs_neg,abs_of_pos hp]

end P09Y
