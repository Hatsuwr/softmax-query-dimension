"""Exact three-query witnesses for the signed-axis ratio obstruction."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions.")


def exp_bounds(x):
    # After degree 32, successive terms have ratio at most x/34.
    assert 0 <= x <= 9
    term = total = F(1)
    for k in range(1, 33):
        term *= x / k
        total += term
    return total, total + term * x / 33 / (1 - x / 34)


def witness(u, v, floor):
    n, radius = 12, F("8.7")
    assert u*u + v*v <= radius*radius
    lo, hi = exp_bounds(u)
    other, _ = exp_bounds(v)
    # True coordinate minus 1/2 on the center and either endpoint.
    center_lo = (lo - 1/lo) / (2 * (2*(n-1) + hi + 1/lo))
    end_hi = (hi - 1/hi) / (2 * (2*(n-2) + lo + other))
    assert (center_lo - end_hi) / 2 > floor > F("0.15")
    print("u =", u, "v =", v, "half-drop exceeds", floor)


witness(F(5), F(7), F("0.188"))
witness(F("4.84"), F("7.22"), F("0.192"))

# Exercise the monotonicity argument on rational scores with signed weights.
# The universal lower bound uses the proof in the paper, not this finite grid.
scores = (F(1, 5), F(1), F(5))
tested = 0
for a, b, c, d in product(range(-2, 3), repeat=4):
    if min(c + d*s for s in scores[::2]) <= 0:
        continue
    assert c + d > 0
    y = [max(0, min(1, (a + b*s) / (c + d*s))) for s in scores]
    assert min(y[0], y[2]) <= y[1] <= max(y[0], y[2])
    tested += 1
assert tested == 200
print("Clipped signed ratios tested", tested)
