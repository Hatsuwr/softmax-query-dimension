"""Five axes. Integer certificate, Python >=3.10. No third-party libraries."""

from math import isqrt
from functools import lru_cache

# Inputs are in units of 1/R. Enclosures use units of 1/M.
R = 10**8
M = 10**20
A = 45 * R * R // 4
num, den = 4899, 100000


def up(a, b):
    return (a + b - 1) // b


@lru_cache(maxsize=80000)
def hyp(x):
    """Lower and upper bounds for sinh and cosh on [0,4]."""
    assert 0 <= x <= 4 * R
    low = high = M
    sl = su = 0
    cl = cu = M
    for j in range(1, 41):
        low = low * x // (R * j)
        high = up(high * x, R * j)
        if j % 2:
            sl += low
            su += high
        else:
            cl += low
            cu += high
    # Successive ratios beyond order 40 are below 1/10.
    return sl, su + high, cl, cu + high


def too_costly(s, d):
    rem = A - 4 * (s * s + d * d)
    if rem < 0:
        return True
    # Is asinh(sinh(s)*cosh(d)) greater than sqrt(rem)?
    return hyp(s)[0] * hyp(d)[2] > M * hyp(isqrt(rem) + 1)[1]


def below_target(s, d):
    # R(s,d) = z/(2*(10+4 cosh(s) cosh(d)+sqrt(1+z*z))).
    l, u, c, _ = hyp(s)
    _, _, k, h = hyp(d)
    lower = 10 * M * M + 4 * c * k + isqrt(M**4 + (l * k) ** 2)
    return den * u * h < 2 * num * lower


def bound(d0, d1):
    # Obtain a separating s for the entire interval or bisect in d.
    l, h = -1, 2 * R
    while h - l > 1:
        mid = (l + h) // 2
        if too_costly(mid, d0):
            h = mid
        else:
            l = mid
    assert too_costly(h, d0)
    if below_target(h, d1):
        return 1
    assert d1 - d0 >= 2
    mid = (d0 + d1) // 2
    return bound(d0, mid) + bound(mid, d1)


def lower():
    p = [185672420] * 2 + [120487211] * 3
    v = [101020006] * 2 + [175204562] * 3
    for a in (p, v):
        assert sum(t * t for t in a) < A
    D, E = [10 * M + sum(hyp(t)[3] for t in a) for a in (p, v)]
    for t, w in zip(p, v):
        c = hyp(t)[0] * E + hyp(w)[0] * D
        assert den * c > 4 * num * D * E


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lower()
    count = bound(0, 2 * R)
    print(
        "Two profiles above 4899/100000. Single-profile upper bound verified on",
        count,
        "intervals.",
    )
