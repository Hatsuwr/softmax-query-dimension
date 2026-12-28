"""Exact full-mask checks for the first 18 records. Python 3.12, standard library."""
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, factorial, gcd, isqrt, lcm
from pathlib import Path
from struct import unpack
import json
import sys

if not __debug__:
    raise RuntimeError("Use Python without -O or -OO. Assertions verify the certificates.")

HERE = Path(__file__).resolve().parent
EPS = F(101, 50000)
ETA = F(1, 10**8)
N, M = 176, 65536
RADII = [13, 15, 27]*2 + [17, 24, 18]*2 + [17, 19, 25]*2
DIMENSIONS = [4, 5, 3, 5, 4, 3, 4, 3, 4, 3, 3, 4, 8, 8, 6, 8, 10, 7]


def records(path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == "1e1bcbd57bc91cf6f73c8c5bcb50bdde0debb5b3e13867ba1c51ece3d1613483"
    assert data[:8] == b"NSP09F1\0"
    offset = 12 + int.from_bytes(data[8:12], "little")
    head, raw = json.loads(data[12:offset]), data[offset:]
    assert sha256(raw).hexdigest() == head["payload_sha256"]
    assert len(head["records"]) == 18
    pos = 0
    for r, rec in enumerate(head["records"]):
        d = rec["d"]
        assert d == 16 << (r//6)
        assert (rec["ideal_min_up16"] + 65535)//65536 == RADII[r]
        fields = {}
        for field, rows in [("K", N), ("V", N), ("Q", 8)]:
            meta = rec["arrays"][field]
            assert meta["shape"] == [rows, d] and meta["offset"] == pos
            assert meta["bytes"] == 4*rows*d
            buf = raw[pos:pos+meta["bytes"]]
            pos += len(buf)
            h = 2166136261
            for b in buf:
                h = ((h ^ b)*16777619) & 0xffffffff
            assert format(h, "08x") == meta["fnv1a32"]
            # Every finite binary32 is exactly representable in binary64.
            ratios = [x.as_integer_ratio() for x in unpack(f"<{rows*d}f", buf)]
            den = max(q for p, q in ratios)
            flat = [p*(den//q) for p, q in ratios]
            fields[field] = ([flat[i:i+d] for i in range(0, len(flat), d)], den)
        K, T = fields["K"]
        V, _ = fields["V"]
        W = [max(col)-min(col) for col in zip(*V)]
        assert min(W) > 0
        yield K, T, V, W, RADII[r]
    assert pos == len(raw)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def diff(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def iround(a, b):
    return (2*a+b)//(2*b)


def norm_up(x):
    s = dot(x, x)
    return isqrt(s-1)+1 if s else 0


def unit(v, scale, den=1):
    """Nearest integer coordinates of (scale/den) v/||v||."""
    s = dot(v, v)*den**2
    assert s > 0
    return [(1 if x >= 0 else -1)*((isqrt(4*scale**2*x*x//s)+1)//2) for x in v]


def positive(A):
    """Strict leading principal minors by fraction-free elimination."""
    n = len(A)
    assert all(len(row) == n for row in A)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(i))
    den = lcm(*(x.denominator for row in A for x in row))
    Z = [[x.numerator*(den//x.denominator) for x in row] for row in A]
    prev = 1
    for k in range(n):
        pivot = Z[k][k]
        assert pivot > 0, ("nonpositive leading determinant", k)
        for i in range(k+1, n):
            for j in range(i, n):
                Z[i][j], rem = divmod(Z[i][j]*pivot-Z[k][i]*Z[k][j], prev)
                assert rem == 0
        prev = pivot


def pair_direction(K, i, j, path, mean):
    """Rebuild an integer proposal, then impose exact orthogonality."""
    D = diff(K[i], K[j])
    t = dot(D, D)
    assert t > 0

    def project(x):
        s = dot(x, D)
        return [t*a-s*b for a, b in zip(x, D)]

    def target(row):
        return project([a+b-2*c for a, b, c in zip(K[i], K[j], row)])

    w = target(mean)
    for index in path:
        assert 0 <= index < N and index not in (i, j)
        u = diff(target(K[index]), w)
        b = dot(u, u)
        assert b > 0
        a = min(b, max(0, -dot(w, u)))
        w = [x+iround(a*y, b) for x, y in zip(w, u)]
    return project(w)


def exposures(K, T, V, W, Q, pairs):
    d = len(W)
    assert len(pairs) == d and len({tuple(p[:2]) for p in pairs}) == d
    mean = [sum(col)//N for col in zip(*K)]
    rows, gaps = [], []
    for i, j, p, *path in pairs:
        assert 0 <= i < j < N and p >= 2 and len(path) <= 23
        v = pair_direction(K, i, j, path, mean)
        D = diff(K[i], K[j])
        L = norm_up(v)
        assert L > 0 and dot(D, v) == 0 and dot(v, v) <= L*L
        # With t=Q/p and q0=(Q-t)v/L, both rows beat all outsiders
        # by at least g throughout the ball of radius t about q0.
        g = min(Q*((p-1)*dot(v, z)-L*norm_up(z))//(T*p*L)
                for k in range(N) if k not in (i, j)
                for z in (diff(K[i], K[k]), diff(K[j], K[k])))
        assert g >= 0
        gaps.append(g)
        contrast = max(F(abs(x-y), w) for x, y, w in zip(V[i], V[j], W))
        assert contrast > 0
        a = (2*EPS+(N-2)*F(3, 8)**g)/contrast
        assert 0 < a < 1
        bound = 2*p*a/(Q*(1-a*a))
        rows.append([(M*x)//(T*bound) for x in D])
    # Twice the shift required in the paper. Each column here has d entries.
    cols = list(zip(*rows))
    shift = 2*d*(M+d)**2
    positive([[dot(x, y)-shift*(i == j) for j, y in enumerate(cols)]
              for i, x in enumerate(cols)])
    return [min(gaps), max(gaps)]


def inverse(G):
    """Return J, h with G J = h I."""
    n = len(G)
    A = [[F(x) for x in row]+[F(i == j) for j in range(n)] for i, row in enumerate(G)]
    for i in range(n):
        p = A[i][i]
        assert p > 0
        A[i] = [x/p for x in A[i]]
        for j in range(n):
            if i != j:
                A[j] = [x-A[j][i]*y for x, y in zip(A[j], A[i])]
    h = lcm(*(x.denominator for row in A for x in row[n:]))
    J = [[int(h*x) for x in row[n:]] for row in A]
    assert all(dot(x, y) == h*(i == j) for i, x in enumerate(G)
               for j, y in enumerate(zip(*J)))
    return J, h


def diameter(Z, G, T):
    # Z_i = B K_i in integer units. The projected Gram is Z G^-1 Z' / T^2.
    J, h = inverse(G)
    Y = [[dot(z, x) for x in J] for z in Z]
    diag = [dot(z, y) for z, y in zip(Z, Y)]
    size = 0
    for i, y in enumerate(Y):
        for j in range(i):
            dist = diag[i]+diag[j]-2*dot(y, Z[j])
            assert dist >= 0
            size = max(size, dist)
    # Round outwards in units of 10^-6.
    num, den = size*10**12, T*T*h
    assert num > 0
    cap = 1+isqrt((num-1)//den)
    assert num <= cap*cap*den
    return F(cap, 10**6)


def power_basis(K, T, V, W, k):
    """Propose k integer rows near leading right singular directions of Cov(V,K)."""
    d = len(W)
    C = [[iround((N*dot(x,y)-sum(x)*sum(y))*(1 << 48), w*T*N*N)
          for y in zip(*K)] for w, x in zip(W, zip(*V))]
    H = [[dot(x, y) for y in zip(*C)] for x in zip(*C)]
    scale = 1 << 42
    axes = [[int(i == j)*scale for i in range(d)] for j in range(k)]
    for _ in range(128):
        U = []
        for y in axes:
            x = [dot(y, h) for h in H]
            for u in U:
                a, b = dot(x, u), dot(u, u)
                x = [v-iround(a*w, b) for v, w in zip(x, u)]
            U.append(unit(x, scale))
        axes = U
    return axes


def mass(x):
    """Enclose exp(-x) by (1-x/m)^m and (1+x/m)^(-m), m=2^76."""
    m, scale = 1 << 76, 1 << 192
    assert 0 <= x <= 40
    low = ((1-x/m)*scale)//1
    high = ceil(scale/(1+x/m))
    for _ in range(76):
        low = low*low//scale
        high = -((-high*high)//scale)
    p = (low+high)*(1 << 72)//(2*scale)
    assert p > 0
    ratio = F(p, 1 << 72)
    assert (1-ETA)*ratio <= F(low, scale) <= F(high, scale) <= (1+ETA)*ratio
    return p


def upper(x, offset):
    # cosh(x) or sinh(x)/x. Every omitted term ratio is < 1/2.
    assert 0 <= x <= 3
    return (sum(x**(2*i)/factorial(2*i+offset) for i in range(17))
            + 2*x**34/factorial(34+offset))


def covariance(x, y, w):
    """Unscaled weighted covariance numerator for two integer columns."""
    return sum(w)*sum(a*b*c for a, b, c in zip(x, y, w, strict=True))-dot(x, w)*dot(y, w)



def sphere(K, T, V, W, Q, plan):
    d, k = len(W), plan["dimension"]
    R, tau = F(plan["radius_million"], 10**6), F(plan["tau_sixteenths"], 16)
    assert 0 < k <= d and 0 < R <= Q and tau > 0
    w, tol = [1]*N, EPS
    if "shift_row" in plan or "shift_random" in plan:
        if "shift_row" in plan:
            row = plan["shift_row"]
            assert 0 <= row < N
            c = unit([N*x-sum(y) for x, y in zip(K[row], zip(*K))], 4*65536, 5)
        else:
            c = plan["shift_random"]
        assert len(c) == d and dot(c, c) <= (65536*(Q-R))**2
        logits = [dot(x, c) for x in K]
        w = [mass(F(max(logits)-z, T*65536)) for z in logits]
        tol += ETA
    s = sum(w)
    tests = []
    if "tests" in plan:
        B = power_basis(K, T, V, W, k)
        for count, *ids in plan["tests"]:
            assert count > 0 and len(ids) in (1, 2)
            assert all(1 <= abs(i) <= d for i in ids)
            # Signed sum of normalized coordinates divided by the number of terms.
            h = lcm(*(W[abs(i)-1] for i in ids))
            terms = [(abs(i)-1, (1 if i > 0 else -1)*(h//W[abs(i)-1])) for i in ids]
            x = [sum(b*row[a] for a, b in terms) for row in V]
            tests.append((x, h*len(ids), count))
    else:
        cols = plan["columns"]
        assert len(cols) == k and all(0 <= j < d for j in cols)
        tests = [([row[j] for row in V], W[j], 1) for j in cols]
        B = []
        for x, _, _ in tests:
            v = [covariance(x, y, w) for y in zip(*K)]
            g = gcd(*v)
            assert g > 0
            B.append([a//g for a in v])

    # All tests now use the actual integer basis. No convergence or
    # orthogonality assumption on the proposed directions enters the checks.
    assert len(B) == k and all(len(row) == d for row in B) and tests
    G = [[dot(x, y) for y in B] for x in B]
    positive(G)
    Z = [[dot(x, b) for b in B] for x in K]
    D = diameter(Z, G, T)
    H = R*D
    U = upper(H, 1)
    A2 = (tol*(1+upper(H, 0))/(R*(1+U)))**2
    beta2 = ((U-1)/(U+1))**2
    Zcols = list(zip(*Z))
    sigma = [[F(covariance(x, y, w), (s*T)**2) for y in Zcols] for x in Zcols]
    C = [[F(covariance(x, y, w), s*s*h*T) for y in Zcols] for x, h, _ in tests]
    if "lambda_v_billion" in plan:
        # Grouped residual bound using a strict eigenvalue upper bound.
        L = F(plan["lambda_v_billion"], 10**9)
        assert L > 0 and all(m == 1 for _, _, m in tests)
        positive([[L*(i == j)-F(covariance(x, y, w), s*s*h*g)
                   for j, (y, g, _) in enumerate(tests)]
                  for i, (x, h, _) in enumerate(tests)])
        mode = "group"
    else:
        # Add the scalar tests with positive integer multiplicities.
        L = sum(m*F(covariance(x, x, w), (s*h)**2) for x, h, m in tests)
        mode = "weighted" if "tests" in plan else "shifted"
    mult = [m for x, h, m in tests]
    a, b = (1+tau)*sum(mult)*A2, (1+1/tau)*beta2*L
    positive([[sum(m*c[i]*c[j] for m, c in zip(mult, C))-a*G[i][j]-b*sigma[i][j]
               for j in range(k)] for i in range(k)])
    return mode, k


def only_integers(obj):
    if isinstance(obj, dict):
        return all(only_integers(v) for v in obj.values())
    if isinstance(obj, list):
        return all(only_integers(v) for v in obj)
    return type(obj) is int


def verify(path, ledger):
    assert len(ledger) == 18 and only_integers(ledger)
    report = []
    for r, (data, item) in enumerate(zip(records(path), ledger, strict=True)):
        assert item["record"] == r
        d = len(data[3])
        gaps = exposures(*data, item["pairs"])
        mode, k = sphere(*data, item["sphere"])
        assert k == DIMENSIONS[r]
        report.append([r, d, data[4], *gaps, mode, k])
    total = sum(len(item["pairs"]) for item in ledger)
    assert total == 672
    return {"pairs": total, "records": len(report),
            "columns": ["index", "pairs", "radius", "min_gap", "max_gap", "mode", "dimension"],
            "results": report}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python -I -B -S full_mask.py first.bin")
    plans = json.loads((HERE/"full-mask-witnesses.json").read_bytes())
    result = verify(Path(sys.argv[1]), plans)
    expected = json.loads((HERE/"full-mask-results.json").read_bytes())
    assert result == expected, "The recomputed report differs from the reference."
    print(json.dumps(result))
