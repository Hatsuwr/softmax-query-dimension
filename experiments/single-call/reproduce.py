"""Rebuild the attention measurements from user-supplied model and text files.
The default output contains aggregate statistics only. Read README.md for sources.
"""

from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from math import ceil
import os, sys, math, hashlib, argparse, struct, json

for env in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "BLIS_NUM_THREADS",
):
    os.environ[env] = "1"
import regex
import numpy as np
from scipy.special import softmax
from scipy.linalg import solve_triangular

if not __debug__:
    raise RuntimeError("Enable assertions for this check")
N = 512
books = {
    11: "01b38ea4c710a84bc18d0bd41271a5a1a92b94e97b2812f4dece97d4a694725e",
    55: "969bffab7740d4d8a0bac332d78bd0152ad4a40a2efc52f06c74a9bb6120be75",
    1661: "922e2a12ccb43a4c9544c260b2166c6ad2097aeb5957faeee113f173bb857cd0",
    35: "2892e919000e17c83e1dac51b30f4675db50536b644d7579fe8a89bb399a9bdc",
    1342: "db9ada266958b1876bb95abedc2e9531813daafcb2ff9c6cf1218d1bfe856883",
    36: "8417469e3ab664749f7b36ebb85799075818207b0380b54c27d07d592a44117d",
}
MODELS = {
    "stories-8M": (
        "5ff16b03beb4466bde520469a815a2d439e16896655d1151c3b44686b387a42d",
        "f6ed3d307010c244c22aeffbde05f419cf277c23e64cf98b673cac5449cfeff5",
        "d40feb886ae2039dc1d2afffa63400acd0df65663c25eea2f6f554dce2d656aa",
    ),
    "stories-28M": (
        "a35a45b75a087a859ba85369a7721a229813810c6c8059641fe753e7b53aeed1",
        "f6ed3d307010c244c22aeffbde05f419cf277c23e64cf98b673cac5449cfeff5",
        "b51c7f5d312d62941d8f3f7ae0ccd3a5d62e97f9aa487188b8325670137691f8",
    ),
    "distilgpt2": (
        "4ec5947c1d59fee6212cdf3b0ec1a53eac02092554c5ff0a733488cbd2c64f3a",
        "8414cab924d8b9b33013f0d221c5862f365ee9be39c5c2bfae8a5a9e970478a6",
        "e1ff18884359fe8beb795a5f414feb85a6ce3d929ad019c0d958c039d2b94a1b",
    ),
}


def encoder(tok):
    vocab = tok["model"]["vocab"]
    rev = {n: k for k, n in vocab.items()}
    merges = {
        tuple(pair.split(" ")): ix for ix, pair in enumerate(tok["model"]["merges"])
    }
    keep = list(range(33, 127)) + list(range(161, 173)) + list(range(174, 256))
    trans = {b: chr(b) for b in keep}
    trans.update(
        {b: chr(256 + j) for j, b in enumerate(i for i in range(256) if i not in trans)}
    )
    pat = regex.compile(
        r"'s|'t|'re|'ve|'m|'ll|'d| ?\p{L}+| ?\p{N}+| ?[^\s\p{L}\p{N}]+|\s+(?!\S)|\s+"
    )
    tokens = {}

    def encode(txt):
        ids = []
        for word in pat.findall(txt):
            if word not in tokens:
                seq = [trans[c] for c in word.encode("utf8")]
                while len(seq) > 1:
                    pair = min(zip(seq, seq[1:]), key=lambda x: merges.get(x, 1e9))
                    if pair not in merges:
                        break
                    nxt = []
                    i = 0
                    while i < len(seq):
                        if i + 1 < len(seq) and (seq[i], seq[i + 1]) == pair:
                            nxt.append("".join(pair))
                            i += 2
                        else:
                            nxt.append(seq[i])
                            i += 1
                    seq = nxt
                tokens[word] = [vocab[z] for z in seq]
            ids.extend(tokens[word])
        assert "".join(rev[x] for x in ids) == "".join(
            trans[c] for c in txt.encode("utf8")
        )
        return ids

    return encode


def contexts(model, quarter):
    for book, digest in books.items():
        buf = (base / "public-texts" / f"pg{book}.txt").read_bytes()
        assert hashlib.sha256(buf).hexdigest() == digest
        body = buf.decode("utf-8-sig").replace("\r\n", "\n")
        ids = model.encode(body[body.index("\n", body.index("*** START OF")) + 1 :])
        start = quarter * len(ids) // 4
        assert 2 * len(ids) // 3 + 2049 <= 3 * len(ids) // 4
        assert start + 1025 <= len(ids)
        assert (
            len(ids) // 4 + 1025 <= len(ids) // 3
            and len(ids) // 3 + 2049 <= len(ids) // 2
        )
        assert len(ids) // 2 + 1025 <= len(ids) * 2 // 3
        yield book, start, np.array(ids[start : start + 1025], dtype=np.int64)


class Net:
    def __init__(self, name):
        self.name = name
        model = base / name
        for file, sha in zip(
            ("config.json", "tokenizer.json", "model.safetensors"), MODELS[name]
        ):
            with (model / file).open("rb") as src:
                assert hashlib.file_digest(src, "sha256").hexdigest() == sha
        self.encode = encoder(json.loads((model / "tokenizer.json").read_bytes()))
        cfg = json.loads((model / "config.json").read_bytes())
        assert (
            cfg["activation_function"] == "gelu_new"
            and cfg["layer_norm_epsilon"] == 1e-5
        )
        self.gpt = name == "distilgpt2"
        if self.gpt:
            self.d = cfg["n_embd"] // cfg["n_head"]
            self.h = cfg["n_head"]
            self.layers = cfg["n_layer"]
            assert cfg.get("scale_attn_weights", True) and not cfg.get(
                "scale_attn_by_inverse_layer_idx", False
            )
        else:
            self.d = cfg["hidden_size"] // cfg["num_heads"]
            self.h = cfg["num_heads"]
            self.layers = cfg["num_layers"]
            assert (
                cfg["attention_layers"] == ["global", "local"] * 4
                and cfg["window_size"] == 256
            )
        self.width = self.d * self.h
        self.file = model / "model.safetensors"
        with self.file.open("rb") as f:
            end = int.from_bytes(f.read(8), "little")
            self.idx = json.loads(f.read(end))
            self.offset = end + 8
        self.wte = self.get("wte.weight")
        assert self.wte.shape == (50257, self.width)

    def get(self, key):
        w = self.idx["transformer." + key]
        a, b = w["data_offsets"]
        dtype = {"BOOL": "?", "F32": "<f4"}[w["dtype"]]
        assert b - a == math.prod(w["shape"]) * np.dtype(dtype).itemsize
        return np.memmap(
            self.file,
            mode="r",
            dtype=dtype,
            shape=tuple(w["shape"]),
            offset=self.offset + a,
        )

    def norm(self, x, name):
        u = x - x.mean(1, keepdims=True)
        return u / np.sqrt((u * u).mean(1, keepdims=True) + 1e-5) * self.get(
            name + ".weight"
        ) + self.get(name + ".bias")

    def dense(self, x, name):
        w = self.get(name + ".weight")
        return x @ (w if self.gpt else w.T) + self.get(name + ".bias")

    def exact(self, q, k, v, att, local):
        n = q.shape[1]
        z = np.empty_like(q)
        mask = self.get(att + ".bias")[0, 0, :n, :n].astype(bool)
        rows = np.arange(n)
        assert np.array_equal(
            mask,
            (rows[None, :] <= rows[:, None])
            & (rows[None, :] > rows[:, None] - (256 if local else n)),
        )
        for i in range(0, n, 128):
            j = min(i + 128, n)
            a = max(0, i - 255) if local else 0
            l = q[:, i:j] @ k[:, a:j].transpose(0, 2, 1)
            l[:, ~mask[i:j, a:j]] = -np.inf
            z[:, i:j] = softmax(l, axis=2) @ v[:, a:j]
        for h, pos in [(0, n - 1), (self.h - 1, n // 2)]:
            a = max(0, pos - 255) if local else 0
            dots = np.einsum("ij,j->i", k[h, a : pos + 1], q[h, pos])
            w = np.exp(dots - dots.max())
            y = ((w / w.sum())[:, None] * v[h, a : pos + 1]).sum(0)
            np.testing.assert_allclose(z[h, pos], y, atol=1e-8, rtol=1e-9)
        return z

    def forward(self, ids, hook=None):
        n = len(ids)
        x = self.wte[ids].astype(float) + self.get("wpe.weight")[:n]
        for i in range(self.layers):
            name = f"h.{i}."
            a = name + "attn" + ("" if self.gpt else ".attention")
            h = self.norm(x, name + "ln_1")
            if self.gpt:
                q, k, v = np.split(self.dense(h, a + ".c_attn"), 3, axis=1)
                q = q / self.d**0.25
                k = k / self.d**0.25
            else:
                q, k, v = (h @ self.get(a + "." + t + "_proj.weight").T for t in "qkv")
            q, k, v = (
                x0.reshape(n, self.h, self.d).transpose(1, 0, 2) for x0 in (q, k, v)
            )
            local = not self.gpt and i % 2 == 1
            z = self.exact(q, k, v, a, local)
            if hook is not None and not local:
                for j in range(self.h):
                    hook(i, j, q[j], k[j], v[j], z[j])
            x = x + self.dense(
                z.transpose(1, 0, 2).reshape(n, -1),
                a + (".c_proj" if self.gpt else ".out_proj"),
            )
            f = self.dense(self.norm(x, name + "ln_2"), name + "mlp.c_fc")
            x = x + self.dense(
                0.5 * f * (1 + np.tanh(np.sqrt(2 / np.pi) * (f + 0.044715 * f**3))),
                name + "mlp.c_proj",
            )
        return self.norm(x, "ln_f")


QUERY_POS = (512, 585, 658, 731, 804, 877, 950, 1023)

MAGIC = b"NSP09F1\x00"
S = 1 << 149
UNIT = 1 << 16


def need(ok):
    if not ok:
        raise ValueError("fixture contract failed")


def ceil_sqrt(n):
    need(n >= 0)
    r = math.isqrt(n)
    return r + (r * r != n)


def ints_f32(x):
    a = np.asarray(x)
    need(a.dtype.kind == "f" and a.dtype.itemsize == 4 and np.isfinite(a).all())
    bits = np.ascontiguousarray(a, dtype="<f4").view("<u4").reshape(-1)
    out = []
    for v in bits:
        b = int(v)
        e, f = (b >> 23) & 255, b & 0x7FFFFF
        need(e != 255)
        z = f if e == 0 else (f + (1 << 23)) << (e - 1)
        out.append(-z if b >> 31 else z)
    return out


def scale_upper(d, gpt):
    # Dyadic upper bound on d^(-1/4) (GPT splits 1/sqrt(d) across q,k).
    if not gpt:
        return 1, 1
    den = 1 << 24
    lo, hi = 0, den
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if d * mid**4 >= den**4:
            hi = mid
        else:
            lo = mid
    return hi, den


def ideal_bounds(net, layer, head):
    # Only derived upward-rounded bounds leave this function, never weights.
    m, d = net.width, net.d
    a = f"h.{layer}.attn" + ("" if net.gpt else ".attention")
    ln = f"h.{layer}.ln_1"
    u = slice(head * d, (head + 1) * d)
    if net.gpt:
        w = net.get(a + ".c_attn.weight")
        bias = net.get(a + ".c_attn.bias")
        need(w.shape == (m, 3 * m) and bias.shape == (3 * m,))
        w = w[:, u].T
        bias = bias[u]
    else:
        w = net.get(a + ".q_proj.weight")
        need(w.shape == (m, m))
        w = w[u, :]
        bias = np.zeros(d, dtype="<f4")
    gamma = ints_f32(net.get(ln + ".weight"))
    beta = ints_f32(net.get(ln + ".bias"))
    bi = ints_f32(bias)
    wi = ints_f32(w)
    need(len(gamma) == len(beta) == m and len(bi) == d and len(wi) == d * m)
    # A = W diag(gamma) P, P=I-11^T/m. U integer scale S^2.
    rows, sums, c = [], [], []
    for i in range(d):
        row = wi[i * m : (i + 1) * m]
        t = [x * y for x, y in zip(row, gamma)]
        rows.append(t)
        sums.append(sum(t))
        c.append(sum(x * y for x, y in zip(row, beta)) + bi[i] * S)
    diag_sum = sum(m * sum(x * x for x in t) - z * z for t, z in zip(rows, sums))
    # Exact G=m*A*A^T in units S^-4; Gershgorin is a fallback.
    gram = [[0] * d for _ in range(d)]
    row_abs = [0] * d
    for i in range(d):
        for j in range(i, d):
            v = m * sum(x * y for x, y in zip(rows[i], rows[j])) - sums[i] * sums[j]
            gram[i][j] = gram[j][i] = v
            row_abs[i] += abs(v)
            if i != j:
                row_abs[j] += abs(v)
    g_bound = max(row_abs)
    op_bound = g_bound
    op_method = "gram_row_fallback"
    # Float64 eigen/Cholesky is only a proposal. Exact residual proves upper bound
    # on the exact G regardless of proposal quality. All values stay local.
    try:
        # Normalize using an even power of two, so proposal cannot overflow.
        # Exact Gram entries and residual are always in the original integer units.
        k = max(0, max(abs(x).bit_length() for row in gram for x in row))
        k += k % 2
        normal = 1 << k
        root_normal = 1 << (k // 2)
        gf = np.array([[x / normal for x in row] for row in gram], dtype=np.float64)

        def scaled_int(x, denom, upward=False):
            num, div = float(x).as_integer_ratio()
            num *= denom
            if upward:
                return -((-num) // div)
            # Nearest integer; ties to even. Any proposed integer L is safe.
            base, rem = divmod(num, div)
            return base + int(2 * rem > div or (2 * rem == div and base % 2 == 1))

        if g_bound > 0 and np.isfinite(gf).all():
            est = float(np.linalg.eigvalsh(gf)[-1])
            if math.isfinite(est):
                for mult in (1, 10, 100):
                    mu = max(0.0, est) + mult * max(1e-12, abs(est) * 1e-6)
                    try:
                        lf = np.linalg.cholesky(mu * np.eye(d) - gf)
                        if not np.isfinite(lf).all():
                            continue
                        mu_num = scaled_int(mu, normal, True)
                        lq = [[scaled_int(x, root_normal) for x in row] for row in lf]
                        # E = mu_num I - G_num - L_num L_num^T exactly.
                        err_rows = [0] * d
                        for i in range(d):
                            for j in range(i, d):
                                dot = sum(x * y for x, y in zip(lq[i], lq[j]))
                                e = (mu_num if i == j else 0) - gram[i][j] - dot
                                err_rows[i] += abs(e)
                                if i != j:
                                    err_rows[j] += abs(e)
                        cert = mu_num + max(err_rows)
                        need(cert >= 0)
                        if cert < op_bound:
                            op_bound, op_method = cert, "exact_dyadic_cholesky_residual"
                        break
                    except (np.linalg.LinAlgError, OverflowError, ValueError):
                        continue
    except (np.linalg.LinAlgError, OverflowError, ValueError):
        pass
    c2 = sum(x * x for x in c)
    ns, ds = scale_upper(d, net.gpt)
    den = S * S * ds

    def ceil_scaled(x):
        return (x * ns * UNIT + den - 1) // den

    def up(z):
        return ceil_scaled(ceil_sqrt(z) + ceil_sqrt(c2))

    f, g, o = up(diag_sum), up(g_bound), up(op_bound)
    cb = ceil_scaled(ceil_sqrt(c2))
    need(all(0 <= x < (1 << 53) for x in (f, g, o, cb)))
    return {
        "ideal_frob_up16": f,
        "ideal_gram_row_up16": g,
        "ideal_op_tri_up16": o,
        "ideal_norm_c_up16": cb,
        "ideal_min_up16": min(f, g, o),
        "op_bound_method": op_method,
    }


def selected_pairs(net):
    layers = [i for i in range(net.layers) if net.gpt or i % 2 == 0]
    need(len(layers) >= 3 and net.h >= 3)
    return (
        (layers[0], 0),
        (layers[len(layers) // 2], net.h // 2),
        (layers[-1], net.h - 1),
    )


def cast(x):
    a = np.asarray(x)
    need(a.dtype.kind == "f" and np.isfinite(a).all())
    with np.errstate(over="raise", invalid="raise"):
        y = np.ascontiguousarray(a, dtype="<f4")
    need(np.isfinite(y).all())
    return y


ranks = (16, 32, 64, 128, 256)


def raw(k, v):
    return (k.copy(), v.copy())


def size(s):
    # Include type/count metadata. The two integers have fixed width.
    return sum(v.size for v in s) + 2


def freeze(q, k, v):
    n, d = k.shape
    assert n == N and d == v.shape[1]
    c = k.mean(0)
    u = q.mean(0)
    x = k - c
    y = q - u
    R = np.max(np.linalg.norm(x, axis=1))
    Q = np.max(np.linalg.norm(y, axis=1))
    logw = x @ u
    # All safety screens keep this block exactly.
    if R * Q > 12:
        return raw(k, v), "above12", 0
    if R * Q < 1e-9 or max(abs(logw)) > 14:
        return raw(k, v), "other_screen", 0
    t = np.sqrt(R / Q)
    x = x / t
    w = np.exp(logw)
    lo = v.min(0)
    span = v.max(0) - lo
    vhat = (v - lo) / np.where(span > 0, span, 1.0)
    # All columns in W are nonnegative. The first is the denominator.
    W = w[:, None] * np.column_stack((np.ones(n), vhat, 1 - vhat))
    diag = np.exp((x * x).sum(1))
    F = np.empty((n, max(ranks)))
    S = np.empty((max(ranks), W.shape[1]))
    piv = []
    K = np.exp(x @ x.T)
    moments = (W * (K @ W)).sum(0)
    for j in range(max(ranks)):
        i = int(np.argmax(w * w * diag))
        if diag[i] < 1e-12:
            return raw(k, v), "tiny", j
        a = K[:, i]
        f = (a - F[:, :j] @ F[i, :j]) / math.sqrt(diag[i])
        F[:, j] = f
        S[j] = f @ W
        diag -= f * f
        piv.append(i)
        diag[piv] = 0.0
        if diag.min() < -1e-6:
            return raw(k, v), "roundoff", j + 1
        diag = np.maximum(diag, 0.0)
        m = j + 1
        if m not in ranks:
            continue
        rem = moments - (S[:m] ** 2).sum(0)
        # Guard cancellation heuristically. No claim of rigorous machine bounds.
        if any(rem < -1e-8 * moments):
            return raw(k, v), "roundoff", m
        bound = np.sqrt(np.maximum(0.0, rem) + 1e-11 * moments)
        radius = bound.max() / n
        if radius * math.exp(0.5 * R * Q) > 0.04:
            continue
        # Fit in raw value coordinates. Only the pivot expansion will persist.
        T = np.column_stack((S[:m, 0], S[:m, 1 : 1 + d] * span + S[:m, 0:1] * lo))
        H = F[piv, :m]
        coef = solve_triangular(H, T, lower=True, trans="T", check_finite=False)
        summary = (x[piv].copy(), coef.copy(), c, u, np.array([t, radius]))
        if size(summary) + 2 * d >= 2 * d * n:
            return raw(k, v), "larger", m
        return summary, "frozen", m
    return raw(k, v), "cap", m


def ints(A, den=None):
    v = [float(x).as_integer_ratio() for x in A.flat]
    T = max(d for n, d in v) if den is None else den
    assert all(T % d == 0 for n, d in v)
    return np.array([n * (T // d) for n, d in v], dtype=object).reshape(A.shape), T


def maxerr(A, B):
    n = len(A)
    X, T = ints(np.vstack((A, B)))
    return F(max(((X[:n] - X[n:]) ** 2).sum(axis=1)), T * T)


def verr(A, B):
    n = len(A)
    X, T = ints(np.vstack((A, B)))
    delta = np.max(abs(X[:n] - X[n:]), axis=0)
    width = np.ptp(X[:n], axis=0)
    assert all(w or a == 0 for w, a in zip(width, delta))
    return max(F(a, w) if w else F(0) for w, a in zip(width, delta))


def enc(A, bits, odd=False, side=False):
    d = A.shape[1]
    B = [bits] * d if isinstance(bits, int) else list(bits)
    assert len(B) == d and 1 <= min(B) <= max(B) <= 24
    den = np.array([(1 << b) - 1 - int(odd) for b in B], dtype="float64")
    lo, hi = A.min(0), A.max(0)
    widths = hi - lo
    y = (A - lo) * den / np.where(widths == 0, 1, widths)
    c = (np.floor(y) + (y - np.floor(y) >= 0.5)).astype("int32")
    assert np.all((c >= 0) & (c <= den))
    stream = bytearray()
    if side:
        diff = len(set(B)) > 1
        stream.extend((int(diff), min(B), 1, 0))
        if diff:
            assert max(B) - min(B) < 16 and d % 2 == 0
            stream.extend(
                (a - min(B)) + 16 * (b - min(B)) for a, b in zip(B[::2], B[1::2])
            )
    stream += np.array([lo, hi], dtype="<f4").T.tobytes()
    stack = 0
    have = 0
    for row in c:
        for x, w in zip(row, B):
            stack |= int(x) << have
            have += w
            while have >= 8:
                stream.append(stack & 255)
                stack >>= 8
                have -= 8
    if have:
        stream.append(stack)
    return stream, (lo + widths * c / den).astype("float32").astype("float64")


def decode(b, n, d, layout, odd=False):
    # Byte reader for compact packets.
    out = np.empty((n, d))
    w = layout
    X = np.frombuffer(b[: 8 * d], dtype="<f4").astype("float64")
    lo, hi = X[::2], X[1::2]
    bits = memoryview(b)[8 * d :]
    m = (1 << w) - 1 - int(odd)
    assert len(bits) == (w * n * d + 7) // 8
    for j in range(n * d):
        k, t = divmod(j * w, 8)
        code = (int.from_bytes(bits[k : k + 4], "little") >> t) & ((1 << w) - 1)
        assert code <= m
        out.flat[j] = lo[j % d] + (hi[j % d] - lo[j % d]) * code / m
    return out.astype("float32").astype("float64")


def panel(arrays, qlim, total):
    K, V, Y = (a.astype("float64") for a in arrays)
    n, d = K.shape
    yy, u = ints(Y)
    admit = np.asarray((yy**2).sum(axis=1) <= qlim**2 * u * u, dtype=bool)
    total["records"] += 1
    total["queries"] += len(Y)
    total["admitted"] += int(admit.sum())

    def serve(keys, values, queries):
        logits = queries @ keys.T
        w = np.exp(logits - logits.max(axis=1, keepdims=True))
        return (w @ values) / w.sum(axis=1, keepdims=True)

    reference = serve(K, V, Y)
    width = np.ptp(V, axis=0)
    for label, depth in [("exact", 8), ("mixed", 9)]:
        val, v = enc(V, depth)
        assert np.array_equal(v, decode(val, n, d, depth))
        valid = verr(V, v) <= (F(99, 50000) if depth == 8 else F(1, 1000))
        mask = np.ones(len(Y), dtype=bool) if depth == 8 else admit
        if depth == 8:
            k = K
            key = arrays[0].tobytes()
            b = 32
        else:
            for b in range(8, 25):
                key, k = enc(K, b)
                if maxerr(K, k) * qlim**2 <= F(98, 50000) ** 2:
                    break
            else:
                valid = False
            assert np.array_equal(k, decode(key, n, d, b))
        if not valid:
            total[label + "_fallback"] += 1
            total[label + "_bytes"] += 12 + 8 * n * d
            continue
        pkt = (
            struct.pack("<BBHHfBB", 169, 2 if depth == 8 else 0, n, d, qlim, b, depth)
            + key
            + val
        )
        assert len(pkt) == 12 + len(key) + len(val)
        if depth == 9:
            total["key_bits_" + str(b)] += 1
        total[label + "_bytes"] += len(pkt)
        if mask.any():
            out = serve(k, v, Y[mask])
            error = abs(out - reference[mask])
            assert np.all(v[:, width == 0] == V[:, width == 0])
            e = float(np.max(error / np.where(width > 0, width, 1)))
            total[label + "_max_observed"] = max(e, total[label + "_max_observed"])
            total[label + "_passed"] += int(
                np.count_nonzero(
                    np.all(error <= 0.002 * np.where(width > 0, width, 1), axis=1)
                )
            )
    return total


def suffix_norm_up(q):
    # Exact dyadic ceiling of the maximum norm of all 512 cast suffix queries.
    d = q.shape[1]
    v = ints_f32(q)
    sq = max(sum(t * t for t in v[i : i + d]) for i in range(0, len(v), d))
    return (ceil_sqrt(sq) * UNIT + S - 1) // S


def fnv(data):
    h = 2166136261
    for b in data:
        h = ((h ^ b) * 16777619) & 0xFFFFFFFF
    return f"{h:08x}"


def evaluate(quarters, export=None):
    counts = {i: Counter() for i in quarters}
    screens = {i: Counter() for i in quarters}
    digest = {i: hashlib.sha256() for i in quarters}
    ceilings = []
    payload = []
    records = []
    length = 0
    for name in MODELS:
        net = Net(name)
        pairs = selected_pairs(net)
        bounds = {p: ideal_bounds(net, *p) for p in pairs}
        limits = {p: ceil(F(b["ideal_min_up16"], UNIT)) for p, b in bounds.items()}
        ceilings.extend(limits[p] for p in pairs)
        for quarter in quarters:
            stats = counts[quarter]
            screen = screens[quarter]
            for ordinal, (book, start, ids) in enumerate(contexts(net, quarter)):
                aim = pairs[ordinal % 3]
                selected = []
                suffix = []

                def hook(i, j, q, k, v, z):
                    if quarter in (2, 3):
                        state, reason, attempt = freeze(q[:N], k[:N], v[:N])
                        screen[reason] += 1
                    if quarter in (1, 3) and (i, j) == aim:
                        if export and quarter == 1:
                            suffix.append(suffix_norm_up(cast(q[512:1024])))
                        selected.append(
                            (cast(k[:176]), cast(v[:176]), cast(q[list(QUERY_POS)]))
                        )

                net.forward(ids[:1024], hook=hook)
                if quarter == 2:
                    continue
                assert len(selected) == 1
                arr = selected[0]
                panel(arr, limits[aim], stats)
                for a in arr:
                    digest[quarter].update(a.tobytes())
                if export is not None and quarter == 1:
                    rec = dict(
                        model=name,
                        book_ordinal=ordinal,
                        layer=aim[0],
                        head=aim[1],
                        d=net.d,
                        rows=176,
                        m=net.width,
                        h=net.h,
                        query_positions=list(QUERY_POS),
                        suffix_cast_max_norm_up16=suffix[0],
                        arrays={},
                        **bounds[aim],
                    )
                    for tag, a in zip("KVQ", arr):
                        raw = a.tobytes()
                        rec["arrays"][tag] = dict(
                            offset=length,
                            bytes=len(raw),
                            shape=a.shape,
                            fnv1a32=fnv(raw),
                        )
                        payload.append(raw)
                        length += len(raw)
                    records.append(rec)
            print(name, quarter, "done", file=sys.stderr, flush=True)
    result = {"ceilings_first_middle_last": ceilings}
    for quarter in quarters:
        now = {}
        if quarter != 2:
            now["storage"] = dict(counts[quarter])
            now["payload_sha256"] = digest[quarter].hexdigest()
            assert counts[quarter]["records"] == 18
        if quarter != 1:
            now["gram"] = dict(screens[quarter])
            assert sum(screens[quarter].values()) == 1200
        result[str(quarter) + "/4"] = now
    if export:
        assert 1 in quarters and len(records) == 18
        payload = b"".join(payload)
        n, OUT, HEADER_RESERVE, CAP = 176, export, 16 << 10, 1 << 20
        meta = {
            "version": 1,
            "dtype": "<f4",
            "order": "C",
            "scope": "restricted complete prefill block only",
            "window": 1024,
            "prefill": 512,
            "suffix": 512,
            "block_start": 0,
            "block_rows": n,
            "query_positions": list(QUERY_POS),
            "bound_unit": UNIT,
            "head_rule": "first, middle, last global layer; head 0,h//2,h-1; ordinal%3",
            "bound_scope": "ideal exact LayerNorm affine projection; c norm includes score scale; suffix max is descriptive cast F32 only",
            "score_scaling": "already embedded in loader q,k; no extra scaling",
            "payload_bytes": len(payload),
            "payload_sha256": hashlib.sha256(payload).hexdigest(),
            "records": records,
        }
        header = json.dumps(
            meta, sort_keys=True, separators=(",", ":"), ensure_ascii=True
        ).encode("ascii")
        blob = MAGIC + struct.pack("<I", len(header)) + header + bytes(payload)
        need(len(header) + 12 <= HEADER_RESERVE and len(blob) <= CAP)
        with open(OUT, "xb") as f:
            need(f.write(blob) == len(blob))

    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", type=Path, help="Input directory, see the manifest.")
    p.add_argument(
        "--quarter",
        type=int,
        choices=[1, 2, 3],
        action="append",
        help="Run one or more quarters only.",
    )
    p.add_argument(
        "--local-cache",
        type=Path,
        help="Optional first-window binary reconstruction for local checks. Never included with the results.",
    )
    p.add_argument("--report", type=Path, help="Create this new aggregate JSON file.")
    args = p.parse_args()
    base = args.inputs
    quarters = list(dict.fromkeys(args.quarter or (1, 2, 3)))
    assert not args.local_cache or 1 in quarters
    stats = evaluate(quarters, args.local_cache)
    text = json.dumps(stats, indent=2, sort_keys=True, allow_nan=False)
    print(text)
    if args.report:
        with args.report.open("x", encoding="utf8", newline="\n") as f:
            f.write(text + "\n")
