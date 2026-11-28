#!/usr/bin/env python3
"""hx.py -- exact (zero-float) simplicial up-Laplacian core for the J-constancy campaign.

Pure standard library: Python ints and fractions.Fraction only; no floats anywhere.
Written from scratch for this run; imports nothing from c2ff205 / 8cb5bf3.

Conventions (campaign2/notes):
  * a j-face is a sorted tuple of j+1 vertices (a (j+1)-clique of G);
  * boundary of sigma deletes position i with sign (-1)^i, v_sigma = boundary(1_sigma);
  * L_j^up = sum_{sigma (j+1)-face} v_sigma v_sigma^T on C_j;
  * eps(w, g) = (-1)^{#{u in g : u < w}};  contraction h^w_g = eps(w, g) x_{g + w}  (w not in g).

Exact linear algebra:
  * PSD + nullity by fraction-free symmetric Bareiss elimination (positive pivots only);
  * kernels mod the Mersenne prime 2^61-1, rational reconstruction, then an EXACT integer
    re-verification of every returned kernel vector and of the kernel dimension
    (dimension is bracketed: verified independent vectors <= dim_Q <= dim_p).
"""
import itertools
from fractions import Fraction

P = (1 << 61) - 1


# ---------------------------------------------------------------- graphs

def g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    assert 0 < n < 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [0] * n
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            p += 1
    return n, adj


def to_g6(n, adj):
    bits = [1 if (adj[i] >> j) & 1 else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        out.append(chr(v + 63))
    return "".join(out)


def cliques(n, adj, r, within=None):
    """All r-cliques (sorted tuples) inside the vertex mask `within` (default: all)."""
    out = []
    full = ((1 << n) - 1) if within is None else within

    def rec(cur, cand):
        if len(cur) == r:
            out.append(tuple(cur))
            return
        while cand:
            v = (cand & -cand).bit_length() - 1
            cand &= cand - 1
            rec(cur + [v], cand & adj[v])

    rec([], full)
    return out


def common_nbhd(n, adj, verts):
    m = (1 << n) - 1
    for v in verts:
        m &= adj[v]
    return m


def mask_of(vs):
    m = 0
    for v in vs:
        m |= 1 << v
    return m


def verts_of(mask):
    out = []
    while mask:
        v = (mask & -mask).bit_length() - 1
        out.append(v)
        mask &= mask - 1
    return out


def co_components(n, adj, verts):
    """Connected components of the complement of G[verts] (list of sorted lists)."""
    rem = mask_of(verts)
    comps = []
    while rem:
        seed = (rem & -rem).bit_length() - 1
        comp = 1 << seed
        rem &= ~comp
        frontier = comp
        while frontier:
            v = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nb = rem & ~adj[v]
            rem &= ~nb
            comp |= nb
            frontier |= nb
        comps.append(verts_of(comp))
    return comps


# ---------------------------------------------------------------- chains

def bd(s):
    return [(s[:i] + s[i + 1:], -1 if i & 1 else 1) for i in range(len(s))]


def eps(w, g):
    return -1 if sum(1 for u in g if u < w) & 1 else 1


def up_lap(faces, cofaces):
    """Sparse integer L = sum_sigma v_sigma v_sigma^T, as list of dicts over face indices."""
    idx = {f: i for i, f in enumerate(faces)}
    L = [dict() for _ in faces]
    for s in cofaces:
        b = [(idx[f], sg) for f, sg in bd(s)]
        for i, si in b:
            Li = L[i]
            for j, sj in b:
                Li[j] = Li.get(j, 0) + si * sj
    return L


def coface_gram(faces, cofaces):
    """Sparse integer B^T B on the coface side (same nonzero spectrum as up_lap)."""
    inc = {}
    for ci, s in enumerate(cofaces):
        for f, sg in bd(s):
            inc.setdefault(f, []).append((ci, sg))
    M = [dict() for _ in cofaces]
    for lst in inc.values():
        for a, sa in lst:
            Ma = M[a]
            for b, sb in lst:
                Ma[b] = Ma.get(b, 0) + sa * sb
    return M


def blocks(M):
    d = len(M)
    parent = list(range(d))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i in range(d):
        for j, v in M[i].items():
            if v and j != i:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[ri] = rj
    g = {}
    for i in range(d):
        g.setdefault(find(i), []).append(i)
    return list(g.values())


def dense(M, idxs):
    pos = {v: k for k, v in enumerate(idxs)}
    A = [[0] * len(idxs) for _ in idxs]
    for a, i in enumerate(idxs):
        for j, v in M[i].items():
            b = pos.get(j)
            if b is not None:
                A[a][b] = v
    return A


def apply(M, vec):
    """M sparse (list of dicts), vec dict idx->number; returns dict."""
    out = {}
    for j, vj in vec.items():
        if vj:
            for i, mij in M[j].items():  # symmetric
                out[i] = out.get(i, 0) + mij * vj
    return {i: v for i, v in out.items() if v}


def quad(M, vec):
    Mv = apply(M, vec)
    return sum(vec.get(i, 0) * v for i, v in Mv.items())


def norm2(vec):
    return sum(v * v for v in vec.values())


def boundary_of_chain(chain):
    """chain: dict face(tuple)->value; returns dict facet->value of its boundary."""
    out = {}
    for f, v in chain.items():
        if v:
            for g, sg in bd(f):
                out[g] = out.get(g, 0) + sg * v
    return {g: v for g, v in out.items() if v}


def coboundary_sq(chain, cofaces_by_face):
    """||d^T chain||^2 = sum over cofaces sigma of (v_sigma . chain)^2."""
    seen = set()
    tot = 0
    for f in chain:
        for s in cofaces_by_face.get(f, ()):
            if s in seen:
                continue
            seen.add(s)
            c = sum(sg * chain.get(g, 0) for g, sg in bd(s))
            tot += c * c
    return tot


# ---------------------------------------------------------------- exact PSD (Bareiss)

def psd_null(A):
    """Symmetric integer matrix A. Returns (True, nullity) if A is PSD, else (False, None).
    Fraction-free symmetric elimination with strictly positive pivots; every division is
    asserted exact. For PSD A the rank equals the number of positive pivots."""
    A = [row[:] for row in A]
    act = list(range(len(A)))
    prev = 1
    while act:
        best = None
        for i in act:
            a = A[i][i]
            if a < 0:
                return False, None
            if a > 0 and (best is None or a > A[best][best]):
                best = i
        if best is None:
            ok = all(A[i][j] == 0 for i in act for j in act)
            return (True, len(act)) if ok else (False, None)
        p = best
        act.remove(p)
        piv = A[p][p]
        rp = A[p]
        for i in act:
            ri = A[i]
            aip = ri[p]
            for j in act:
                num = ri[j] * piv - aip * rp[j]
                q, r = divmod(num, prev)
                assert r == 0, "Bareiss divisibility"
                ri[j] = q
        prev = piv
    return True, 0


def lmax_le(Mblocks_dense, num, den=1):
    """lambda_max(M) <= num/den  (den > 0) for a block-diagonal integer M."""
    for B in Mblocks_dense:
        S = [[(num if i == j else 0) - den * B[i][j] for j in range(len(B))] for i in range(len(B))]
        ok, _ = psd_null(S)
        if not ok:
            return False
    return True


def lmax_info(Mblocks_dense, t):
    """For integer t: returns 'gt' (lambda_max > t), 'eq' (== t), 'lt' (< t)."""
    sing = False
    for B in Mblocks_dense:
        S = [[(t if i == j else 0) - B[i][j] for j in range(len(B))] for i in range(len(B))]
        ok, nul = psd_null(S)
        if not ok:
            return "gt"
        if nul:
            sing = True
    return "eq" if sing else "lt"


def gram_blocks_dense(faces, cofaces):
    """Dense blocks of the smaller Gram side; same lambda_max (and same multiplicity of any
    nonzero eigenvalue) as L^up(faces, cofaces)."""
    if not cofaces:
        return []
    M = coface_gram(faces, cofaces) if len(cofaces) <= len(faces) else up_lap(faces, cofaces)
    return [dense(M, b) for b in blocks(M)]


def gershgorin(Bs):
    return max((sum(abs(v) for v in row) for B in Bs for row in B), default=0)


def lmax_ceil(Bs):
    """Least integer t >= lambda_max (Bs nonempty, PSD Gram)."""
    if not Bs:
        return 0
    hi = max(1, gershgorin(Bs))
    assert lmax_le(Bs, hi)
    if lmax_le(Bs, 0):
        return 0
    lo = 0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if lmax_le(Bs, mid):
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------- exact kernels

def _ratrec(a, p=P):
    a %= p
    if a == 0:
        return Fraction(0)
    bound = 1 << 30
    r0, r1 = p, a
    s0, s1 = 0, 1
    while r1 >= bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
    if s1 == 0 or abs(s1) >= bound:
        raise ValueError("ratrec")
    return Fraction(r1, s1)


def _rref_kernel_modp(A, order):
    """Kernel basis mod P of dense A (list of lists ints) with columns processed in `order`.
    Returns list of dict col->residue (free column normalised to 1)."""
    rows = [[x % P for x in r] for r in A]
    pivots = []  # (row, col)
    r = 0
    nrows = len(rows)
    for c in order:
        pr = None
        for i in range(r, nrows):
            if rows[i][c]:
                pr = i
                break
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = pow(rows[r][c], P - 2, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        R = rows[r]
        for i in range(nrows):
            if i != r and rows[i][c]:
                f = rows[i][c]
                Ri = rows[i]
                rows[i] = [(Ri[j] - f * R[j]) % P for j in range(len(R))]
        pivots.append((r, c))
        r += 1
        if r == nrows:
            break
    pc = {c for _, c in pivots}
    free = [c for c in order if c not in pc]
    basis = []
    for fcol in free:
        v = {fcol: 1}
        for (ri, c) in pivots:
            val = (-rows[ri][fcol]) % P
            if val:
                v[c] = val
        basis.append(v)
    return basis


def kernel_exact(M, idxs, shift, order=None):
    """Exact kernel of (shift*I - M) restricted to the index set idxs (a union of blocks of M).
    Returns list of integer vectors (dict global idx -> int), each verified EXACTLY."""
    A = dense(M, idxs)
    d = len(idxs)
    A = [[(shift if i == j else 0) - A[i][j] for j in range(d)] for i in range(d)]
    if order is None:
        order = list(range(d))
    kb = _rref_kernel_modp(A, order)
    out = []
    for v in kb:
        fr = {c: _ratrec(x) for c, x in v.items()}
        den = 1
        for q in fr.values():
            den = den * q.denominator // _gcd(den, q.denominator)
        iv = {idxs[c]: int(q * den) for c, q in fr.items() if q}
        g = 0
        for x in iv.values():
            g = _gcd(g, abs(x))
        iv = {c: x // g for c, x in iv.items()}
        # exact verification (shift I - M) v == 0
        Mv = apply(M, iv)
        for c in set(Mv) | set(iv):
            assert shift * iv.get(c, 0) - Mv.get(c, 0) == 0, "kernel verification failed"
        out.append(iv)
    return out


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def eigenspace(M, m, order_seed=None):
    """Exact basis of ker(m I - M) for sparse integer symmetric M (all blocks).
    Vectors are integer dicts. order_seed: None = natural column order, else a random.Random
    used to permute columns (samples different elementary vectors)."""
    basis = []
    for b in blocks(M):
        order = list(range(len(b)))
        if order_seed is not None:
            order_seed.shuffle(order)
        basis.extend(kernel_exact(M, b, m, order))
    return basis


# ---------------------------------------------------------------- polynomials (exact)

def charpoly_int(A):
    """Characteristic polynomial det(tI - A) of an integer matrix, coefficients high->low,
    by Faddeev-LeVerrier in exact integers (each division asserted exact)."""
    n = len(A)
    coeffs = [1]
    Mk = [[0] * n for _ in range(n)]
    c = 1
    for k in range(1, n + 1):
        # Mk = A*M_{k-1} + c_{n-k+1} I
        if k == 1:
            Mk = [[(1 if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            AM = [[sum(A[i][l] * Mk[l][j] for l in range(n) if A[i][l]) for j in range(n)] for i in range(n)]
            Mk = [[AM[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
        tr = sum(sum(A[i][l] * Mk[l][i] for l in range(n) if A[i][l]) for i in range(n))
        q, r = divmod(-tr, k)
        assert r == 0
        c = q
        coeffs.append(c)
    return coeffs


def poly_trim(p):
    i = 0
    while i < len(p) - 1 and p[i] == 0:
        i += 1
    return p[i:]


def poly_divmod(a, b):
    a = [Fraction(x) for x in a]
    b = [Fraction(x) for x in b]
    if len(a) < len(b):
        return [Fraction(0)], a
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    r = a[:]
    for i in range(len(q)):
        coef = r[i] / b[0]
        q[i] = coef
        if coef:
            for j in range(len(b)):
                r[i + j] -= coef * b[j]
    rem = poly_trim(r[len(q):]) if len(r) > len(q) else [Fraction(0)]
    return q, rem


def poly_gcd(a, b):
    a, b = poly_trim([Fraction(x) for x in a]), poly_trim([Fraction(x) for x in b])
    while not (len(b) == 1 and b[0] == 0):
        _, r = poly_divmod(a, b)
        a, b = b, poly_trim(r)
    return [x / a[0] for x in a]


def poly_deriv(p):
    d = len(p) - 1
    return [p[i] * (d - i) for i in range(d)] or [0]


def poly_eval(p, x):
    v = Fraction(0)
    for c in p:
        v = v * x + c
    return v


def sqfree(p):
    g = poly_gcd(p, poly_deriv(p))
    q, r = poly_divmod(p, g)
    assert all(x == 0 for x in r)
    q = poly_trim(q)
    return [x / q[0] for x in q]


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_shift(p, s):
    """q(t) = p(t - s)."""
    out = [Fraction(0)]
    for c in p:
        out = poly_mul(out, [Fraction(1), Fraction(-s)])
        out[-1] += c
    return poly_trim(out)


def sturm_chain(p):
    ch = [p, poly_deriv(p)]
    while not (len(ch[-1]) == 1 and ch[-1][0] == 0):
        _, r = poly_divmod(ch[-2], ch[-1])
        r = poly_trim([-x for x in r])
        if len(r) == 1 and r[0] == 0:
            break
        ch.append(r)
    return ch


def sign_changes(ch, x):
    vals = [poly_eval(q, x) for q in ch]
    vals = [v for v in vals if v != 0]
    return sum(1 for a, b in zip(vals, vals[1:]) if (a > 0) != (b > 0))


def count_roots(ch, a, b):
    """Number of distinct real roots in (a, b] of the squarefree polynomial ch[0]."""
    return sign_changes(ch, a) - sign_changes(ch, b)


def root_bound(p):
    return 1 + max(abs(Fraction(c) / p[0]) for c in p[1:]) if len(p) > 1 else Fraction(1)


def isolate_largest(ch, B):
    """Interval (a, b] containing exactly the largest real root of ch[0] (assumed to exist)."""
    a, b = -B, B
    assert count_roots(ch, a, b) >= 1
    while count_roots(ch, a, b) > 1:
        mid = (a + b) / 2
        if count_roots(ch, mid, b) >= 1:
            a = mid
        else:
            b = mid
    return a, b


def compare_largest_roots(p, q):
    """Exact comparison of the largest real roots alpha of p and gamma of q (real-rooted
    integer polynomials). Returns 'gt', 'eq' or 'lt' for alpha ? gamma."""
    ps, qs = sqfree(p), sqfree(q)
    cp, cq = sturm_chain(ps), sturm_chain(qs)
    B = max(root_bound(ps), root_bound(qs)) + 1
    a1, b1 = isolate_largest(cp, B)
    a2, b2 = isolate_largest(cq, B)
    g = poly_gcd(ps, qs)
    cg = sturm_chain(g) if len(g) > 1 else None
    for _ in range(400):
        if b1 <= a2:
            return "lt"
        if b2 <= a1:
            return "gt"
        lo, hi = max(a1, a2), min(b1, b2)
        if cg is not None and count_roots(cg, lo, hi) >= 1:
            # (lo, hi] contains exactly one root of ps (alpha) and one of qs (gamma) and a
            # common root: hence alpha == gamma.
            if count_roots(cp, lo, hi) == 1 and count_roots(cq, lo, hi) == 1:
                return "eq"
        # refine both
        m1 = (a1 + b1) / 2
        if count_roots(cp, m1, b1) >= 1:
            a1 = m1
        else:
            b1 = m1
        m2 = (a2 + b2) / 2
        if count_roots(cq, m2, b2) >= 1:
            a2 = m2
        else:
            b2 = m2
    raise RuntimeError("comparison did not terminate")
