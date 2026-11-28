#!/usr/bin/env python3
"""Independent checker for the all-dimensional Hodge equality theorem.

Written from scratch for this audit. Pure Python stdlib, exact arithmetic only:
Python ints, fractions.Fraction, fraction-free (Bareiss) elimination.
No float, no numpy/scipy, no eigensolver, no import of hx.py/chain_check/routes.

What is certified (all over Z/Q, coordinate by coordinate):
  * lambda_k = lambda_{k-1} = m via (mI-L) PSD (Bareiss) + singular,
  * witnesses x: boundary(x)=0 and L_k x = m x,
  * U-restriction y = x|{z in U(tau)}: boundary(y)=0 and L_k y = m y,
    checked separately on faces inside and outside the restriction set,
  * No-near-miss, U-constancy / J-constancy for elementary (RREF) witnesses,
  * support form |U(tau)|=m and c(complement G[U(tau)]) >= k+2 for EVERY
    tested witness (elementary + adversarial rational combinations),
  * negative control: restriction to faces inside N[z] usually fails.

Usage:
  python3 independent_audit.py --mode special   --eqdir DIR --out OUT.json
  python3 independent_audit.py --mode k1        --eqdir DIR --out OUT.json
  python3 independent_audit.py --mode k3n8      --eqdir DIR --out OUT.json [--limit N]
  python3 independent_audit.py --mode k4        --eqdir DIR --out OUT.json [--limit N]
  python3 independent_audit.py --mode p1        --out OUT.json
  python3 independent_audit.py --mode planted   --out OUT.json
  python3 independent_audit.py --mode census-k1-small --out OUT.json
DIR holds the eq_*.jsonl lists of 8a5e601 (used only as (g6,m) inputs;
every entry is re-certified here from scratch).
"""
import argparse
import itertools
import json
import os
import random
import sys
from fractions import Fraction


# ---------------- graph6 (independent decoder) ----------------

def decode_g6(code):
    code = code.strip()
    n = ord(code[0]) - 63
    assert 0 < n < 63, "g6 n range"
    vals = [ord(ch) - 63 for ch in code[1:]]
    bits = []
    for v in vals:
        for shift in (5, 4, 3, 2, 1, 0):
            bits.append((v >> shift) & 1)
    nbr = [set() for _ in range(n)]
    pos = 0
    for hi in range(1, n):
        for lo in range(hi):
            if bits[pos]:
                nbr[lo].add(hi)
                nbr[hi].add(lo)
            pos += 1
    return n, nbr


def encode_g6(n, nbr):
    bits = []
    for hi in range(1, n):
        for lo in range(hi):
            bits.append(1 if hi in nbr[lo] else 0)
    while len(bits) % 6:
        bits.append(0)
    chars = [chr(n + 63)]
    for i in range(0, len(bits), 6):
        v = 0
        for b in bits[i:i + 6]:
            v = (v << 1) | b
        chars.append(chr(v + 63))
    return "".join(chars)


# ---------------- cliques / boundaries / Laplacians ----------------

def all_cliques(n, nbr, size, allowed=None):
    """All `size`-subsets (sorted tuples) that are cliques. Brute force."""
    verts = list(range(n)) if allowed is None else sorted(allowed)
    out = []
    for combo in itertools.combinations(verts, size):
        ok = True
        for a, b in itertools.combinations(combo, 2):
            if b not in nbr[a]:
                ok = False
                break
        if ok:
            out.append(combo)
    return out


def facets(face):
    """[(facet, sign)] with sign (-1)^i for deleting position i."""
    return [(face[:i] + face[i + 1:], 1 if i % 2 == 0 else -1)
            for i in range(len(face))]


def boundary_matrix(top_faces, bot_faces):
    """Dense int matrix D (rows=bot, cols=top): D * e_sigma = v_sigma."""
    row_of = {f: i for i, f in enumerate(bot_faces)}
    D = [[0] * len(top_faces) for _ in range(len(bot_faces))]
    for c, sig in enumerate(top_faces):
        for fac, sgn in facets(sig):
            r = row_of.get(fac)
            assert r is not None, "facet missing (not downward closed?)"
            D[r][c] = sgn
    return D


def gram_up(D):
    """L = D * D^T (ints). D is (nb x nt)."""
    nb = len(D)
    nt = len(D[0]) if nb else 0
    L = [[0] * nb for _ in range(nb)]
    for c in range(nt):
        col = [(r, D[r][c]) for r in range(nb) if D[r][c]]
        for r1, v1 in col:
            row = L[r1]
            for r2, v2 in col:
                row[r2] += v1 * v2
    return L


def mat_vec(M, vec):
    return [sum(M[i][j] * vec[j] for j in range(len(vec)) if vec[j])
            for i in range(len(M))]


def boundary_vec(D, vec_top):
    """D (bot x top) times chain on top faces -> chain on bot faces."""
    return mat_vec(D, vec_top)


# ---------------- exact PSD by Bareiss (independent) ----------------

def bareiss_psd_nullity(A):
    """Symmetric int matrix A -> (is_psd, nullity or None).

    Fraction-free symmetric elimination. At each step pick the remaining
    index with smallest positive diagonal as pivot (keeps entries small).
    Update: B[i][j] = (B[i][j]*piv - B[i][p]*B[p][j]) // prev  (exact).
    """
    n = len(A)
    if n == 0:
        return True, 0
    B = [row[:] for row in A]
    alive = list(range(n))
    prev = 1
    while alive:
        pivot = None
        for i in alive:
            d = B[i][i]
            if d < 0:
                return False, None
            if d > 0 and (pivot is None or d < B[pivot][pivot]):
                pivot = i
        if pivot is None:
            for i in alive:
                for j in alive:
                    if B[i][j] != 0:
                        return False, None
            return True, len(alive)
        p = pivot
        alive.remove(p)
        piv = B[p][p]
        rowp = B[p]
        for i in alive:
            aip = B[i][p]
            rowi = B[i]
            for j in alive:
                num = rowi[j] * piv - aip * rowp[j]
                q, r = divmod(num, prev)
                assert r == 0, "Bareiss division failed"
                rowi[j] = q
        prev = piv
    return True, 0


def certify_top_eigenvalue(L, m):
    """True iff lambda_max(L) == m, certified exactly (PSD + singular)."""
    n = len(L)
    if n == 0:
        return m == 0
    S = [[(m if i == j else 0) - L[i][j] for j in range(n)] for i in range(n)]
    psd, nullity = bareiss_psd_nullity(S)
    return bool(psd and nullity and nullity > 0)


def lambda_le_int(L, t):
    """True iff lambda_max(L) <= t (int t), exact."""
    n = len(L)
    if n == 0:
        return 0 <= t
    S = [[(t if i == j else 0) - L[i][j] for j in range(n)] for i in range(n)]
    psd, _ = bareiss_psd_nullity(S)
    return psd


# ---------------- exact kernel by Fraction RREF per block ----------------

def face_blocks(L):
    """Blocks of indices coupled by nonzero off-diagonals of L."""
    n = len(L)
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(n):
        for j in range(n):
            if i != j and L[i][j]:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[ri] = rj
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(i)
    return list(groups.values())


def rref_kernel_block(A_sub, col_order):
    """Kernel basis of dense int matrix A_sub (rows x cols) over Q.

    Columns are processed in col_order (indices into A_sub columns).
    Returns list of vectors (lists of Fraction, length = ncols).
    Plain Fraction Gauss-Jordan; every vector is re-verified by caller.
    """
    nrows = len(A_sub)
    ncols = len(A_sub[0]) if nrows else 0
    M = [[Fraction(A_sub[r][c]) for c in range(ncols)] for r in range(nrows)]
    pivots = []  # (row, col)
    r = 0
    for c in col_order:
        piv_row = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv_row = i
                break
        if piv_row is None:
            continue
        M[r], M[piv_row] = M[piv_row], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivots.append((r, c))
        r += 1
        if r >= nrows:
            break
    pivot_cols = {c for _, c in pivots}
    basis = []
    for free in col_order:
        if free in pivot_cols:
            continue
        vec = [Fraction(0)] * ncols
        vec[free] = Fraction(1)
        for (ri, c) in pivots:
            vec[c] = -M[ri][free]
        basis.append(vec)
    return basis


def eigenspace_basis(L, m, rng=None, shuffle=False):
    """Exact basis of ker(mI-L). Vectors: lists of Fraction (len = dim).

    Computed block by block. Each vector is verified over Z/Q here:
    (mI-L)v == 0 exactly, else AssertionError (audit must not pass silently).
    """
    n = len(L)
    if n == 0:
        return []
    A = [[(m if i == j else 0) - L[i][j] for j in range(n)] for i in range(n)]
    out = []
    for block in face_blocks(L):
        b = sorted(block)
        Asub = [[A[i][j] for j in b] for i in b]
        order = list(range(len(b)))
        if shuffle and rng is not None:
            rng.shuffle(order)
        for vsub in rref_kernel_block(Asub, order):
            vec = [Fraction(0)] * n
            for idx, val in zip(b, vsub):
                vec[idx] = val
            # exact verification
            Lv = mat_vec(L, vec)
            for i in range(n):
                assert Lv[i] == m * vec[i], "kernel verification failed"
            out.append(vec)
    return out


def support_of(vec):
    return {i for i, v in enumerate(vec) if v != 0}


def is_elementary_witness(basis_vec, all_basis):
    """RREF basis vectors are elementary (private free coordinate argument).

    We additionally brute-check: no small combination has support strictly
    inside supp(basis_vec) except scalar multiples (searched over coeffs
    in {-2..2} when dim small; else trust the RREF argument + random search
    done by caller). Here we just return True for RREF vectors; caller
    records the method. Adversarial combos are labelled non-elementary.
    """
    return True


# ---------------- combinatorial objects: U, N, J, contractions ----------------

def misses(nbr, u, face):
    """Number of vertices of face non-adjacent to u (u not in face)."""
    return sum(1 for v in face if v not in nbr[u])


def U_of_face(n, nbr, tau):
    s = set(tau)
    for u in range(n):
        if u not in s and misses(nbr, u, tau) <= 1:
            s.add(u)
    return frozenset(s)


def common_nbrs(n, nbr, face):
    """N(face): vertices outside face adjacent to every vertex of face."""
    fs = set(face)
    out = set()
    for u in range(n):
        if u in fs:
            continue
        if all(u in nbr[v] for v in face):
            out.add(u)
    return out


def complement_components(nbr, verts):
    """Components of complement graph on verts (BFS)."""
    remaining = set(verts)
    comps = []
    while remaining:
        seed = min(remaining)
        remaining.remove(seed)
        comp = {seed}
        stack = [seed]
        while stack:
            v = stack.pop()
            # complement neighbours: in remaining, not adjacent in G, != v
            new = {u for u in remaining if u not in nbr[v]}
            remaining -= new
            comp |= new
            stack.extend(new)
        comps.append(sorted(comp))
    return comps


def eps_sign(w, g):
    return -1 if (sum(1 for u in g if u < w) % 2) else 1


class LevelData:
    """Faces and Laplacians at levels k-1, k, k+1 for one graph."""

    def __init__(self, n, nbr, k):
        self.n, self.nbr, self.k = n, nbr, k
        # (k-1)-faces have k vertices, k-faces k+1, (k+1)-faces k+2.
        self.Flo = all_cliques(n, nbr, k)       # level k-1
        self.Fmid = all_cliques(n, nbr, k + 1)  # level k
        self.Fhi = all_cliques(n, nbr, k + 2)   # level k+1
        self.i_lo = {f: i for i, f in enumerate(self.Flo)}
        self.i_mid = {f: i for i, f in enumerate(self.Fmid)}
        # Dmid: C_k -> C_{k-1} (boundary of k-faces); Dhi: C_{k+1} -> C_k
        self.Dmid = boundary_matrix(self.Fmid, self.Flo) if self.Fmid else []
        self.Dhi = boundary_matrix(self.Fhi, self.Fmid) if self.Fhi and self.Fmid else (
            [[] for _ in self.Fmid])
        self.Lmid = gram_up(self.Dhi) if self.Fmid else []
        # L at level k-1 needs Dmid as its "up" boundary: L_{k-1}=Dmid*Dmid^T
        self.Llo = gram_up(self.Dmid) if self.Flo else []
        self.Ucache = {}


def contraction_vec(data, x_vec, w):
    """h^w as dict (k-1)-face -> Fraction, from x_vec over Fmid."""
    h = {}
    for idx, val in enumerate(x_vec):
        if val == 0:
            continue
        tau = data.Fmid[idx]
        if w in tau:
            g = tuple(u for u in tau if u != w)
            h[g] = h.get(g, Fraction(0)) + eps_sign(w, g) * val
    return {f: v for f, v in h.items() if v != 0}


def check_eigen_and_cycle(data, m, vec):
    """Return (is_eigen, is_cycle, fail_inside, fail_outside) helpers.

    is_cycle: Dmid*vec == 0 exactly (every (k-1)-face component).
    """
    Lv = mat_vec(data.Lmid, vec)
    is_eig = all(Lv[i] == m * vec[i] for i in range(len(vec)))
    if data.Dmid:
        bv = boundary_vec(data.Dmid, vec)
        is_cyc = all(v == 0 for v in bv)
    else:
        is_cyc = True
    return is_eig, is_cyc, Lv


def audit_witness(data, m, x_vec, elementary, stats, fails, tag):
    """Full chain checks for one witness vector. Mutates stats/fails."""
    n, nbr, k = data.n, data.nbr, data.k
    Fmid = data.Fmid
    supp = support_of(x_vec)
    stats["witnesses"] = stats.get("witnesses", 0) + 1
    if elementary:
        stats["elementary"] = stats.get("elementary", 0) + 1
    eig, cyc, _ = check_eigen_and_cycle(data, m, x_vec)
    if not eig:
        stats["FAIL_x_not_eigen"] = stats.get("FAIL_x_not_eigen", 0) + 1
        fails.append((tag, "x_not_eigen"))
    if not cyc:
        stats["FAIL_x_not_cycle"] = stats.get("FAIL_x_not_cycle", 0) + 1
        fails.append((tag, "x_not_cycle"))
    # U sets on support
    Umap = {}
    for idx in supp:
        tau = Fmid[idx]
        if tau not in data.Ucache:
            data.Ucache[tau] = U_of_face(n, nbr, tau)
        Umap[idx] = data.Ucache[tau]
    # Support form for EVERY face of EVERY witness
    for idx in supp:
        U = Umap[idx]
        stats["support_faces"] = stats.get("support_faces", 0) + 1
        if len(U) != m:
            stats["FAIL_support_size"] = stats.get("FAIL_support_size", 0) + 1
            fails.append((tag, "support_size", Fmid[idx], len(U), m))
        cnum = len(complement_components(nbr, U))
        if cnum < k + 2:
            stats["FAIL_support_join"] = stats.get("FAIL_support_join", 0) + 1
            fails.append((tag, "support_join", Fmid[idx], cnum))
    # U-restriction for every z: check cycle + eigen inside AND outside
    # precompute U for all mid faces once (cached on data)
    Uall = []
    for tau in Fmid:
        if tau not in data.Ucache:
            data.Ucache[tau] = U_of_face(n, nbr, tau)
        Uall.append(data.Ucache[tau])
    for z in range(n):
        inside = {i for i in range(len(Fmid)) if z in Uall[i]}
        y = [x_vec[i] if i in inside else Fraction(0) for i in range(len(Fmid))]
        stats["Urestr_tests"] = stats.get("Urestr_tests", 0) + 1
        ysupp = support_of(y)
        if ysupp and ysupp < supp:
            stats["Urestr_proper"] = stats.get("Urestr_proper", 0) + 1
        if not ysupp:
            stats["Urestr_zero"] = stats.get("Urestr_zero", 0) + 1
            continue
        Ly = mat_vec(data.Lmid, y)
        bad_in = any(Ly[i] != m * y[i] for i in inside)
        bad_out = any(Ly[i] != m * y[i] for i in range(len(Fmid))
                        if i not in inside)
        if bad_in:
            stats["FAIL_Urestr_inside"] = stats.get("FAIL_Urestr_inside", 0) + 1
            fails.append((tag, "Urestr_inside", z))
        if bad_out:
            stats["FAIL_Urestr_outside"] = stats.get("FAIL_Urestr_outside", 0) + 1
            fails.append((tag, "Urestr_outside", z))
        bv = boundary_vec(data.Dmid, y) if data.Dmid else []
        if any(v != 0 for v in bv):
            stats["FAIL_Urestr_cycle"] = stats.get("FAIL_Urestr_cycle", 0) + 1
            fails.append((tag, "Urestr_cycle", z))
        else:
            stats["Urestr_cycle_ok"] = stats.get("Urestr_cycle_ok", 0) + 1
        # negative control: restriction to faces inside closed nbhd N[z]
        closed = {z} | nbr[z]
        y2 = [x_vec[i] if set(Fmid[i]) <= closed else Fraction(0)
              for i in range(len(Fmid))]
        s2 = support_of(y2)
        if s2 and s2 < supp:
            stats["naive_proper"] = stats.get("naive_proper", 0) + 1
            Ly2 = mat_vec(data.Lmid, y2)
            if any(Ly2[i] != m * y2[i] for i in range(len(Fmid))):
                stats["naive_not_eigen"] = stats.get("naive_not_eigen", 0) + 1
    # No-near-miss for every apex
    for w in range(n):
        h = contraction_vec(data, x_vec, w)
        if not h:
            continue
        Sw = set()
        for f in h:
            Sw |= set(f)
        for z in nbr[w]:
            if z in Sw:
                continue
            for rho in h:
                stats["nearmiss_tests"] = stats.get("nearmiss_tests", 0) + 1
                outside = sum(1 for u in rho if u not in nbr[z])
                if outside == 1:
                    stats["FAIL_nearmiss"] = stats.get("FAIL_nearmiss", 0) + 1
                    fails.append((tag, "nearmiss", w, z, rho))
    if not elementary:
        return
    # U-constancy
    distinct_U = set(Umap.values())
    if len(distinct_U) != 1:
        stats["FAIL_Uconst"] = stats.get("FAIL_Uconst", 0) + 1
        fails.append((tag, "Uconst", len(distinct_U)))
    else:
        stats["Uconst_ok"] = stats.get("Uconst_ok", 0) + 1
    # J-constancy at every apex
    for w in range(n):
        h = contraction_vec(data, x_vec, w)
        if not h:
            continue
        Sw = set()
        for f in h:
            Sw |= set(f)
        Jvals = set()
        for rho in h:
            Jvals.add(frozenset(common_nbrs(n, nbr, rho) - Sw))
        stats["J_apices"] = stats.get("J_apices", 0) + 1
        if len(Jvals) != 1:
            stats["FAIL_Jconst"] = stats.get("FAIL_Jconst", 0) + 1
            fails.append((tag, "Jconst", w))


def combine(basis, coeffs):
    dim = len(basis[0]) if basis else 0
    out = [Fraction(0)] * dim
    for c, b in zip(coeffs, basis):
        if c:
            for i, v in enumerate(b):
                if v:
                    out[i] += c * v
    return out


def audit_one_graph(n, nbr, k, m, label, n_shuffles=2, n_adversarial=6,
                    seed=12345):
    """Certify equality + audit witnesses. Returns record dict."""
    data = LevelData(n, nbr, k)
    rec = {"label": label, "n": n, "k": k, "m": m,
           "F_lo": len(data.Flo), "F_mid": len(data.Fmid),
           "F_hi": len(data.Fhi)}
    cert_mid = certify_top_eigenvalue(data.Lmid, m) if data.Fmid else (m == 0)
    cert_lo = certify_top_eigenvalue(data.Llo, m) if data.Flo else (m == 0)
    rec["cert_lambda_k_eq_m"] = cert_mid
    rec["cert_lambda_km1_eq_m"] = cert_lo
    stats, fails = {}, []
    if not (cert_mid and cert_lo):
        stats["FAIL_lambda_cert"] = 1
        fails.append(("lambda_cert", cert_mid, cert_lo))
        rec["stats"] = stats
        rec["fails"] = [str(f) for f in fails[:20]]
        rec["dim_witness"] = 0
        return rec
    rng = random.Random(seed)
    basis0 = eigenspace_basis(data.Lmid, m)
    rec["dim_witness"] = len(basis0)
    witnesses = []  # (vec, elementary, tag)
    seen = set()
    def push(vec, elem, tag):
        if all(v == 0 for v in vec):
            return
        key = tuple(vec)
        if key in seen:
            return
        seen.add(key)
        witnesses.append((vec, elem, tag))
    for i, b in enumerate(basis0):
        push(b, True, f"rref0-{i}")
    if len(basis0) > 1:
        for s in range(n_shuffles):
            srng = random.Random(seed + 1000 * s + 17)
            for i, b in enumerate(eigenspace_basis(data.Lmid, m, srng, True)):
                push(b, True, f"rref{s+1}-{i}")
        # adversarial rational combinations (non-elementary in general)
        primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
        push(combine(basis0, [Fraction(primes[i % len(primes)])
                               for i in range(len(basis0))]),
             False, "adv-prime")
        push(combine(basis0, [Fraction(1, i + 2) for i in range(len(basis0))]),
             False, "adv-frac")
        push(combine(basis0, [Fraction(1)] * len(basis0)), False, "adv-sumall")
        # pairwise sums/differences (where P1-type behaviour lives).
        # All pairs when dim<=10; for larger dims, all pairs among the
        # first 8 plus seeded random pairs (bounds the quadratic blow-up
        # on dense a=0 joins, where restrictions are trivial anyway).
        if len(basis0) <= 10:
            pair_list = [(a, b) for a in range(len(basis0))
                         for b in range(a + 1, len(basis0))]
        else:
            pair_list = [(a, b) for a in range(8)
                         for b in range(a + 1, 8)]
            prng = random.Random(seed + 31337)
            seen_pairs = set(pair_list)
            while len(pair_list) < 60:
                a, b = sorted(prng.sample(range(len(basis0)), 2))
                if (a, b) not in seen_pairs:
                    seen_pairs.add((a, b))
                    pair_list.append((a, b))
        for a, bidx in pair_list:
            cf = [Fraction(0)] * len(basis0)
            cf[a], cf[bidx] = Fraction(1), Fraction(1)
            push(combine(basis0, cf), False, f"adv-pair-{a}-{bidx}")
            cf[bidx] = Fraction(-1)
            push(combine(basis0, cf), False, f"adv-diff-{a}-{bidx}")
        arng = random.Random(seed + 999)
        for t in range(n_adversarial):
            cf = [Fraction(arng.choice([-3, -2, -1, 0, 1, 2, 3]))
                  for _ in basis0]
            push(combine(basis0, cf), False, f"adv-rand-{t}")
            cf2 = [Fraction(arng.choice([-1, 0, 1]), 2) for _ in basis0]
            push(combine(basis0, cf2), False, f"adv-half-{t}")
    for vec, elem, tag in witnesses:
        audit_witness(data, m, vec, elem, stats, fails, tag)
    # elementarity spot-check: search small combos for strictly smaller support
    if 1 < len(basis0) <= 6:
        small_found = 0
        for b in basis0:
            sb = support_of(b)
            for coeffs in itertools.product([-1, 0, 1], repeat=len(basis0)):
                if not any(coeffs):
                    continue
                v = combine(basis0, [Fraction(c) for c in coeffs])
                sv = support_of(v)
                if sv and sv < sb:
                    # proportional to b would have equal support; strict is real
                    small_found += 1
                    break
        rec["elementarity_small_search_violations"] = small_found
        if small_found:
            stats["FAIL_elementarity_search"] = small_found
    rec["stats"] = dict(sorted(stats.items()))
    rec["fails"] = [str(f) for f in fails[:30]]
    rec["n_fails"] = len(fails)
    rec["total_FAIL_keys"] = sum(v for kk, v in stats.items()
                                 if kk.startswith("FAIL"))
    return rec


# ---------------- input lists / graph builders ----------------

SPECIAL5 = ["G]~v~w", "H]~v~z}", "HEr]u~}", "HEr]v~}", "HFz~v~}"]
MIXED26 = ["GTnvnk", "G]zl|{", "HQhTQj{", "HQhTQj}", "HQhTUj{", "HQhTUh}",
           "HQhTUj}", "HQhVUj{", "H]zn\\}~", "HEv^vvz", "HEv\\|}~",
           "HQjfNM~", "HTnvvvz", "HCf]uz|", "HCf]~r]", "HCf]~r}",
           "HTm~vvz", "HCrK}]~", "HEv~vz|", "HQinVVj", "HCdcrJ|",
           "HCdbMr}", "HCdbKz}", "HCdbNr}", "HQjlvZl", "HQjn^rm"]


def load_eq(eqdir, fname):
    path = os.path.join(eqdir, fname)
    out = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            d = json.loads(line)
            if "summary" in d or d.get("equality") is False:
                continue
            if "g6" not in d:
                continue
            m = d.get("m", d.get("lam2_ceil", d.get("nu1")))
            out.append((d["g6"], int(m)))
    return out


def m_lookup(eqdir):
    """Map g6 -> m at k=2 from the 8a5e601 k=2 list (re-certified later)."""
    lut = {}
    for g, m in load_eq(eqdir, "eq_k2_n8_n9c_from_c2ff205.jsonl"):
        lut[g] = m
    return lut


def complete_multipartite_K2222():
    """K_{2,2,2,2} on 8 vertices, parts {0,1},{2,3},{4,5},{6,7}."""
    n = 8
    parts = [{0, 1}, {2, 3}, {4, 5}, {6, 7}]
    nbr = [set() for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b and not any(a in p and b in p for p in parts):
                nbr[a].add(b)
    return n, nbr


def find_m_equality(n, nbr, k):
    """Return integer m>0 with lambda_k=lambda_{k-1}=m certified, else None.

    Tries m = n..1 (Duval-Reiner bound lambda <= n). Exact PSD tests.
    """
    data = LevelData(n, nbr, k)
    if not data.Fhi:
        return None
    for m in range(n, 0, -1):
        if certify_top_eigenvalue(data.Llo, m) and \
                certify_top_eigenvalue(data.Lmid, m):
            return m
    return None


def random_join_graph(rng, k, n_target, internal_pct=40, extra_pct=25):
    """Random graph whose first m0 vertices induce a (k+2)-join.

    Blocks partition [m0]; inside each block arbitrary random edges
    (non-independent parts allowed); between blocks all edges.
    Remaining vertices (if any) wired randomly. Returns (n, nbr, m0).
    Equality is NOT guaranteed; caller must certify with find_m_equality.
    """
    nblocks = k + 2
    m0 = rng.randint(nblocks, max(nblocks, n_target - rng.randint(0, 2)))
    m0 = min(m0, n_target)
    # random composition of m0 into nblocks positive parts
    cuts = sorted(rng.sample(range(1, m0), nblocks - 1)) if m0 > nblocks else \
        list(range(1, nblocks))
    bounds = [0] + cuts + [m0]
    block_of = {}
    for bi in range(nblocks):
        for v in range(bounds[bi], bounds[bi + 1]):
            block_of[v] = bi
    nbr = [set() for _ in range(n_target)]
    for a in range(n_target):
        for b in range(a + 1, n_target):
            if a < m0 and b < m0:
                edge = (block_of[a] != block_of[b]) or \
                    (rng.randrange(100) < internal_pct)
            else:
                edge = rng.randrange(100) < extra_pct
            if edge:
                nbr[a].add(b)
                nbr[b].add(a)
    return n_target, nbr, m0


def summarize(records, extra=None):
    tot = {}
    for r in records:
        for kk, vv in r.get("stats", {}).items():
            tot[kk] = tot.get(kk, 0) + vv
    s = {"graphs": len(records),
         "graphs_with_FAIL": sum(1 for r in records
                                 if r.get("total_FAIL_keys", 0)),
         "total_FAIL": sum(v for kk, v in tot.items()
                           if kk.startswith("FAIL")),
         "totals": dict(sorted(tot.items())),
         "dim_hist": {}}
    for r in records:
        d = str(r.get("dim_witness"))
        s["dim_hist"][d] = s["dim_hist"].get(d, 0) + 1
    if extra:
        s.update(extra)
    return s


def run_g6_list(items, k, shuffles, adversarial, seed0=4242):
    recs = []
    for idx, (g, m) in enumerate(items):
        n, nbr = decode_g6(g)
        rec = audit_one_graph(n, nbr, k, m, g, shuffles, adversarial,
                              seed=seed0 + idx)
        rec["g6"] = g
        recs.append(rec)
        print(f"[{idx+1}/{len(items)}] {g} k={k} m={m} "
              f"dim={rec.get('dim_witness')} FAIL={rec.get('total_FAIL_keys')}",
              flush=True)
    return recs


def mode_special(eqdir):
    lut = m_lookup(eqdir)
    items = []
    missing = []
    for g in SPECIAL5 + MIXED26:
        if g in lut:
            items.append((g, lut[g]))
        else:
            missing.append(g)
    assert not missing, f"special graphs missing from k2 list: {missing}"
    recs = run_g6_list(items, k=2, shuffles=3, adversarial=8)
    # K_{2,2,2,2} built combinatorially as cross-check (should match G]~v~w)
    n, nbr = complete_multipartite_K2222()
    g6k = encode_g6(n, nbr)
    m = find_m_equality(n, nbr, 2)
    rec_k = audit_one_graph(n, nbr, 2, m, "K2222-built", 3, 8, seed=777)
    rec_k["g6_built"] = g6k
    rec_k["matches_G_tilde"] = (g6k == "G]~v~w")
    recs.append(rec_k)
    # disconnected variants: special graph + isolated vertex (equality kept)
    for g, m in items[:5]:
        n, nbr = decode_g6(g)
        nbr2 = [set(s) for s in nbr] + [set()]
        rec = audit_one_graph(n + 1, nbr2, 2, m, g + "+iso", 1, 4, seed=555)
        rec["g6"] = g + "+iso"
        recs.append(rec)
    return recs, summarize(recs)


def mode_p1():
    """Exact HCdcrJ~ certificate: w=8, z=3 adjacent private, L2x=5x."""
    g, m, w, z = "HCdcrJ~", 5, 8, 3
    n, nbr = decode_g6(g)
    data = LevelData(n, nbr, 2)
    assert certify_top_eigenvalue(data.Lmid, m)
    assert certify_top_eigenvalue(data.Llo, m)
    basis = eigenspace_basis(data.Lmid, m)
    cert_x = {(0, 4, 6): -1, (0, 4, 8): 1, (0, 6, 8): -1, (1, 5, 7): -1,
              (1, 5, 8): 1, (1, 7, 8): -1, (2, 5, 7): -1, (2, 5, 8): 1,
              (2, 7, 8): -1, (4, 6, 8): 1, (5, 7, 8): 2}
    x = [Fraction(0)] * len(data.Fmid)
    for tau, v in cert_x.items():
        x[data.i_mid[tau]] = Fraction(v)
    eig, cyc, _ = check_eigen_and_cycle(data, m, x)
    h = contraction_vec(data, x, w)
    Sw = set()
    for f in h:
        Sw |= set(f)
    J1 = sorted(common_nbrs(n, nbr, (4, 6)) - Sw)
    J2 = sorted(common_nbrs(n, nbr, (5, 7)) - Sw)
    # is x in the span? (eig+cyc already prove it is a witness)
    # check x is NOT elementary: its U sets are non-constant
    Us = {U_of_face(n, nbr, data.Fmid[i]) for i in support_of(x)}
    out = {"g6": g, "m": m, "dim_witness": len(basis),
           "cert_x_is_eigen": eig, "cert_x_is_cycle": cyc,
           "w": w, "z": z, "z_adjacent_w": z in nbr[w],
           "z_in_Sw": z in Sw, "Sw": sorted(Sw),
           "J_46": J1, "J_57": J2,
           "private_holds": (z in J1 and z not in J2),
           "distinct_U_on_supp_x": len(Us),
           "verdict": "P1_REFUTED" if (eig and z in nbr[w]
                                       and z not in Sw and z in J1
                                       and z not in J2) else "P1_CHECK_FAIL"}
    # also full audit of this x (support form must still hold per face)
    stats, fails = {}, []
    audit_witness(data, m, x, False, stats, fails, "p1-cert")
    out["cert_x_audit_stats"] = dict(sorted(stats.items()))
    out["cert_x_audit_FAIL"] = sum(v for kk, v in stats.items()
                                    if kk.startswith("FAIL"))
    return [], out


def pure_join(rng, k, nverts, internal_pct):
    """(k+2)-join on exactly nverts vertices (m=n by sufficiency+ceiling)."""
    nblocks = k + 2
    assert nverts >= nblocks
    if nverts > nblocks:
        cuts = sorted(rng.sample(range(1, nverts), nblocks - 1))
    else:
        cuts = list(range(1, nblocks))
    bounds = [0] + cuts + [nverts]
    block_of = {}
    for bi in range(nblocks):
        for v in range(bounds[bi], bounds[bi + 1]):
            block_of[v] = bi
    nbr = [set() for _ in range(nverts)]
    for a in range(nverts):
        for b in range(a + 1, nverts):
            if block_of[a] != block_of[b] or \
                    rng.randrange(100) < internal_pct:
                nbr[a].add(b)
                nbr[b].add(a)
    return nbr, [bounds[i + 1] - bounds[i] for i in range(nblocks)]


def mode_planted(seed=20261128):
    """Planted (k+2)-joins, k=2,3,4, n=6..12, non-independent parts.

    Pure joins have m=n (certified in audit_one_graph, no search needed).
    Isolated/pendant extensions to n=11,12 keep m (no new k-faces for
    k>=2) and are likewise certified directly. This avoids an m-search
    over dense Bareiss PSDs while covering the required range.
    """
    rng = random.Random(seed)
    recs = []
    specs = []
    for k in (2, 3, 4):
        for nv in range(max(6, k + 2), 11):
            for pct in (0, 50):
                if (k, nv, pct) == (4, 10, 50):
                    continue  # dense Bareiss blow-up; pct0 covers n=10,k=4
                specs.append((k, nv, pct))
    for t, (k, nv, pct) in enumerate(specs):
        nbr, parts = pure_join(rng, k, nv, pct)
        label = f"purejoin-k{k}-n{nv}-pct{pct}"
        rec = audit_one_graph(nv, nbr, k, nv, label, 1, 4, seed=seed + t)
        rec["g6"] = encode_g6(nv, nbr)
        rec["planted_parts"] = parts
        recs.append(rec)
        print(f"kept {label} parts={parts} dim={rec.get('dim_witness')} "
              f"FAIL={rec.get('total_FAIL_keys')}", flush=True)
    # extensions: +isolated and +pendant vertices (reach n=11,12; m kept)
    base = [(2, 9), (3, 9), (4, 8), (2, 10), (4, 9)]
    for t, (k, nv) in enumerate(base):
        nbr, parts = pure_join(rng, k, nv, 30)
        for extra, kind in ((1, "iso"), (2, "iso"), (1, "pend"), (2, "pend")):
            n2 = nv + extra
            if n2 > 12:
                continue
            nbr2 = [set(s) for s in nbr] + [set() for _ in range(extra)]
            if kind == "pend":
                for e in range(extra):
                    v = nv + e
                    nbr2[v].add(0)
                    nbr2[0].add(v)
            label = f"join{k}-n{nv}+{kind}{extra}-N{n2}"
            rec = audit_one_graph(n2, nbr2, k, nv, label, 1, 4,
                                  seed=seed + 500 + t * 10 + extra)
            rec["g6"] = encode_g6(n2, nbr2)
            rec["planted_parts"] = parts
            recs.append(rec)
            print(f"kept {label} dim={rec.get('dim_witness')} "
                  f"FAIL={rec.get('total_FAIL_keys')}", flush=True)
    by_k = {}
    for r in recs:
        by_k[r["k"]] = by_k.get(r["k"], 0) + 1
    return recs, summarize(recs, {"planted_kept": len(recs),
                                   "planted_by_k": by_k})


def mode_census_k1_small(max_n=7):
    """Brute-force ALL graphs n<=max_n at k=1: equality <=> 3-join of size m.

    Equality decided ONLY by exact PSD certification over integer m
    (integrality is thus tested, not assumed, in this range: any graph
    with lambda0 non-integral cannot certify and must also fail the
    join condition with m=ceil checked separately below).
    For completeness we record lambda0 integrality via PSD at ceil.
    Graphs are enumerated by edge subsets (labelled); counts are labelled.
    """
    recs = []
    total = eq_count = mismatch = 0
    mism = []
    for n in range(3, max_n + 1):
        pairs = [(a, b) for a in range(n) for b in range(a + 1, n)]
        for mask in range(1 << len(pairs)):
            nbr = [set() for _ in range(n)]
            for i, (a, b) in enumerate(pairs):
                if (mask >> i) & 1:
                    nbr[a].add(b)
                    nbr[b].add(a)
            total += 1
            m = find_m_equality(n, nbr, 1)
            is_eq = m is not None
            # join of size m' = lambda0 if integral; brute over all sizes:
            # theorem needs m' = lambda0. If is_eq, m'=m. If not eq, check
            # no U with |U|=lambda0 (when lambda0 integral) is a 3-join.
            has_join_for_m = False
            if is_eq:
                eq_count += 1
                for U in itertools.combinations(range(n), m):
                    if len(complement_components(nbr, U)) >= 3:
                        has_join_for_m = True
                        break
                if not has_join_for_m:
                    mismatch += 1
                    mism.append((encode_g6(n, nbr), m, "eq_no_join"))
            else:
                # find lambda0 if integral: largest t with certify(Llo,t)
                data = LevelData(n, nbr, 1)
                lam0 = None
                for t in range(n, -1, -1):
                    if data.Flo and certify_top_eigenvalue(data.Llo, t):
                        lam0 = t
                        break
                if lam0:
                    for U in itertools.combinations(range(n), lam0):
                        if len(complement_components(nbr, U)) >= 3:
                            has_join_for_m = True
                            break
                    if has_join_for_m:
                        mismatch += 1
                        mism.append((encode_g6(n, nbr), lam0, "join_no_eq"))
        print(f"census k1 n={n} done total={total} eq={eq_count} "
              f"mismatch={mismatch}", flush=True)
    summ = {"labelled_graphs": total, "equality_labelled": eq_count,
            "mismatches": mismatch, "mismatch_examples": mism[:10]}
    return recs, summ


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True,
                    choices=["special", "k1", "k3n8", "k4", "p1",
                             "planted", "census-k1-small"])
    ap.add_argument("--eqdir", default="")
    ap.add_argument("--out", required=True)
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()
    if args.mode == "special":
        recs, summ = mode_special(args.eqdir)
    elif args.mode == "p1":
        recs, summ = mode_p1()
    elif args.mode == "planted":
        recs, summ = mode_planted()
    elif args.mode == "census-k1-small":
        recs, summ = mode_census_k1_small(6)
    elif args.mode == "k1":
        items = [(g, m) for g, m in load_eq(args.eqdir, "eq_k1_n4to8.jsonl")
                 if decode_g6(g)[0] <= 7]
        if args.limit:
            items = items[:args.limit]
        recs = run_g6_list(items, k=1, shuffles=2, adversarial=6)
        summ = summarize(recs)
    elif args.mode == "k3n8":
        items = load_eq(args.eqdir, "eq_k3_n8.jsonl")
        # eq_k3_n8 rows carry lam2_ceil via load_eq fallback; keep all
        if args.limit:
            items = items[:args.limit]
        recs = run_g6_list(items, k=3, shuffles=1, adversarial=4)
        summ = summarize(recs)
    elif args.mode == "k4":
        items = load_eq(args.eqdir, "eq_k4_n8.jsonl") + \
            load_eq(args.eqdir, "eq_k4_n9c.jsonl")[:60]
        if args.limit:
            items = items[:args.limit]
        recs = run_g6_list(items, k=4, shuffles=1, adversarial=4)
        summ = summarize(recs)
    with open(args.out, "w") as fh:
        json.dump({"mode": args.mode, "summary": summ, "records": recs},
                  fh, indent=1, sort_keys=True)
    print(json.dumps(summ, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
