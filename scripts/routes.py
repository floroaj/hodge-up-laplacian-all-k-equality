#!/usr/bin/env python3
"""Exact (zero-float) tests of Routes A/B/C for the J-Constancy Lemma (Part 2).

For every equality graph (level k, m = lambda_k = lambda_{k-1}) this script works ONLY with
exact integer eigenvectors (hx.eigenspace: mod-p RREF + rational reconstruction + exact
re-verification) and checks, for a family of witnesses x (all RREF basis vectors = elementary
witnesses under several column orders, a generic combination, sparse random combinations):

  OV   Overlap lemma (proved in PROOF.md): for w !~ z, c = h^w|_{N(z)} equals h^z|_{N(w)},
       satisfies L c = m c, and x vanishes on every k-face with exactly one vertex outside
       N(w) and a different single vertex outside N(z).
  RA   Route A cross term c_z = <h_z,(mI-L)h_z> = <h_z, L h_zbar> for every z outside S_w,
       split by z ~ w / z !~ w and by trivial / proper restriction.
  RZ   restrictions h^{w,Z} = h^w|_{N(Z)}, Z subset of non-neighbours of w: eigenvector
       property, and J-constancy / adjacent privates of the support-minimal ones.
  JC   the J-Constancy Lemma as stated (min |S_w| apex), P1 / P2 statistics.
  RC   Route C: elementary vectors of E_m = ker(mI - L_{k-1}); J-constancy, nonempty I.
  SRA  strong Route A on E_m: c_z = 0 for every z outside S(h)?

Usage: python3 routes.py K FILE.jsonl [JOBS] [SHUFFLES]   (records with keys g6 and m/nu1)
"""
import itertools
import json
import random
import zlib
import sys
from multiprocessing import Pool

import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hx  # noqa: E402

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
          83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
          179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]


class Cx:
    """Clique complex data for one graph at levels k-1, k, k+1."""

    def __init__(self, n, adj, k):
        self.n, self.adj, self.k = n, adj, k
        self.Fkm1 = hx.cliques(n, adj, k)        # (k-1)-faces
        self.Fk = hx.cliques(n, adj, k + 1)      # k-faces
        self.Fkp1 = hx.cliques(n, adj, k + 2)    # (k+1)-faces
        self.ik = {f: i for i, f in enumerate(self.Fk)}
        self.ikm1 = {f: i for i, f in enumerate(self.Fkm1)}
        self.Lk = hx.up_lap(self.Fk, self.Fkp1)
        self.Lkm1 = hx.up_lap(self.Fkm1, self.Fk)
        self.fmask = {f: hx.mask_of(f) for f in self.Fkm1}
        self.cn = {f: hx.common_nbhd(n, adj, f) for f in self.Fkm1}


def contraction(C, x, w):
    """x: dict k-face -> int; returns dict (k-1)-face -> int (h^w)."""
    h = {}
    for tau, v in x.items():
        if v and w in tau:
            g = tuple(u for u in tau if u != w)
            h[g] = hx.eps(w, g) * v
    return h


def idx(C, h):
    return {C.ikm1[f]: v for f, v in h.items() if v}


def Q(C, m, h):
    """<h,(mI-L)h> exactly."""
    hi = idx(C, h)
    return m * hx.norm2(hi) - hx.quad(C.Lkm1, hi)


def is_eig(C, m, h):
    hi = idx(C, h)
    Lh = hx.apply(C.Lkm1, hi)
    return all(m * hi.get(i, 0) == Lh.get(i, 0) for i in set(hi) | set(Lh))


def restrict(C, h, mask):
    return {f: v for f, v in h.items() if v and (C.fmask[f] & ~mask) == 0}


def vsupp(C, h):
    s = 0
    for f, v in h.items():
        if v:
            s |= C.fmask[f]
    return s


def J_sets(C, h, S):
    return {f: C.cn[f] & ~S for f, v in h.items() if v}


def jstats(C, h):
    S = vsupp(C, h)
    J = J_sets(C, h, S)
    vals = set(J.values())
    inter = (1 << C.n) - 1
    union = 0
    for jm in vals:
        inter &= jm
        union |= jm
    return S, J, len(vals) == 1, inter, union & ~inter


def add(d, key, val=1):
    d[key] = d.get(key, 0) + val


def analyse_witness(C, m, x, st, details, gname, tag):
    n, adj = C.n, C.adj
    # cycle + eigen checks for x
    xi = {C.ik[f]: v for f, v in x.items() if v}
    Lx = hx.apply(C.Lk, xi)
    assert all(m * xi.get(i, 0) == Lx.get(i, 0) for i in set(xi) | set(Lx)), "x not an m-eigenvector"
    assert not hx.boundary_of_chain(x), "x not a cycle"
    H = {w: contraction(C, x, w) for w in range(n)}
    act = [w for w in range(n) if any(H[w].values())]
    for w in act:
        h = H[w]
        assert not hx.boundary_of_chain(h), "h^w not a cycle"
        assert is_eig(C, m, h), "h^w not an m-eigenvector"
    info = {}
    for w in act:
        S, J, const, I0, priv = jstats(C, H[w])
        info[w] = (S, const, I0, priv)
        add(st, "JC_pairs")
        if const:
            add(st, "JC_const_pairs")
            add(st, "JC_size_excess_%d" % (bin(S).count("1") + bin(I0).count("1") - m))
        # P1 / P2
        for z in hx.verts_of(priv):
            add(st, "P_private_instances")
            if (adj[w] >> z) & 1:
                add(st, "P1_adjacent_private")
                if len(details) < 40:
                    details.append({"g6": gname, "tag": tag, "kind": "adjacent_private", "w": w, "z": z,
                                    "S_w": hx.verts_of(S)})
            else:
                Sz = info[z][0] if z in info else vsupp(C, H[z])
                if Sz & ~S:
                    add(st, "P2_fail_not_subset")
                elif Sz == S:
                    add(st, "P2_fail_equal")
                else:
                    add(st, "P2_strict_subset")
        # Overlap lemma: every non-neighbour z of w
        Nw = adj[w]
        for z in range(n):
            if z == w or (Nw >> z) & 1:
                continue
            c = restrict(C, H[w], adj[z])
            c2 = restrict(C, H[z], Nw)
            add(st, "OV_pairs")
            if c != c2:
                add(st, "OV_FAIL_partner")
            if c and not is_eig(C, m, c):
                add(st, "OV_FAIL_eig")
                if len(details) < 40:
                    details.append({"g6": gname, "tag": tag, "kind": "OV_FAIL_eig", "w": w, "z": z})
            # x vanishes on k-faces with exactly one vertex outside N(w), a different one outside N(z)
            for tau, v in x.items():
                if not v:
                    continue
                outw = [u for u in tau if not (Nw >> u) & 1]
                outz = [u for u in tau if not (adj[z] >> u) & 1]
                if len(outw) == 1 and len(outz) == 1 and outw[0] != outz[0]:
                    add(st, "OV_FAIL_vanishing")
        # Route A for every z outside S_w (z != w)
        for z in range(n):
            if z == w or (S >> z) & 1:
                continue
            hz = restrict(C, H[w], adj[z])
            kind = "adj" if (Nw >> z) & 1 else "nonadj"
            if not hz:
                add(st, "RA_%s_zero" % kind)
                continue
            if hz == {f: v for f, v in H[w].items() if v}:
                add(st, "RA_%s_full" % kind)
                continue
            assert not hx.boundary_of_chain(hz), "off-support cycle condition violated"
            cz = Q(C, m, hz)
            assert cz >= 0
            add(st, "RA_%s_proper_c%s" % (kind, "0" if cz == 0 else "pos"))
            if cz > 0 and len(details) < 40:
                details.append({"g6": gname, "tag": tag, "kind": "RA_cpos_" + kind, "w": w, "z": z, "c_z": cz})
        # RZ: restrictions to N(Z), Z subset of non-neighbours of w (only Z meeting S-relevant set)
        nonnb = [z for z in range(n) if z != w and not (Nw >> z) & 1 and (adj[z] & S)]
        seen = {}
        for r in range(len(nonnb) + 1):
            for Z in itertools.combinations(nonnb, r):
                msk = (1 << n) - 1
                for z in Z:
                    msk &= adj[z]
                key = msk & S
                if key in seen:
                    continue
                hz = restrict(C, H[w], msk)
                seen[key] = hz
                if hz:
                    add(st, "RZ_restrictions")
                    if not is_eig(C, m, hz):
                        add(st, "RZ_FAIL_eig")
        # support-minimal nonzero restrictions
        nz = [(len(h2), k2, h2) for k2, h2 in seen.items() if h2]
        nz.sort(key=lambda t: t[0])
        minimal = []
        for ln, k2, h2 in nz:
            fs = set(f for f, v in h2.items() if v)
            if not any(set(f for f, v in h3.items() if v) < fs for _, _, h3 in nz):
                minimal.append(h2)
        for h2 in minimal:
            S2, J2, const2, I2, priv2 = jstats(C, h2)
            add(st, "RZmin_count")
            if const2:
                add(st, "RZmin_Jconst")
            else:
                adjp = [z for z in hx.verts_of(priv2) if (Nw >> z) & 1]
                nonp = [z for z in hx.verts_of(priv2) if not (Nw >> z) & 1]
                add(st, "RZmin_nonconst")
                if nonp:
                    add(st, "RZmin_FAIL_nonadj_private")
                if adjp:
                    add(st, "RZmin_adjacent_private")
                    if len(details) < 40:
                        details.append({"g6": gname, "tag": tag, "kind": "RZmin_adjacent_private", "w": w,
                                        "privates": adjp, "S": hx.verts_of(S2)})
    # J-constancy lemma as stated: min |S_w| apex (ties -> min |supp|)
    if act:
        best = min(act, key=lambda w: (bin(info[w][0]).count("1"), sum(1 for v in H[w].values() if v)))
        add(st, "JC_witnesses")
        if info[best][1]:
            add(st, "JC_minS_const")
        else:
            add(st, "JC_minS_FAIL")
            if len(details) < 40:
                details.append({"g6": gname, "tag": tag, "kind": "JC_minS_FAIL", "w": best})
        if any(info[w][1] for w in act):
            add(st, "JC_some_w_const")
        if all(info[w][1] for w in act):
            add(st, "JC_all_w_const")


def analyse_Em(C, m, h, st, details, gname, tag):
    S, J, const, I0, priv = jstats(C, h)
    add(st, "RC_vectors")
    if const:
        add(st, "RC_const")
        if I0:
            add(st, "RC_const_nonemptyI")
    if I0:
        add(st, "RC_nonemptyI")
        if not const:
            add(st, "RC_nonemptyI_nonconst")
    for z in range(C.n):
        if (S >> z) & 1:
            continue
        hz = restrict(C, h, C.adj[z])
        if not hz or hz == {f: v for f, v in h.items() if v}:
            continue
        cz = Q(C, m, hz)
        add(st, "SRA_proper_c%s" % ("0" if cz == 0 else "pos"))


def vec_from_basis(basis, coeffs):
    out = {}
    for c, b in zip(coeffs, basis):
        if c:
            for i, v in b.items():
                out[i] = out.get(i, 0) + c * v
    return {i: v for i, v in out.items() if v}


def process(args):
    k, rec, shuffles = args
    gname = rec["g6"]
    m = int(rec.get("m", rec.get("nu1", rec.get("lam2_ceil"))))
    n, adj = hx.g6(gname)
    C = Cx(n, adj, k)
    st, details = {}, []
    # exact certification lambda_k = lambda_{k-1} = m
    Bk = hx.gram_blocks_dense(C.Fk, C.Fkp1)
    Bkm1 = hx.gram_blocks_dense(C.Fkm1, C.Fk)
    assert hx.lmax_info(Bk, m) == "eq" and hx.lmax_info(Bkm1, m) == "eq", "not an equality graph"
    rnd = random.Random(zlib.crc32(gname.encode()))
    X0 = hx.eigenspace(C.Lk, m)
    dim = len(X0)
    st["dim_witness"] = dim
    wit = []
    seen = set()

    def push(vec, tag):
        key = tuple(sorted(vec.items()))
        neg = tuple(sorted((i, -v) for i, v in vec.items()))
        if vec and key not in seen and neg not in seen:
            seen.add(key)
            wit.append((vec, tag))

    for b in X0:
        push(b, "rref0")
    for s in range(shuffles if dim > 1 else 0):
        for b in hx.eigenspace(C.Lk, m, random.Random(1000 * s + (zlib.crc32(gname.encode()) & 0xffff))):
            push(b, "rref%d" % (s + 1))
    elementary = len(wit)
    push(vec_from_basis(X0, PRIMES[:dim]), "generic")
    for t in range(3 if dim > 1 else 0):
        push(vec_from_basis(X0, [rnd.choice([-2, -1, 0, 0, 1, 2]) for _ in range(dim)]), "rand%d" % t)
    st["witnesses_tested"] = len(wit)
    st["elementary_witnesses"] = elementary
    for vec, tag in wit:
        x = {C.Fk[i]: v for i, v in vec.items()}
        analyse_witness(C, m, x, st, details, gname, tag)
    # Route C / strong Route A on E_m
    E0 = hx.eigenspace(C.Lkm1, m)
    st["dim_Em"] = len(E0)
    evs = []
    eseen = set()
    for s in range(1 + (shuffles if len(E0) > 1 else 0)):
        B = E0 if s == 0 else hx.eigenspace(C.Lkm1, m, random.Random(77 * s + 5))
        for b in B:
            key = tuple(sorted(b.items()))
            if key not in eseen:
                eseen.add(key)
                evs.append(b)
    for b in evs:
        h = {C.Fkm1[i]: v for i, v in b.items()}
        analyse_Em(C, m, h, st, details, gname, "Em-elem")
    for t in range(2 if len(E0) > 1 else 0):
        b = vec_from_basis(E0, [rnd.choice([-1, 0, 1, 2]) for _ in range(len(E0))])
        if b:
            h = {C.Fkm1[i]: v for i, v in b.items()}
            analyse_Em(C, m, h, {}, details, gname, "Em-rand")  # SRA on random combos kept separately
            st2 = {}
            analyse_Em(C, m, h, st2, details, gname, "Em-rand")
            for kk, vv in st2.items():
                if kk.startswith("SRA"):
                    add(st, "rand_" + kk, vv)
    return {"g6": gname, "k": k, "m": m, "stats": st, "details": details}


def main():
    k = int(sys.argv[1])
    path = sys.argv[2]
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    shuffles = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    recs = []
    with open(path) as f:
        for ln in f:
            ln = ln.strip()
            if not ln:
                continue
            d = json.loads(ln)
            if "summary" in d:
                continue
            if d.get("equality") is False:
                continue
            recs.append(d)
    args = [(k, r, shuffles) for r in recs]
    if jobs > 1:
        with Pool(jobs) as pool:
            res = pool.map(process, args, chunksize=4)
    else:
        res = [process(a) for a in args]
    tot = {}
    for r in res:
        for kk, vv in r["stats"].items():
            if kk.startswith("dim_"):
                add(tot, "%s_hist_%d" % (kk, vv))
            else:
                add(tot, kk, vv)
        print(json.dumps(r))
    gl = {"graphs": len(res),
          "graphs_with_JC_minS_FAIL": sum(1 for r in res if r["stats"].get("JC_minS_FAIL")),
          "graphs_with_P1_adjacent_private": sum(1 for r in res if r["stats"].get("P1_adjacent_private")),
          "graphs_with_RZmin_adjacent_private": sum(1 for r in res if r["stats"].get("RZmin_adjacent_private")),
          "graphs_with_OV_fail": sum(1 for r in res if any(kk.startswith("OV_FAIL") for kk in r["stats"])),
          "graphs_with_RA_nonadj_cpos": sum(1 for r in res if r["stats"].get("RA_nonadj_proper_cpos")),
          "graphs_with_RA_adj_cpos": sum(1 for r in res if r["stats"].get("RA_adj_proper_cpos")),
          "graphs_with_SRA_cpos": sum(1 for r in res if r["stats"].get("SRA_proper_cpos"))}
    print(json.dumps({"summary": {"k": k, **gl, "totals": dict(sorted(tot.items()))}}), file=sys.stderr)


if __name__ == "__main__":
    main()
