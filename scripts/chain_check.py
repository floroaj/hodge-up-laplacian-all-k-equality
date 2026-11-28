#!/usr/bin/env python3
"""Exact (zero-float) verification of every link of the PROOF.md chain on equality graphs.

Computational and formal verification sources -- this script only tests.

For each equality graph (level k, m) and a family of witnesses x (all RREF kernel vectors =
elementary witnesses, under several column orders, plus generic / sparse random combinations):
  L1  U-Restriction Lemma: x^(z) := x restricted to {tau : z in U(tau)} satisfies L_k x^(z) = m x^(z)
      for EVERY vertex z (exact integer check);
  L2  elementary x  =>  U(tau) constant on supp(x), |U| = m, and G[U] has >= k+2 complement
      components (support form), and x is an m-eigenvector of L_k(Cl G[U]) with lambda_max = |U|;
  L3  No-near-miss: for every apex w and z in N(w) \\ S_w, no face of supp(h^w) has exactly one
      vertex outside N(z);
  L4  elementary x  =>  every nonzero h^w is J-constant; with I = J_w: w in I, S_w subset N(I),
      Rayleigh identity <h, L(G[S_w]) h> = (m-|I|)|h|^2, and the GLL_k inequality
      lambda_{k-1}(Cl G[N(I)]) >= m-|I| > 0 certified exactly (Bareiss PSD/nullity);
  L5  every witness tested: G[U(tau)] has >= k+2 complement components for all tau in supp(x).
Usage: python3 chain_check.py K FILE.jsonl [JOBS] [SHUFFLES]
"""
import json
import os
import random
import zlib
import sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hx  # noqa: E402
import routes  # noqa: E402


def U_mask(n, adj, tau):
    out = 0
    ts = set(tau)
    for u in range(n):
        if u in ts or sum(1 for v in tau if not (adj[v] >> u) & 1) <= 1:
            out |= 1 << u
    return out


def eig_k(C, m, y):
    yi = {C.ik[f]: v for f, v in y.items() if v}
    Ly = hx.apply(C.Lk, yi)
    return all(m * yi.get(i, 0) == Ly.get(i, 0) for i in set(yi) | set(Ly))


def add(d, k, v=1):
    d[k] = d.get(k, 0) + v


def lam_info_sub(n, adj, level, mask, t):
    F = hx.cliques(n, adj, level + 1, mask)
    Cf = hx.cliques(n, adj, level + 2, mask)
    Bs = hx.gram_blocks_dense(F, Cf)
    if not Bs:
        return "lt" if t > 0 else "eq"
    return hx.lmax_info(Bs, t)


def process(args):
    k, rec, shuffles = args
    g = rec["g6"]
    m = int(rec.get("m", rec.get("nu1", rec.get("lam2_ceil"))))
    n, adj = hx.g6(g)
    C = routes.Cx(n, adj, k)
    st = {}
    fails = []
    assert hx.lmax_info(hx.gram_blocks_dense(C.Fk, C.Fkp1), m) == "eq"
    assert hx.lmax_info(hx.gram_blocks_dense(C.Fkm1, C.Fk), m) == "eq"
    X0 = hx.eigenspace(C.Lk, m)
    wits, seen = [], set()
    bases = [X0] + ([hx.eigenspace(C.Lk, m, random.Random(97 * s + 13)) for s in range(shuffles)] if len(X0) > 1 else [])
    for B in bases:
        for b in B:
            key = tuple(sorted(b.items()))
            if key not in seen:
                seen.add(key)
                wits.append((b, True))
    if len(X0) > 1:
        rnd = random.Random(zlib.crc32(g.encode()))
        wits.append((routes.vec_from_basis(X0, routes.PRIMES[:len(X0)]), False))
        for _ in range(3):
            b = routes.vec_from_basis(X0, [rnd.choice([-2, -1, 0, 1, 2]) for _ in X0])
            if b:
                wits.append((b, False))
    st["dim"] = len(X0)
    gll_cache = {}
    for b, elem in wits:
        x = {C.Fk[i]: v for i, v in b.items()}
        add(st, "witnesses")
        Us = {tau: U_mask(n, adj, tau) for tau in x}
        # L1
        for z in range(n):
            y = {tau: v for tau, v in x.items() if (Us[tau] >> z) & 1}
            add(st, "L1_tests")
            if y and len(y) < len(x):
                add(st, "L1_proper")
            if y and not eig_k(C, m, y):
                add(st, "L1_FAIL")
                fails.append(("L1", z, elem))
        # L5 support form for every tau
        for tau, Um in Us.items():
            add(st, "L5_faces")
            if bin(Um).count("1") != m:
                add(st, "L5_FAIL_size")
            if len(hx.co_components(n, adj, hx.verts_of(Um))) < k + 2:
                add(st, "L5_FAIL_join")
                fails.append(("L5", tau, elem))
        H = {w: routes.contraction(C, x, w) for w in range(n)}
        # L3 no-near-miss
        for w in range(n):
            h = {f: v for f, v in H[w].items() if v}
            if not h:
                continue
            S = routes.vsupp(C, h)
            for z in hx.verts_of(adj[w] & ~S):
                for f in h:
                    add(st, "L3_tests")
                    if sum(1 for u in f if not (adj[z] >> u) & 1) == 1:
                        add(st, "L3_FAIL")
                        fails.append(("L3", w, z, elem))
        if not elem:
            continue
        add(st, "elementary")
        # L2
        vals = set(Us.values())
        if len(vals) != 1:
            add(st, "L2_FAIL_Uconst")
            fails.append(("L2const", elem))
            continue
        Um = vals.pop()
        Uv = hx.verts_of(Um)
        if len(Uv) != m:
            add(st, "L2_FAIL_size")
        if len(hx.co_components(n, adj, Uv)) < k + 2:
            add(st, "L2_FAIL_join")
        # x is an m-eigenvector of L_k(Cl G[U]) and lambda_k(G[U]) = lambda_{k-1}(G[U]) = |U| = m
        FkU = hx.cliques(n, adj, k + 1, Um)
        Fkp1U = hx.cliques(n, adj, k + 2, Um)
        LU = hx.up_lap(FkU, Fkp1U)
        iU = {f: i for i, f in enumerate(FkU)}
        assert all(f in iU for f in x if x[f])
        xi = {iU[f]: v for f, v in x.items() if v}
        Lx = hx.apply(LU, xi)
        if not all(m * xi.get(i, 0) == Lx.get(i, 0) for i in set(xi) | set(Lx)):
            add(st, "L2_FAIL_GU_eig")
        if lam_info_sub(n, adj, k, Um, m) != "eq" or lam_info_sub(n, adj, k - 1, Um, m) != "eq":
            add(st, "L2_FAIL_GU_a0")
        else:
            add(st, "L2_GU_a0_ok")
        # L4
        for w in range(n):
            h = {f: v for f, v in H[w].items() if v}
            if not h:
                continue
            S, J, const, I0, priv = routes.jstats(C, h)
            add(st, "L4_apices")
            if not const:
                add(st, "L4_FAIL_const")
                fails.append(("L4const", w))
                continue
            I = hx.verts_of(I0)
            if w not in I or (S & ~hx.common_nbhd(n, adj, I)):
                add(st, "L4_FAIL_I")
            # Rayleigh identity on G[S]
            FS = hx.cliques(n, adj, k, S)
            FS1 = hx.cliques(n, adj, k + 1, S)
            LS = hx.up_lap(FS, FS1)
            iS = {f: i for i, f in enumerate(FS)}
            hi = {iS[f]: v for f, v in h.items()}
            if hx.quad(LS, hi) != (m - len(I)) * hx.norm2(hi):
                add(st, "L4_FAIL_rayleigh")
            key = (I0, m - len(I))
            if key not in gll_cache:
                t = m - len(I)
                ok = t > 0 and lam_info_sub(n, adj, k - 1, hx.common_nbhd(n, adj, I), t) in ("gt", "eq")
                gll_cache[key] = ok
            if gll_cache[key]:
                add(st, "L4_GLL_ok")
            else:
                add(st, "L4_FAIL_GLL")
                fails.append(("L4gll", w, I))
    return {"g6": g, "k": k, "m": m, "stats": st, "fails": fails[:10]}


def main():
    k = int(sys.argv[1])
    path = sys.argv[2]
    jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    sh = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    recs = []
    for ln in open(path):
        ln = ln.strip()
        if ln:
            d = json.loads(ln)
            if "summary" not in d and d.get("equality") is not False:
                recs.append(d)
    args = [(k, r, sh) for r in recs]
    if jobs > 1:
        with Pool(jobs) as p:
            res = p.map(process, args, chunksize=4)
    else:
        res = [process(a) for a in args]
    tot = {}
    for r in res:
        for kk, vv in r["stats"].items():
            if kk != "dim":
                add(tot, kk, vv)
        print(json.dumps(r))
    nfail = sum(v for kk, v in tot.items() if "FAIL" in kk)
    print(json.dumps({"summary": {"k": k, "graphs": len(res), "total_failures": nfail,
                                  "graphs_with_failures": sum(1 for r in res if r["fails"]),
                                  "totals": dict(sorted(tot.items()))}}), file=sys.stderr)


if __name__ == "__main__":
    main()
