#!/usr/bin/env python3
"""Deterministic exact counterexample to P1 ("a private z is never adjacent to w"), c2ff205 sec 3.6.

Searches small integer combinations of the exact RREF witness basis of the listed graphs (k=2) for
a witness x, apex w and z in N(w) \\ S_w that is private (z in J_w(rho1) \\ J_w(rho2)), and prints an
exact certificate: x as integer chain on triangles, L2 x = m x, the two faces, and the adjacency.
Usage: python3 p1_counterexample.py
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hx  # noqa: E402
import routes  # noqa: E402

CANDIDATES = [("HCdcrJ~", 5), ("HQhTQj~", 5), ("HQhTQj}", 5), ("HQhTUj}", 5), ("HTm~vvz", 8)]


def search(g, m):
    n, adj = hx.g6(g)
    C = routes.Cx(n, adj, 2)
    X0 = hx.eigenspace(C.Lk, m)
    d = len(X0)
    for coeffs in itertools.product([0, 1, -1, 2], repeat=d):
        if not any(coeffs):
            continue
        b = routes.vec_from_basis(X0, coeffs)
        x = {C.Fk[i]: v for i, v in b.items()}
        for w in range(n):
            h = {f: v for f, v in routes.contraction(C, x, w).items() if v}
            if not h:
                continue
            S, J, const, I0, priv = routes.jstats(C, h)
            for z in hx.verts_of(priv):
                if (adj[w] >> z) & 1:
                    r1 = next(f for f in h if (J[f] >> z) & 1)
                    r2 = next(f for f in h if not (J[f] >> z) & 1)
                    xi = {C.ik[f]: v for f, v in x.items()}
                    Lx = hx.apply(C.Lk, xi)
                    eig = all(m * xi.get(i, 0) == Lx.get(i, 0) for i in set(xi) | set(Lx))
                    return {"g6": g, "m": m, "witness_dim": d, "coeffs_on_rref_basis": list(coeffs),
                            "x": {"-".join(map(str, f)): v for f, v in sorted(x.items())},
                            "L2x_eq_mx": eig, "w": w, "z": z, "z_adjacent_w": True,
                            "z_in_S_w": bool((S >> z) & 1), "S_w": hx.verts_of(S),
                            "rho1": list(r1), "rho1_inside_N(z)": True,
                            "rho2": list(r2), "rho2_missed_by_z": [u for u in r2 if not (adj[z] >> u) & 1],
                            "J_w(rho1)": hx.verts_of(J[r1]), "J_w(rho2)": hx.verts_of(J[r2])}
    return None


if __name__ == "__main__":
    for g, m in CANDIDATES:
        r = search(g, m)
        if r:
            print(json.dumps(r, indent=1))
            break
