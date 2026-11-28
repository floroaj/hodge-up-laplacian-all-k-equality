# Equality for clique-complex up-Laplacians in every dimension

Archived release v1.0.0: [DOI 10.5281/zenodo.24627004](https://doi.org/10.5281/zenodo.24627004).

For a finite graph and k ≥ 1, equality at a positive largest up-Laplacian eigenvalue m holds exactly when an m-vertex induced subgraph is a join of at least k+2 nonempty graphs. The paper also gives a support-local form of the characterization. See the [companion paper for k = 1](https://github.com/floroaj/hodge-up-laplacian-equality).

**Florian Mayer (2026)** · [Paper PDF](paper/hodge_allk_equality.pdf) · [LaTeX source](paper/hodge_allk_equality.tex)

## Verify

The Lean project pins Lean 4.36.0 and Mathlib v4.36.0. The paper describes the scope of the formalization.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean CheckAxioms.lean
lake env lean CheckAuditAxioms.lean
lake env leanchecker --fresh HodgeAllK
```

Run the Python checks from the repository root with Python 3.12.

```sh
python3 -I scripts/independent_audit.py --mode p1 --out "${TMPDIR:-/tmp}/hodge-allk-p1.json"
```

The general census and chain-check modes take graph lists as input. The CI check above is self-contained.

Build the PDF with `tectonic paper/hodge_allk_equality.tex`. The repository is distributed under the [MIT License](LICENSE).
