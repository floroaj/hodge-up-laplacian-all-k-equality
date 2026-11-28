# Lean formalization

The main module is `HodgeAllK`. Run these commands from this directory.

```sh
lake exe cache get
lake --wfail build
lake env lean CheckAxioms.lean
lake env lean CheckAuditAxioms.lean
lake env leanchecker --fresh HodgeAllK
```
