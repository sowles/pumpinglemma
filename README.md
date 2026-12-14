# pumpinglemma

Lean 4 + Mathlib workspace for graph theory, aimed at planar graphs.

## Planarity by certificate (`Pumpinglemma/Planar.lean`)

A planar embedding is certified by a rotation system on darts (half-edges):
`σ` rotates around vertices, `α` pairs the two darts of each edge. The file has

- `Cert` and `check`: raw lists and a `Bool` checker the kernel evaluates
  by `decide`. Linear passes and orbit counts, no search.
- `Map`, `Map.Planar`: the mathematical definitions on `Equiv.Perm (Fin n)`:
  connected, and `V - E + F = 2`.
- `planar_of_check`: a certificate the checker accepts describes a planar
  map. Proved once; depends only on `propext`, `Classical.choice`, `Quot.sound`.

After that, planarity of a concrete graph is one line:

```lean
example : cube.Planar := planar_of_check cube (by decide)
```

`scripts/cert.py` turns a rotation system (vertex → neighbours in cyclic
order, the shape NetworkX's `check_planarity` returns) into a `Cert`.

Not yet done: non-planarity of K5 and K3,3 (the face-degree bound), the
link between `Map` and Mathlib's `SimpleGraph`, and Kuratowski's theorem.

## Build

```bash
lake exe cache get   # once: Mathlib's prebuilt files
lake build
```
