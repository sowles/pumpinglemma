# pumpinglemma

Lean 4 + Mathlib workspace for graph theory, aimed at planar graphs.

Layout, split so the mathematics and the verified algorithm can go to
different homes (Mathlib or Tau Ceti for theorems, CSLib for algorithms):

| File | Contents | Depends on |
| --- | --- | --- |
| `Map.lean` | `Map`, `numOrbits`, `Map.Planar`: the definitions | Mathlib |
| `NonPlanar.lean` | face-degree bound, `K5_not_planar`, `K33_not_planar` | `Map` |
| `Planar.lean` | `Cert`, `check`, `planar_of_check`: the certificate checker | `Map` |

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

## Non-planarity (`Pumpinglemma/NonPlanar.lean`)

The face-degree bound: in a simple connected map every face has at least
three darts, so `3 F ≤ 2 E`, and with Euler's formula `E ≤ 3 V - 6`; a
bipartite map has faces of at least four darts and `E ≤ 2 V - 4`. The
counting is an injection from (orbit minima) × `Fin k` into the darts, with
no cycle-type machinery.

- `K5_not_planar`: no simple map with 5 vertices and 20 darts is planar.
- `K33_not_planar`: no simple bipartite map with 6 vertices and 18 darts is
  planar.

Both depend only on `propext`, `Classical.choice`, `Quot.sound`.

Not yet done: the link between `Map` and Mathlib's `SimpleGraph` (so the
theorems can be stated about `completeGraph (Fin 5)` directly), subdivisions,
and Kuratowski's theorem.

## Build

```bash
lake exe cache get   # once: Mathlib's prebuilt files
lake build
```
