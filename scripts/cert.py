#!/usr/bin/env python3
"""Turn a rotation system into a `Cert` for Pumpinglemma/Planar.lean.

Input: for each vertex, its neighbours in cyclic (say counterclockwise)
order. NetworkX's `check_planarity(G)[1].get_data()` returns exactly this
shape, so a planar embedding found there can be certified in Lean.

Darts are numbered per edge in the order edges are first seen: edge k gets
darts 2k (u -> v) and 2k + 1 (v -> u). sigma maps each dart to the next
dart out of the same vertex; alpha swaps the two darts of an edge.

The script re-runs the checker in Python as a sanity check before printing
the Lean term; Lean's `decide` is the real verification.

Usage: python3 scripts/cert.py NAME  (NAME is a key of EXAMPLES below), or
import `to_cert` and pass your own dict.
"""

import sys

EXAMPLES = {
    # K4 with vertex 3 inside the triangle 0, 1, 2.
    "K4": {0: [1, 3, 2], 1: [2, 3, 0], 2: [0, 3, 1], 3: [2, 0, 1]},
    # K5 with vertices 0..3 as K4 above and vertex 4 inside face 0, 1, 3.
    # Not planar, so no rotation system passes; this one is rejected.
    "K5": {0: [1, 4, 3, 2], 1: [2, 3, 4, 0], 2: [0, 3, 1, 4], 3: [2, 0, 4, 1], 4: [0, 1, 3, 2]},
    # The cube graph.
    # The cube: inner square 0..3 and outer square 4..7, counterclockwise.
    "cube": {
        0: [1, 3, 4], 1: [2, 0, 5], 2: [3, 1, 6], 3: [2, 7, 0],
        4: [5, 0, 7], 5: [6, 1, 4], 6: [7, 2, 5], 7: [6, 4, 3],
    },
}


def to_cert(rotation):
    """rotation: dict vertex -> list of neighbours in cyclic order."""
    dart = {}  # (u, v) -> dart index
    for u in sorted(rotation):
        for v in rotation[u]:
            if (u, v) not in dart:
                k = len(dart) // 2
                dart[(u, v)] = 2 * k
                dart[(v, u)] = 2 * k + 1
    n = len(dart)
    sigma = [0] * n
    alpha = [0] * n
    for u, nbrs in rotation.items():
        for i, v in enumerate(nbrs):
            w = nbrs[(i + 1) % len(nbrs)]
            sigma[dart[(u, v)]] = dart[(u, w)]
    for (u, v), d in dart.items():
        alpha[d] = dart[(v, u)]
    return n, sigma, alpha


def orbits(perm):
    seen, count = set(), 0
    for d in range(len(perm)):
        if d in seen:
            continue
        count += 1
        while d not in seen:
            seen.add(d)
            d = perm[d]
    return count


def check(n, sigma, alpha):
    if sorted(sigma) != list(range(n)) or sorted(alpha) != list(range(n)):
        return False
    if any(alpha[alpha[d]] != d or alpha[d] == d for d in range(n)):
        return False
    reached, frontier = {0}, [0]
    while frontier:
        d = frontier.pop()
        for e in (sigma[d], alpha[d], sigma.index(d)):
            if e not in reached:
                reached.add(e)
                frontier.append(e)
    if len(reached) != n:
        return False
    phi = [sigma[alpha[d]] for d in range(n)]
    return orbits(sigma) + orbits(phi) == orbits(alpha) + 2


def lean_term(name, n, sigma, alpha):
    return (f"def {name} : Cert where\n  n := {n}\n"
            f"  σ := {sigma}\n  α := {alpha}")


if __name__ == "__main__":
    name = sys.argv[1] if len(sys.argv) > 1 else "K4"
    n, sigma, alpha = to_cert(EXAMPLES[name])
    print(lean_term(name, n, sigma, alpha))
    print(f"-- python check: {'planar' if check(n, sigma, alpha) else 'REJECTED'}")
