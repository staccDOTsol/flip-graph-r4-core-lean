> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# flip-graph-r4-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the exact 4D orientation determinant, universal barycentric sum identity in `Z^4`, the explicit 24-point lattice realization (Table 1), and zero-axiom proof that `(0, 0, 0, 1)` lies strictly in the interior of the central simplex `(h_0, h_1, h_2, v_1, v_2)` from:

- Osamu Fujino and Hiroshi Sato, *"A disconnected flip graph for $24$ points in general position in $\mathbb R^4$"*, `arXiv:2612.44865v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file uses no imports or external dependencies. It proves the following results with Lean's kernel.

- `det3`, `det4`, `orient4`, antisymmetry (`orient4_swap_de`), and the universal 5-term barycentric Cramer sum identity (`barycentric_sum_eq`) for all points in `Z^4`.
- Explicit 24-point Table 1 lattice realization (`pts24_stats`: `24` pairwise distinct points, max `|coord| = 553`).
- Zero-axiom proof of strict interiority of `extraPt = (0, 0, 0, 1)` in the nondegenerate central simplex `(h0, h1, h2, v1, v2)` (`extraPt_strictly_interior_central`) and exact configuration counts (`config_counts_exact`).
- Sharp bounds on `(orient4 a b c d e).natAbs` for **every ordering** of five distinct members (`pts24_sharp_orientation_bounds`). The minimum is 526,484 on `pts24` and 222,714 after adding `extraPt`. The maximum is 585,866,450,305 in both configurations. Each endpoint is attained, and both positive minima certify general position.

The kernel checks all 42,504 original subsets and the 10,626 new subsets containing `extraPt`. The proof splits the computation by first vertex and raises `maxHeartbeats` locally for `checkedRows`. A permutation argument extends the bounds to arbitrary orderings.

## Finite certificates for the lattice

- `coreK_stats` verifies 36 distinct cells, 19 external points per cell and all 24 vertices covered.
- `pts24_flip_obstruction` supplies exact disjoint intersection witnesses for **all 684 pairs**. The kernel checks 594 circuit partitions and 90 exceptional triangle pairs. `coreK_obstructs_extended` includes the 36 additional queries at `extraPt`.
- `pts24_cells252` verifies 252 distinct nondegenerate cells containing the core. `pts24_facet_certificate` accounts for every incidence, with 606 opposite-side pairs and 48 strictly supporting singletons. The absolute determinant sums over the cells and over boundary cones from `extraPt` both equal **4,360,027,001,882**.
- `pts24_no_strict_lifting` rules out strict lifting inequalities by a positive integer dependence of 20 rows. `pts24_flip_path` proves that every endpoint of an abstract flip path from the 252 cells retains the core, uses all 24 points and has no strict lifting.

The formal path uses explicit face compatibility and circuit exchange hypotheses. The geometric implications from the finite certificates to a face-to-face tiling of the real convex hull, and the paper's disconnectedness theorem, remain outside this file. See [the verification report](NEXT_STEP_RESULT_V2.md) for the precise scope.

## Public theorems and axioms

The [CI contract](ci/contract.json) covers all 223 compiled theorems, including 13 private theorems and 190 generated helpers. These are the 20 public theorems declared in the source.

| Theorem (`FlipGraphR4Core.*`) | Axioms |
| --- | --- |
| `pts24_stats` | none (`0` axioms) |
| `extraPt_strictly_interior_central` | none (`0` axioms) |
| `config_counts_exact` | none (`0` axioms) |
| `Witness.obstructs` | none (`0` axioms) |
| `containsCells_of_subset` | none (`0` axioms) |
| `orient4_swap_de` | `[propext, Classical.choice, Quot.sound]` |
| `barycentric_sum_eq` | `[propext, Classical.choice, Quot.sound]` |
| `pts24_sharp_orientation_bounds` | `[propext, Classical.choice, Quot.sound]` |
| `coreK_stats` | `[propext, Classical.choice, Quot.sound]` |
| `obstructionTable_verified` | `[propext, Classical.choice, Quot.sound]` |
| `pts24_flip_obstruction` | `[propext, Classical.choice, Quot.sound]` |
| `coreK_obstructs_extended` | `[propext, Classical.choice, Quot.sound]` |
| `flipStep_preserves` | `[propext, Classical.choice, Quot.sound]` |
| `flipPath_preserves` | `[propext, Classical.choice, Quot.sound]` |
| `facetStars_perm` | `[propext, Classical.choice]` |
| `pts24_cells252` | `[propext, Classical.choice, Quot.sound]` |
| `pts24_facet_certificate` | `[propext, Classical.choice, Quot.sound]` |
| `liftDual_verified` | `[propext, Classical.choice]` |
| `pts24_no_strict_lifting` | `[propext, Classical.choice, Quot.sound]` |
| `pts24_flip_path` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

From a clean checkout with Lean 4.37.1 on `PATH`, run

```sh
python3 -I -B ci/verify.py
```

The gate checks every file against `SHA256SUMS.txt` before and after a fresh build. It compiles with `-DautoImplicit=false -DwarningAsError=true` and compares the complete theorem inventory and each exact transitive axiom set. Review changes to the source digest in the contract alongside any proof changes.
