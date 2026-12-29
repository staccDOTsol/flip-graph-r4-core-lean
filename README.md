> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# flip-graph-r4-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the exact 4D orientation determinant, universal barycentric sum identity in `Z^4`, the explicit 24-point lattice realization (Table 1), and zero-axiom proof that `(0, 0, 0, 1)` lies strictly in the interior of the central simplex `(h_0, h_1, h_2, v_1, v_2)` from:

- Osamu Fujino and Hiroshi Sato, *"A disconnected flip graph for $24$ points in general position in $\mathbb R^4$"*, `arXiv:2612.44865v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the exact 4D determinant algebra, barycentric interiority, and explicit lattice configuration invariants with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- `det3`, `det4`, `orient4`, antisymmetry (`orient4_swap_de`), and the universal 5-term barycentric Cramer sum identity (`barycentric_sum_eq`) for all points in `Z^4`.
- Explicit 24-point Table 1 lattice realization (`pts24_stats`: `24` pairwise distinct points, max `|coord| = 553`).
- Zero-axiom proof of strict interiority of `extraPt = (0, 0, 0, 1)` in the nondegenerate central simplex `(h0, h1, h2, v1, v2)` (`extraPt_strictly_interior_central`) and exact configuration counts (`config_counts_exact`).

It does not formalize the full 42,504-determinant general-position check, the 252-simplex triangulation `T`, or the 684-pair flip-obstruction check.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false FlipGraphR4Core.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`FlipGraphR4Core.*`) | Axioms |
| --- | --- |
| `pts24_stats` | none (`0` axioms) |
| `extraPt_strictly_interior_central` | none (`0` axioms) |
| `config_counts_exact` | none (`0` axioms) |
| `orient4_swap_de` | `[propext, Classical.choice, Quot.sound]` |
| `barycentric_sum_eq` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false FlipGraphR4Core.lean
sha256sum -c SHA256SUMS.txt
```
