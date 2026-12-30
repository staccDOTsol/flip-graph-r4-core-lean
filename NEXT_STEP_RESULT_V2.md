# Flip Graph R4 · Exact certificates on the 24-point lattice

**All 684 pairs have intersection witnesses.** Lean checks each query on the perturbed integer coordinates from the supplied `flip24.tex`. The same proof covers 36 more pairs at `extraPt = (0, 0, 0, 1)`. The file also contains the finite incidence certificate for the 252 cells and a direct 20-term obstruction to strict lifting.

| Kernel-checked result | Declaration in `FlipGraphR4Core` |
| --- | --- |
| 36 distinct five-vertex cells in table order, covering all 24 points, each with 19 outside points | `coreK_stats` |
| 594 circuit partitions + 90 exceptional triangle pairs + 36 additional partitions | `obstructionTable_verified` |
| Intersection criterion for every original pair, and separately for the extension | `pts24_flip_obstruction`, `coreK_obstructs_extended` |
| 252 distinct nondegenerate cells including the whole core, all 24 points used | `pts24_cells252` |
| 606 double incidences with opposite signs, 48 strictly supporting singletons, exactly the first 15 points on the listed boundary | `pts24_facet_certificate` |
| Two absolute determinant sums of **4,360,027,001,882** | `pts24_cells252`, `pts24_facet_certificate` |
| Positive integer dependence of 20 lift rows, all 24 columns zero | `liftDual_verified`, `pts24_no_strict_lifting` |
| Every endpoint retains the core, uses all 24 points and admits no strict lifting, under the stated exchange conditions | `pts24_flip_path` |

## What the pair certificate proves

```lean
theorem pts24_flip_obstruction :
    ∀ S ∈ coreK, ∀ q ∈ pts24, q ∉ S → Obstructs coreK S q
```

For each such pair put `C = q :: S`. The conclusion supplies a core cell `W` with a vertex outside `C`, a proper subset `X` of `C`, and a subset `Y` of `W`. The supports are disjoint and nonempty. The two lists of positive integer weights have equal total mass and equal weighted sums in **each of the four coordinates**. Dividing by the common mass gives a point in both relative interiors. Lean uses this division-free formulation throughout.

The table uses the two 18-element orbits of U and V from the supplied paper. Each row's query list is proved equal, in order, to the extended configuration filtered to remove the cell's vertices. `Witness.Valid` also checks that `q` belongs to `X`, some vertex of `X` lies outside `W`, and the combined supports have no repeats. In the ordinary cases the supports partition `C`. In each exceptional case both supports have length three and `Y` leaves `C`.

For example, take `S = [h0, h1, t10, u00, u02]` and `q = t02`. One of the exceptional witnesses uses `W = [h2, t00, t02, u02, u22]`. Here are the two sides of its exact lattice identity.

```text
3,379,634,730 t02 + 548,209,380 h0 + 9,213,351,870 u00
  = 382,220,370 h2 + 7,938,332,880 t00 + 4,820,642,730 u02
```

Each side has mass 13,141,195,980. The cofactor calculation proposes weights. Lean checks the resulting identities and inclusions directly, so it needs no symmetry of the perturbed coordinates.

## Cells and boundary

`cells252` uses the 15 noncentral orbit representatives with the three diagonal changes for both apices, plus the three central cells. The computed list contains the 36 core cells. Each cell is a five-element sublist of `pts24` and has nonzero determinant.

`facetStars_perm` proves that expanding the grouped tetrahedra and apices gives a permutation of all cell incidences, preserving multiplicities. The face keys are used to sort the data. The certificate compares actual faces, proves distinctness, and accounts for all **1,260 = 2 × 606 + 48** incidences. At each interior face the two apex determinants have negative product. At each singleton every outside vertex lies strictly on the same side as `extraPt`. The boundary cone sum uses `extraPt` as apex. It agrees exactly with the sum over the 252 cells.

## Persistence and the lifting contradiction

`FlipStep` assumes that each endpoint forbids disjoint faces with a common strict convex combination. All changed maximal cells must arise by deleting one vertex from a common six-point set. Every such deletion must occur on at least one side. Maximal cells are compared up to permutation. If a step removed `S`, its witness `W` would have to remain. A deletion containing `X` would then put `X` and `Y` in the same endpoint, contradicting face compatibility. Induction extends this to any finite `FlipPath`.

For a cell with determinant `D` and an outside vertex `q`, the height row has coefficient `|D|` at `q` and `−sign(D) Lᵣ(q)` at each vertex `r`. Here `Lᵣ(q)` replaces that vertex by `q` in the same position. All other coefficients vanish. A fraction-free simplex search produced 20 positive multipliers stored in `liftDual`. Lean verifies each term and cancellation at every lattice point. A positive sum of strictly positive gaps cannot equal zero. The argument works for heights in an ordered integer module, using Lean's built-in `IntModule` and `OrderedAdd` classes.

## Scope

These are finite certificates for the specific lattice and an implication for paths satisfying `FlipStep`. The file does not derive real convex-hull coverage, disjoint interiors or face-to-face compatibility from the incidence data. It does not formalize the full geometric flip graph, construct a second component, or prove the paper's open-neighborhood theorem. A natural next step is to derive `FaceCompatible cells252` from exact separating hyperplanes and then address coverage.

## Verification

The complete file passed Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`, arm64 macOS) with `autoImplicit=false`, exit 0, no errors or warnings. The source contains no imports, added axioms, proof holes or native decision calls. The finite computations use `decide +kernel` with local heartbeat limits. Scratch files stayed below 1 MB of disk. Peak resident memory was 2,041,380,864 bytes.

A separate local integer check reconstructed the orbits and diagonal switches from the TeX tables. It compared all 252 cells, all 720 choices of supporting cell and intersecting vertex sets, and the 24 zero columns of the lifting certificate against the Lean data. Replaying the proofs requires only the Lean source.

Lean source SHA-256 is `ea1df9cba53a4a6927ed26328d4702218f9c269ef91f54eaac63937111da4042`. The root and `repo/` copies of both the source and this report are byte-identical. All changes stayed local.

Run from the workspace root.

```sh
cmp FlipGraphR4Core.lean repo/FlipGraphR4Core.lean
cmp NEXT_STEP_RESULT_V2.md repo/NEXT_STEP_RESULT_V2.md
cd repo
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false FlipGraphR4Core.lean
sha256sum -c SHA256SUMS.txt
git diff --check
```

### Axiom audit

```text
'FlipGraphR4Core.pts24_sharp_orientation_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.coreK_stats' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.obstructionTable_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.pts24_flip_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.coreK_obstructs_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.pts24_cells252' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.pts24_facet_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.liftDual_verified' depends on axioms: [propext, Classical.choice]
'FlipGraphR4Core.pts24_no_strict_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'FlipGraphR4Core.pts24_flip_path' depends on axioms: [propext, Classical.choice, Quot.sound]
```
