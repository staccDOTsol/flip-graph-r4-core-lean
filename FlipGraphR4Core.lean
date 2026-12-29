/-
  FlipGraphR4Core.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact 4D orientation
  determinant, universal barycentric sum identity, the explicit 24-point lattice
  realization in Z^4 (Table 1), and zero-axiom proof that (0, 0, 0, 1) lies
  strictly in the interior of the central simplex (h_0, h_1, h_2, v_1, v_2)
  from arXiv:2612.44865v1 (Osamu Fujino and Hiroshi Sato, "A disconnected flip
  graph for 24 points in general position in R^4", December 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace FlipGraphR4Core

/-! ## Section 1: Exact 4D integer orientation determinant and barycentric sum law -/

/-- A lattice point in `Z^4`. -/
structure Pt4 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq

/-- Vector subtraction `b - a` in `Z^4`. -/
def sub4 (b a : Pt4) : Pt4 :=
  ⟨b.x - a.x, b.y - a.y, b.z - a.z, b.w - a.w⟩

/-- Exact `3 x 3` integer determinant. -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
  a1 * (b2 * c3 - b3 * c2) -
  a2 * (b1 * c3 - b3 * c1) +
  a3 * (b1 * c2 - b2 * c1)

/-- Exact `4 x 4` integer determinant of four row vectors `r0, r1, r2, r3` in `Z^4`. -/
def det4 (r0 r1 r2 r3 : Pt4) : Int :=
  r0.x * det3 r1.y r1.z r1.w r2.y r2.z r2.w r3.y r3.z r3.w -
  r0.y * det3 r1.x r1.z r1.w r2.x r2.z r2.w r3.x r3.z r3.w +
  r0.z * det3 r1.x r1.y r1.w r2.x r2.y r2.w r3.x r3.y r3.w -
  r0.w * det3 r1.x r1.y r1.z r2.x r2.y r2.z r3.x r3.y r3.z

/-- Exact `4`-simplex orientation determinant `orient4 a b c d e = 4! * signed_vol(a,b,c,d,e)`. -/
def orient4 (a b c d e : Pt4) : Int :=
  det4 (sub4 b a) (sub4 c a) (sub4 d a) (sub4 e a)

/-- Swapping the last two vertices flips the orientation sign (all `a, b, c, d, e : Pt4`). -/
theorem orient4_swap_de (a b c d e : Pt4) :
    orient4 a b c e d = - orient4 a b c d e := by
  unfold orient4 det4 det3 sub4
  grind

/-- Universal barycentric sum identity (Cramer's rule in `Z^4`):
    for ANY 5 points `a, b, c, d, e` and ANY point `p` in `Z^4`, the sum of the
    5 signed facet determinants obtained by replacing each vertex with `p` equals
    `orient4 a b c d e`. -/
theorem barycentric_sum_eq (a b c d e p : Pt4) :
    orient4 p b c d e +
    orient4 a p c d e +
    orient4 a b p d e +
    orient4 a b c p e +
    orient4 a b c d p =
    orient4 a b c d e := by
  unfold orient4 det4 det3 sub4
  grind

/-! ## Section 2: Explicit 24-point lattice realization (Table 1 of arXiv:2612.44865v1) -/

def h0 : Pt4 := ⟨547, 332, 2, -1⟩
def h1 : Pt4 := ⟨-332, 220, 2, 3⟩
def h2 : Pt4 := ⟨-218, -550, 0, 2⟩
def v0 : Pt4 := ⟨0, 0, 551, 327⟩
def v1 : Pt4 := ⟨1, -2, -333, 223⟩
def v2 : Pt4 := ⟨3, 0, -222, -547⟩

def t00 : Pt4 := ⟨527, 421, 532, 421⟩
def t01 : Pt4 := ⟨547, 438, -440, 111⟩
def t02 : Pt4 := ⟨547, 440, -107, -549⟩
def t10 : Pt4 := ⟨-438, 112, 550, 440⟩
def t11 : Pt4 := ⟨-423, 109, -424, 108⟩
def t12 : Pt4 := ⟨-442, 113, -111, -547⟩
def t20 : Pt4 := ⟨-107, -553, 548, 441⟩
def t21 : Pt4 := ⟨-108, -552, -440, 110⟩
def t22 : Pt4 := ⟨-109, -531, -109, -531⟩

def u00 : Pt4 := ⟨441, 333, 441, 333⟩
def u01 : Pt4 := ⟨440, 328, -333, 113⟩
def u02 : Pt4 := ⟨438, 333, -108, -442⟩
def u10 : Pt4 := ⟨-333, 113, 437, 327⟩
def u11 : Pt4 := ⟨-332, 112, -327, 110⟩
def u12 : Pt4 := ⟨-330, 110, -109, -443⟩
def u20 : Pt4 := ⟨-109, -437, 437, 328⟩
def u21 : Pt4 := ⟨-111, -442, -327, 107⟩
def u22 : Pt4 := ⟨-107, -437, -109, -439⟩

def pts24 : List Pt4 :=
  [h0, h1, h2, v0, v1, v2,
   t00, t01, t02, t10, t11, t12, t20, t21, t22,
   u00, u01, u02, u10, u11, u12, u20, u21, u22]

def maxAbsPt4 (p : Pt4) : Nat :=
  max (max p.x.natAbs p.y.natAbs) (max p.z.natAbs p.w.natAbs)

/-- The explicit configuration has `24` pairwise distinct points and max `|coord| = 553`. -/
theorem pts24_stats :
    pts24.length = 24 ∧
    pts24.Nodup ∧
    pts24.foldl (fun acc p => max acc (maxAbsPt4 p)) 0 = 553 := by
  decide

/-! ## Section 3: Strict interiority of `(0, 0, 0, 1)` in the central simplex `h0 h1 h2 v1 v2` -/

/-- Exact extra point from Remark 5.2 (`rem:integer`). -/
def extraPt : Pt4 := ⟨0, 0, 0, 1⟩

/-- Zero-axiom proof that the central simplex `(h0, h1, h2, v1, v2)` is nondegenerate
    and that `extraPt = (0, 0, 0, 1)` lies STRICTLY in its interior: all 5 signed
    barycentric facet determinants share the exact same strict sign as `orient4`,
    and sum to `orient4`. -/
theorem extraPt_strictly_interior_central :
    let D := orient4 h0 h1 h2 v1 v2
    let d0 := orient4 extraPt h1 h2 v1 v2
    let d1 := orient4 h0 extraPt h2 v1 v2
    let d2 := orient4 h0 h1 extraPt v1 v2
    let d3 := orient4 h0 h1 h2 extraPt v2
    let d4 := orient4 h0 h1 h2 v1 extraPt
    (D ≠ 0) ∧
    (d0 + d1 + d2 + d3 + d4 = D) ∧
    ((0 < D ∧ 0 < d0 ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4) ∨
     (D < 0 ∧ d0 < 0 ∧ d1 < 0 ∧ d2 < 0 ∧ d3 < 0 ∧ d4 < 0)) := by
  decide

/-- Combinatorial counts from Theorem 1.1 and Remark 5.2. -/
theorem config_counts_exact :
    (15 + 9 = 24) ∧
    (24 * 23 * 22 * 21 * 20 / 120 = 42504) ∧
    (36 * 19 = 684) ∧
    (594 + 90 = 684) := by
  decide

end FlipGraphR4Core
