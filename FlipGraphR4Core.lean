/-
  FlipGraphR4Core.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact 4D orientation
  determinant, universal barycentric sum identity, the explicit 24-point lattice
  realization in Z^4 (Table 1), and a proof that (0, 0, 0, 1) lies
  strictly in the interior of the central simplex (h_0, h_1, h_2, v_1, v_2)
  from arXiv:2612.44865v1 (Osamu Fujino and Hiroshi Sato, "A disconnected flip
  graph for 24 points in general position in R^4", December 28, 2026).

  Includes sharp absolute determinant bounds for all distinct five-tuples
  in the 24-point configuration and its extension by (0, 0, 0, 1).
  Also checks the 36-cell core, 684 obstruction pairs and 36 more for the
  extra point, the 252-cell incidence and volume certificates, persistence
  under abstract flips and a positive dependence of lifting inequalities.
  No imports. Only the three standard axioms are needed.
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

/-! ## Section 4: Sharp bounds for all five-point subsets, with and without extraPt -/

open List

/-- Visit each possible first vertex together with exactly the suffix after it. -/
private def allHeads (p : Pt4 → List Pt4 → Bool) : List Pt4 → Bool
  | [] => true
  | a :: xs => p a xs && allHeads p xs

private def checkRow (lo hi : Nat) (a : Pt4) (xs : List Pt4) : Bool :=
  allHeads (fun b bs =>
    allHeads (fun c cs =>
      allHeads (fun d ds =>
        ds.all (fun e =>
          let n := (orient4 a b c d e).natAbs
          decide (lo ≤ n ∧ n ≤ hi))) cs) bs) xs

-- Split the kernel computations by first vertex to bound peak memory.
set_option maxHeartbeats 12000000 in
private theorem checkedRows :
    allHeads (checkRow 526_484 585_866_450_305) pts24 = true ∧
    checkRow 222_714 585_866_450_305 extraPt pts24 = true := by
  constructor
  · simp only [pts24, allHeads, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · decide +kernel

private theorem allHeads_sound {p : Pt4 → List Pt4 → Bool} {a : Pt4} {xs ys : List Pt4}
    (ok : allHeads p xs = true) (s : a :: ys <+ xs) :
    ∃ zs, p a zs = true ∧ ys <+ zs := by
  induction xs with
  | nil => cases s
  | cons x xs ih =>
    rw [allHeads, Bool.and_eq_true] at ok
    cases s with
    | cons _ s => exact ih ok.2 s
    | cons_cons _ s => exact ⟨xs, ok.1, s⟩

private theorem checkRow_sound {lo hi : Nat} {a b c d e : Pt4} {xs : List Pt4}
    (ok : checkRow lo hi a xs = true) (s : [b, c, d, e] <+ xs) :
    lo ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ hi := by
  unfold checkRow at ok
  obtain ⟨_, hb, sb⟩ := allHeads_sound ok s
  obtain ⟨_, hc, sc⟩ := allHeads_sound hb sb
  obtain ⟨_, hd, sd⟩ := allHeads_sound hc sc
  exact of_decide_eq_true (all_eq_true.mp hd e (mem_of_cons_sublist sd))

/-- Only lists of length five impose a constraint. -/
private def bound5 (lo hi : Nat) : List Pt4 → Prop
  | [a, b, c, d, e] => lo ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ hi
  | _ => True

private theorem bound5_perm (lo hi : Nat) {us vs : List Pt4} (h : us ~ vs)
    (pre : List Pt4) : bound5 lo hi (pre ++ us) ↔ bound5 lo hi (pre ++ vs) := by
  induction h generalizing pre with
  | nil => rfl
  | cons x _ ih => simpa using ih (pre ++ [x])
  | trans _ _ ih₁ ih₂ => exact (ih₁ pre).trans (ih₂ pre)
  | swap x y rest =>
    have swap (u v : Int) (eq : u = -v) :
        (lo ≤ u.natAbs ∧ u.natAbs ≤ hi) ↔ (lo ≤ v.natAbs ∧ v.natAbs ≤ hi) := by
      rw [eq, Int.natAbs_neg]
    -- Only four adjacent swaps fit in a five-vertex list.
    rcases pre with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ <;> try rfl
    all_goals
      rcases rest with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try rfl
    all_goals
      apply swap
      first | exact orient4_swap_de _ _ _ _ _
            | unfold orient4 det4 det3 sub4; grind

-- Filtering a duplicate-free configuration puts any five distinct members in table order.
private theorem bound_of_sublist {xs : List Pt4} {lo hi : Nat} (hx : xs.Nodup)
    (h : ∀ a b c d e, [a, b, c, d, e] <+ xs →
      lo ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ hi)
    (a b c d e : Pt4) (sub : [a, b, c, d, e] ⊆ xs) (nd : [a, b, c, d, e].Nodup) :
    lo ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ hi := by
  let ys := xs.filter (fun p => decide (p ∈ [a, b, c, d, e]))
  have hs : ys <+ xs := filter_sublist
  have hp : [a, b, c, d, e] ~ ys := by
    apply (perm_ext_iff_of_nodup nd (hx.sublist hs)).2
    intro p
    simp only [ys, mem_filter, decide_eq_true_eq]
    exact ⟨fun hm => ⟨sub hm, hm⟩, And.right⟩
  apply (bound5_perm lo hi hp []).mpr
  suffices hall : ∀ zs, zs <+ xs → bound5 lo hi zs from hall ys hs
  intro zs hz
  unfold bound5
  split
  · exact h _ _ _ _ _ hz
  · trivial

/-- All ordered choices of five distinct vertices have absolute determinant in
    the indicated interval. Both endpoints occur on actual five-point sublists. -/
def SharpOrientBounds (xs : List Pt4) (lo hi : Nat) : Prop :=
  xs.Nodup ∧
  (∀ a b c d e : Pt4, [a, b, c, d, e] ⊆ xs → [a, b, c, d, e].Nodup →
    lo ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ hi) ∧
  (∃ a b c d e, [a, b, c, d, e] <+ xs ∧ (orient4 a b c d e).natAbs = lo) ∧
  (∃ a b c d e, [a, b, c, d, e] <+ xs ∧ (orient4 a b c d e).natAbs = hi)

/-- Quantitative general position for Table 1 and its one-point extension.
    There are 42,504 original subsets and 10,626 more containing extraPt. -/
theorem pts24_sharp_orientation_bounds :
    SharpOrientBounds pts24 526_484 585_866_450_305 ∧
    SharpOrientBounds (extraPt :: pts24) 222_714 585_866_450_305 := by
  have orig (a b c d e : Pt4) (s : [a, b, c, d, e] <+ pts24) :
      526_484 ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ 585_866_450_305 := by
    obtain ⟨_, ha, sa⟩ := allHeads_sound checkedRows.1 s
    exact checkRow_sound ha sa
  have ext (a b c d e : Pt4) (s : [a, b, c, d, e] <+ extraPt :: pts24) :
      222_714 ≤ (orient4 a b c d e).natAbs ∧ (orient4 a b c d e).natAbs ≤ 585_866_450_305 := by
    cases s with
    | cons _ s =>
      obtain ⟨hl, hu⟩ := orig a b c d e s
      exact ⟨Nat.le_trans (by decide : 222_714 ≤ 526_484) hl, hu⟩
    | cons_cons _ s => exact checkRow_sound checkedRows.2 s
  have nd : (extraPt :: pts24).Nodup := nodup_cons.mpr ⟨by decide, pts24_stats.2.1⟩
  exact ⟨⟨pts24_stats.2.1, bound_of_sublist pts24_stats.2.1 orig,
          ⟨t22, u01, u02, u21, u22, by decide⟩,
          ⟨t01, t02, t10, t12, t20, by decide⟩⟩,
         ⟨nd, bound_of_sublist nd ext,
          ⟨extraPt, t02, t10, u02, u10, by decide⟩,
          ⟨t01, t02, t10, t12, t20, by decide⟩⟩⟩

/-! ## Section 5: The 36 cells of K and exact intersection witnesses -/

/-- The U orbit, then the V orbit, each in the order ρⁱ σʲ τᵏ with k, i, j
    varying from slowest to fastest. Cells are in Table 1 order internally. -/
def coreK : List (List Pt4) :=
  [[h0, h1, t10, u00, u02],
   [h0, h1, t11, u00, u01],
   [h0, h1, t12, u01, u02],
   [h1, h2, t20, u10, u12],
   [h1, h2, t21, u10, u11],
   [h1, h2, t22, u11, u12],
   [h0, h2, t00, u20, u22],
   [h0, h2, t01, u20, u21],
   [h0, h2, t02, u21, u22],
   [v0, v1, t01, u00, u20],
   [v1, v2, t02, u01, u21],
   [v0, v2, t00, u02, u22],
   [v0, v1, t11, u00, u10],
   [v1, v2, t12, u01, u11],
   [v0, v2, t10, u02, u12],
   [v0, v1, t21, u10, u20],
   [v1, v2, t22, u11, u21],
   [v0, v2, t20, u12, u22],
   [h0, t10, t11, u00, u10],
   [h0, t11, t12, u01, u11],
   [h0, t10, t12, u02, u12],
   [h1, t20, t21, u10, u20],
   [h1, t21, t22, u11, u21],
   [h1, t20, t22, u12, u22],
   [h2, t00, t01, u00, u20],
   [h2, t01, t02, u01, u21],
   [h2, t00, t02, u02, u22],
   [v0, t01, t11, u00, u01],
   [v1, t02, t12, u01, u02],
   [v2, t00, t10, u00, u02],
   [v0, t11, t21, u10, u11],
   [v1, t12, t22, u11, u12],
   [v2, t10, t20, u10, u12],
   [v0, t01, t21, u20, u21],
   [v1, t02, t22, u21, u22],
   [v2, t00, t20, u20, u22]]

/-- Canonical order prevents two reorderings of the same cell counting twice. -/
theorem coreK_stats :
    coreK.length = 36 ∧ coreK.Nodup ∧
    (∀ S ∈ coreK, S <+ pts24 ∧ S.length = 5 ∧
      (pts24.filter (fun q => decide (q ∉ S))).length = 19) ∧
    (∀ p ∈ pts24, ∃ S ∈ coreK, p ∈ S) := by
  decide +kernel

/-- Positive integral weights specify a point in the relative interior after
    division by their total mass. The first moment in each coordinate is exact. -/
abbrev Weights := List (Pt4 × Nat)

def moment (x : Pt4 → Int) (a : Weights) : Int :=
  (a.map (fun t => (t.2 : Int) * x t.1)).sum

def Balanced (a b : Weights) : Prop :=
  a ≠ [] ∧ b ≠ [] ∧
  (∀ t ∈ a, 0 < t.2) ∧ (∀ t ∈ b, 0 < t.2) ∧
  (a.map Prod.snd).sum = (b.map Prod.snd).sum ∧
  moment Pt4.x a = moment Pt4.x b ∧ moment Pt4.y a = moment Pt4.y b ∧
  moment Pt4.z a = moment Pt4.z b ∧ moment Pt4.w a = moment Pt4.w b

instance (a b : Weights) : Decidable (Balanced a b) := by
  unfold Balanced
  infer_instance

/-- Division-free witness to a common strict convex combination. -/
def StrictMeet (X Y : List Pt4) : Prop :=
  ∃ a b : Weights, a.map Prod.fst = X ∧ b.map Prod.fst = Y ∧ Balanced a b

/-- Intersection hypothesis of the paper's flip criterion, on actual points. -/
def Obstructs (K : List (List Pt4)) (S : List Pt4) (q : Pt4) : Prop :=
  ∃ W ∈ K, ¬ W ⊆ q :: S ∧ ∃ X Y : List Pt4,
    X ⊆ q :: S ∧ ¬ (q :: S) ⊆ X ∧ Y ⊆ W ∧ (∀ p ∈ X, p ∉ Y) ∧ StrictMeet X Y

/-- A checkable witness. The flag distinguishes the exceptional triangles
    from the partitions of the circuit q :: S. -/
structure Witness where
  q : Pt4
  W : List Pt4
  left : Weights
  right : Weights
  triangle : Bool

def Witness.Valid (S : List Pt4) (w : Witness) : Prop :=
  let X := w.left.map Prod.fst
  let Y := w.right.map Prod.fst
  let C := w.q :: S
  w.W ∈ coreK ∧ ¬ w.W ⊆ C ∧ X ⊆ C ∧ ¬ C ⊆ X ∧ Y ⊆ w.W ∧
  (∀ p ∈ X, p ∉ Y) ∧ Balanced w.left w.right ∧
  w.q ∈ X ∧ ¬ X ⊆ w.W ∧ (X ++ Y).Nodup ∧
  (if w.triangle then X.length = 3 ∧ Y.length = 3 ∧ ¬ Y ⊆ C ∧ w.q ≠ extraPt
   else Y ⊆ C ∧ C ⊆ X ++ Y)

instance (S : List Pt4) (w : Witness) : Decidable (w.Valid S) := by
  unfold Witness.Valid
  dsimp only
  infer_instance

theorem Witness.obstructs {S : List Pt4} {w : Witness} (h : w.Valid S) :
    Obstructs coreK S w.q :=
  ⟨w.W, h.1, h.2.1, _, _, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    w.left, w.right, rfl, rfl, h.2.2.2.2.2.2.1⟩

-- Generate candidate weights from the six signed maximal minors, taking the
-- side of q first. Validity checks the actual sums, independently of this recipe.
private def cofactors (q : Pt4) : List Pt4 → List (Pt4 × Int)
  | [a,b,c,d,e] =>
    [(q, orient4 a b c d e), (a, -orient4 q b c d e), (b, -orient4 a q c d e),
     (c, -orient4 a b q d e), (d, -orient4 a b c q e), (e, -orient4 a b c d q)]
  | _ => []

private def cell (i : Fin 36) : List Pt4 :=
  coreK.get ⟨i.val, i.isLt⟩

private def witness (q : Pt4) (j : Fin 36) (five : List Pt4) (tri : Bool) : Witness :=
  let z := cofactors q five
  let side := decide ((z.headD (q, 0)).2 < 0)
  let part := fun s => (z.filter fun t => decide (t.2 < 0) == s).map fun t => (t.1, t.2.natAbs)
  ⟨q, cell j, part side, part (!side), tri⟩

/-- A row is indexed by S. For the two star cases select W by membership
    in the first group. Exceptions give q, the index of W, and the other
    five vertices of the intersecting triangles. -/
private def row (i : Fin 36) (group : List Pt4) (a b : Fin 36)
    (exceptions : List (Pt4 × Fin 36 × List Pt4)) : List Pt4 × List Witness :=
  let S := cell i
  let outside := (extraPt :: pts24).filter fun q => decide (q ∉ S)
  (S, outside.map fun q =>
    match exceptions.find? (fun t => decide (t.1 = q)) with
    | some (_, j, five) => witness q j five true
    | none => witness q (if q ∈ group then a else b) S false)

/-- Translates of the two witness tables on the perturbed lattice, including
    one additional point per row. Indices into coreK start at zero. -/
def obstructionTable : List (List Pt4 × List Witness) :=
  [row 0 [t00, t01, u01] 1 20
     [(t02, 26, [h0, u00, h2, t00, u02]),
      (u11, 18, [h1, t10, h0, t11, u10]),
      (t11, 19, [h0, u02, t12, u01, u11])],
   row 1 [t01, t02, u02] 2 18
     [(t00, 24, [h0, u01, h2, t01, u00]),
      (u12, 19, [h1, t11, h0, t12, u11]),
      (t12, 20, [h0, u00, t10, u02, u12])],
   row 2 [t02, t00, u00] 0 19
     [(t01, 25, [h0, u02, h2, t02, u01]),
      (u10, 20, [h1, t12, h0, t10, u12]),
      (t10, 18, [h0, u01, t11, u00, u10])],
   row 3 [t10, t11, u11] 4 23
     [(t12, 20, [h1, u10, h0, t10, u12]),
      (u21, 21, [h2, t20, h1, t21, u20]),
      (t21, 22, [h1, u12, t22, u11, u21])],
   row 4 [t11, t12, u12] 5 21
     [(t10, 18, [h1, u11, h0, t11, u10]),
      (u22, 22, [h2, t21, h1, t22, u21]),
      (t22, 23, [h1, u10, t20, u12, u22])],
   row 5 [t12, t10, u10] 3 22
     [(t11, 19, [h1, u12, h0, t12, u11]),
      (u20, 23, [h2, t22, h1, t20, u22]),
      (t20, 21, [h1, u11, t21, u10, u20])],
   row 6 [t20, t21, u21] 7 26
     [(t22, 23, [h2, u20, h1, t20, u22]),
      (u01, 24, [h0, t00, h2, t01, u00]),
      (t01, 25, [h2, u22, t02, u21, u01])],
   row 7 [t21, t22, u22] 8 24
     [(t20, 21, [h2, u21, h1, t21, u20]),
      (u02, 25, [h0, t01, h2, t02, u01]),
      (t02, 26, [h2, u20, t00, u22, u02])],
   row 8 [t22, t20, u20] 6 25
     [(t21, 22, [h2, u22, h1, t22, u21]),
      (u00, 26, [h0, t02, h2, t00, u02]),
      (t00, 24, [h2, u21, t01, u20, u00])],
   row 9 [t00, t10, u10] 12 33
     [(t20, 35, [v0, u00, v2, t00, u20]),
      (u11, 27, [v1, t01, v0, t11, u01]),
      (t11, 30, [v0, u20, t21, u10, u11])],
   row 10 [t01, t11, u11] 13 34
     [(t21, 33, [v1, u01, v0, t01, u21]),
      (u12, 28, [v2, t02, v1, t12, u02]),
      (t12, 31, [v1, u21, t22, u11, u12])],
   row 11 [t02, t12, u12] 14 35
     [(t22, 34, [v2, u02, v1, t02, u22]),
      (u10, 29, [v0, t00, v2, t10, u00]),
      (t10, 32, [v2, u22, t20, u12, u10])],
   row 12 [t10, t20, u20] 15 27
     [(t00, 29, [v0, u10, v2, t10, u00]),
      (u21, 30, [v1, t11, v0, t21, u11]),
      (t21, 33, [v0, u00, t01, u20, u21])],
   row 13 [t11, t21, u21] 16 28
     [(t01, 27, [v1, u11, v0, t11, u01]),
      (u22, 31, [v2, t12, v1, t22, u12]),
      (t22, 34, [v1, u01, t02, u21, u22])],
   row 14 [t12, t22, u22] 17 29
     [(t02, 28, [v2, u12, v1, t12, u02]),
      (u20, 32, [v0, t10, v2, t20, u10]),
      (t20, 35, [v2, u02, t00, u22, u20])],
   row 15 [t20, t00, u00] 9 30
     [(t10, 32, [v0, u20, v2, t20, u10]),
      (u01, 33, [v1, t21, v0, t01, u21]),
      (t01, 27, [v0, u10, t11, u00, u01])],
   row 16 [t21, t01, u01] 10 31
     [(t11, 30, [v1, u21, v0, t21, u11]),
      (u02, 34, [v2, t22, v1, t02, u22]),
      (t02, 28, [v1, u11, t12, u01, u02])],
   row 17 [t22, t02, u02] 11 32
     [(t12, 31, [v2, u22, v1, t22, u12]),
      (u00, 35, [v0, t20, v2, t00, u20]),
      (t00, 29, [v2, u12, t10, u02, u00])],
   row 18 [h1, t00, t02, t12, u02, u12] 0 12
     [(v2, 28, [h0, t11, v1, t02, t12]),
      (t01, 2, [h0, t11, h1, t12, u01])],
   row 19 [h1, t01, t00, t10, u00, u10] 1 13
     [(v0, 29, [h0, t12, v2, t00, t10]),
      (t02, 0, [h0, t12, h1, t10, u02])],
   row 20 [h1, t02, t01, t11, u01, u11] 2 14
     [(v1, 27, [h0, t10, v0, t01, t11]),
      (t00, 1, [h0, t10, h1, t11, u00])],
   row 21 [h2, t10, t12, t22, u12, u22] 3 15
     [(v2, 31, [h1, t21, v1, t12, t22]),
      (t11, 5, [h1, t21, h2, t22, u11])],
   row 22 [h2, t11, t10, t20, u10, u20] 4 16
     [(v0, 32, [h1, t22, v2, t10, t20]),
      (t12, 3, [h1, t22, h2, t20, u12])],
   row 23 [h2, t12, t11, t21, u11, u21] 5 17
     [(v1, 30, [h1, t20, v0, t11, t21]),
      (t10, 4, [h1, t20, h2, t21, u10])],
   row 24 [h0, t20, t22, t02, u22, u02] 6 9
     [(v2, 34, [h2, t01, v1, t22, t02]),
      (t21, 8, [h2, t01, h0, t02, u21])],
   row 25 [h0, t21, t20, t00, u20, u00] 7 10
     [(v0, 35, [h2, t02, v2, t20, t00]),
      (t22, 6, [h2, t02, h0, t00, u22])],
   row 26 [h0, t22, t21, t01, u21, u01] 8 11
     [(v1, 33, [h2, t00, v0, t21, t01]),
      (t20, 7, [h2, t00, h0, t01, u20])],
   row 27 [v1, t00, t20, t21, u20, u21] 9 1
     [(h2, 21, [v0, t11, h1, t20, t21]),
      (t10, 15, [v0, t11, v1, t21, u10])],
   row 28 [v2, t01, t21, t22, u21, u22] 10 2
     [(h2, 22, [v1, t12, h1, t21, t22]),
      (t11, 16, [v1, t12, v2, t22, u11])],
   row 29 [v0, t02, t22, t20, u22, u20] 11 0
     [(h2, 23, [v2, t10, h1, t22, t20]),
      (t12, 17, [v2, t10, v0, t20, u12])],
   row 30 [v1, t10, t00, t01, u00, u01] 12 4
     [(h0, 24, [v0, t21, h2, t00, t01]),
      (t20, 9, [v0, t21, v1, t01, u20])],
   row 31 [v2, t11, t01, t02, u01, u02] 13 5
     [(h0, 25, [v1, t22, h2, t01, t02]),
      (t21, 10, [v1, t22, v2, t02, u21])],
   row 32 [v0, t12, t02, t00, u02, u00] 14 3
     [(h0, 26, [v2, t20, h2, t02, t00]),
      (t22, 11, [v2, t20, v0, t00, u22])],
   row 33 [v1, t20, t10, t11, u10, u11] 15 7
     [(h1, 18, [v0, t01, h0, t10, t11]),
      (t00, 12, [v0, t01, v1, t11, u00])],
   row 34 [v2, t21, t11, t12, u11, u12] 16 8
     [(h1, 19, [v1, t02, h0, t11, t12]),
      (t01, 13, [v1, t02, v2, t12, u01])],
   row 35 [v0, t22, t12, t10, u12, u10] 17 6
     [(h1, 20, [v2, t00, h0, t12, t10]),
      (t02, 14, [v2, t00, v0, t10, u02])]]

/-- The complete census, with ordinary star partitions, exceptional triangle
    pairs and the additional point counted separately. -/
def witnessCounts (table : List (List Pt4 × List Witness)) : Nat × Nat × Nat :=
  let count := fun p => (table.map fun r => (r.2.filter p).length).sum
  (count (fun w => !w.triangle && decide (w.q ≠ extraPt)),
   count (fun w => w.triangle), count (fun w => decide (w.q = extraPt)))

/-- Equality of the row and query lists checks coverage in order. In
    particular no repeated successful witness can replace a missing query. -/
def RowValid (r : List Pt4 × List Witness) : Prop :=
  r.2.map Witness.q = (extraPt :: pts24).filter (fun q => decide (q ∉ r.1)) ∧
  ∀ w ∈ r.2, w.Valid r.1

instance (r : List Pt4 × List Witness) : Decidable (RowValid r) := by
  unfold RowValid
  infer_instance

set_option maxHeartbeats 4000000 in
theorem obstructionTable_verified :
    obstructionTable.map Prod.fst = coreK ∧
    witnessCounts obstructionTable = (594, 90, 36) ∧
    ∀ r ∈ obstructionTable, RowValid r := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [obstructionTable, forall_mem_cons, not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- Every cell and every external vertex, including the extra lattice point. -/
theorem coreK_obstructs_extended (S : List Pt4) (hs : S ∈ coreK)
    (q : Pt4) (hq : q ∈ extraPt :: pts24) (out : q ∉ S) : Obstructs coreK S q := by
  obtain ⟨cells, _, ok⟩ := obstructionTable_verified
  rw [← cells] at hs
  obtain ⟨r, hr, rfl⟩ := mem_map.mp hs
  obtain ⟨queries, valid⟩ := ok r hr
  have m : q ∈ r.2.map Witness.q := by
    rw [queries]
    exact mem_filter.mpr ⟨hq, decide_eq_true out⟩
  obtain ⟨w, hw, rfl⟩ := mem_map.mp m
  exact Witness.obstructs (valid w hw)

/-- The 36 × 19 intersection criterion on Table 1, with no symmetry assumption. -/
theorem pts24_flip_obstruction :
    ∀ S ∈ coreK, ∀ q ∈ pts24, q ∉ S → Obstructs coreK S q :=
  fun S hs q hq => coreK_obstructs_extended S hs q (mem_cons_of_mem _ hq)

/-! ## Persistence under circuit exchanges -/

/-- Maximal cells are identified up to vertex order. -/
def HasCell (T : List (List Pt4)) (S : List Pt4) : Prop :=
  ∃ A ∈ T, S ~ A

def ContainsCells (T K : List (List Pt4)) : Prop :=
  ∀ S ∈ K, HasCell T S

theorem containsCells_of_subset {T K : List (List Pt4)} (h : K ⊆ T) :
    ContainsCells T K :=
  fun S hS => ⟨S, h hS, Perm.refl _⟩

/-- The disjoint-face condition used from a geometric triangulation. -/
def FaceCompatible (T : List (List Pt4)) : Prop :=
  ∀ A B, HasCell T A → HasCell T B →
    ∀ X Y : List Pt4, X ⊆ A → Y ⊆ B → (∀ x ∈ X, x ∉ Y) → ¬ StrictMeet X Y

/-- Every cell lost going from T to T' is a one-vertex deletion of C. -/
def ChangesOn (C : List Pt4) (T T' : List (List Pt4)) : Prop :=
  ∀ S, HasCell T S → ¬ HasCell T' S → ∃ q ∈ C, C ~ q :: S

/-- Necessary conditions for a 4D general-position flip. A six-point circuit
    accounts for all changes, and each deletion occurs on at least one side.
    The argument works even without specifying which sign class is removed. -/
def FlipStep (P : List Pt4) (T T' : List (List Pt4)) : Prop :=
  FaceCompatible T ∧ FaceCompatible T' ∧
  ∃ C : List Pt4, C ⊆ P ∧ C.length = 6 ∧ C.Nodup ∧
    ChangesOn C T T' ∧ ChangesOn C T' T ∧
    ∀ p ∈ C, HasCell T (C.erase p) ∨ HasCell T' (C.erase p)

theorem flipStep_preserves {P : List Pt4} {K T T' : List (List Pt4)}
    (h : ∀ S ∈ K, ∀ q ∈ P, q ∉ S → Obstructs K S q)
    (start : ContainsCells T K) (step : FlipStep P T T') : ContainsCells T' K := by
  obtain ⟨before, after, C, sub, _, nd, lost, _, cover⟩ := step
  intro S hS
  apply Classical.byContradiction
  intro gone
  obtain ⟨q, hq, perm⟩ := lost S (start S hS) gone
  obtain ⟨W, hW, outside, X, Y, hx, proper, hy, disj, meet⟩ :=
    h S hS q (sub hq) (nodup_cons.mp (perm.nodup nd)).1
  have stays : HasCell T' W := by
    apply Classical.byContradiction
    intro hw
    obtain ⟨r, _, hr⟩ := lost W (start W hW) hw
    exact outside (fun ⦃_⦄ m => perm.subset (hr.symm.subset (mem_cons_of_mem r m)))
  -- A point omitted by X gives a deletion containing X on one side of the flip.
  apply proper
  intro p hp
  apply Classical.byContradiction
  intro absent
  have face : X ⊆ C.erase p := by
    intro x m
    have ne : x ≠ p := fun e => absent (e ▸ m)
    exact (mem_erase_of_ne ne).2 (perm.symm.subset (hx m))
  cases cover p (perm.symm.subset hp) with
  | inl cell => exact before _ _ cell (start W hW) X Y face hy disj meet
  | inr cell => exact after _ _ cell stays X Y face hy disj meet

/-- Reflexive transitive closure by appending one exchange at a time. -/
inductive FlipPath (P : List Pt4) (T : List (List Pt4)) : List (List Pt4) → Prop where
  | refl : FlipPath P T T
  | step {U V} : FlipPath P T U → FlipStep P U V → FlipPath P T V

theorem flipPath_preserves {P : List Pt4} {K T T' : List (List Pt4)}
    (h : ∀ S ∈ K, ∀ q ∈ P, q ∉ S → Obstructs K S q)
    (start : ContainsCells T K) (path : FlipPath P T T') : ContainsCells T' K := by
  induction path with
  | refl => exact start
  | step _ next ih => exact flipStep_preserves h ih next

/-! ## Incidences and normalized volumes of the 252 maximal cells -/

/-- Table 1 order within each cell. Expand the 15 noncentral orbits,
    switch AD to BC at i = j for both apices, then include the three central cells. -/
def cells252 : List (List Pt4) :=
  [[h0, h1, h2, v0, v1], [h0, h1, h2, v0, v2], [h0, h1, h2, v1, v2],
   [h0, h1, v0, v1, u11], [h0, h1, v0, v2, u10], [h0, h1, v0, u10, u11],
   [h0, h1, v1, v2, u12], [h0, h1, v1, u11, u12], [h0, h1, v2, u10, u12],
   [h0, h1, t00, t01, t02], [h0, h1, t00, t01, u00], [h0, h1, t00, t02, u02],
   [h0, h1, t00, u00, u02], [h0, h1, t01, t02, u01], [h0, h1, t01, u00, u01],
   [h0, h1, t02, u01, u02], [h0, h1, t10, t11, u00], [h0, h1, t10, t11, u10],
   [h0, h1, t10, t12, u02], [h0, h1, t10, t12, u12], [h0, h1, t10, u00, u02],
   [h0, h1, t10, u10, u12], [h0, h1, t11, t12, u01], [h0, h1, t11, t12, u11],
   [h0, h1, t11, u00, u01], [h0, h1, t11, u10, u11], [h0, h1, t12, u01, u02],
   [h0, h1, t12, u11, u12], [h0, h2, v0, v1, u01], [h0, h2, v0, v2, u00],
   [h0, h2, v0, u00, u01], [h0, h2, v1, v2, u02], [h0, h2, v1, u01, u02],
   [h0, h2, v2, u00, u02], [h0, h2, t00, t01, u00], [h0, h2, t00, t01, u20],
   [h0, h2, t00, t02, u02], [h0, h2, t00, t02, u22], [h0, h2, t00, u00, u02],
   [h0, h2, t00, u20, u22], [h0, h2, t01, t02, u01], [h0, h2, t01, t02, u21],
   [h0, h2, t01, u00, u01], [h0, h2, t01, u20, u21], [h0, h2, t02, u01, u02],
   [h0, h2, t02, u21, u22], [h0, h2, t20, t21, t22], [h0, h2, t20, t21, u20],
   [h0, h2, t20, t22, u22], [h0, h2, t20, u20, u22], [h0, h2, t21, t22, u21],
   [h0, h2, t21, u20, u21], [h0, h2, t22, u21, u22], [h0, v0, v1, u01, u11],
   [h0, v0, v2, u00, u10], [h0, v0, t11, u00, u01], [h0, v0, t11, u00, u10],
   [h0, v0, t11, u01, u11], [h0, v0, t11, u10, u11], [h0, v1, v2, u02, u12],
   [h0, v1, t12, u01, u02], [h0, v1, t12, u01, u11], [h0, v1, t12, u02, u12],
   [h0, v1, t12, u11, u12], [h0, v2, t10, u00, u02], [h0, v2, t10, u00, u10],
   [h0, v2, t10, u02, u12], [h0, v2, t10, u10, u12], [h0, t00, t01, t20, u20],
   [h0, t00, t02, t20, u22], [h0, t00, t20, u20, u22], [h0, t01, t02, t21, u21],
   [h0, t01, t20, t21, u20], [h0, t01, t21, u20, u21], [h0, t02, t20, t22, u22],
   [h0, t02, t21, t22, u21], [h0, t02, t22, u21, u22], [h0, t10, t11, u00, u10],
   [h0, t10, t12, u02, u12], [h0, t11, t12, u01, u11], [h1, h2, v0, v1, u21],
   [h1, h2, v0, v2, u20], [h1, h2, v0, u20, u21], [h1, h2, v1, v2, u22],
   [h1, h2, v1, u21, u22], [h1, h2, v2, u20, u22], [h1, h2, t10, t11, t12],
   [h1, h2, t10, t11, u10], [h1, h2, t10, t12, u12], [h1, h2, t10, u10, u12],
   [h1, h2, t11, t12, u11], [h1, h2, t11, u10, u11], [h1, h2, t12, u11, u12],
   [h1, h2, t20, t21, u10], [h1, h2, t20, t21, u20], [h1, h2, t20, t22, u12],
   [h1, h2, t20, t22, u22], [h1, h2, t20, u10, u12], [h1, h2, t20, u20, u22],
   [h1, h2, t21, t22, u11], [h1, h2, t21, t22, u21], [h1, h2, t21, u10, u11],
   [h1, h2, t21, u20, u21], [h1, h2, t22, u11, u12], [h1, h2, t22, u21, u22],
   [h1, v0, v1, u11, u21], [h1, v0, v2, u10, u20], [h1, v0, t21, u10, u11],
   [h1, v0, t21, u10, u20], [h1, v0, t21, u11, u21], [h1, v0, t21, u20, u21],
   [h1, v1, v2, u12, u22], [h1, v1, t22, u11, u12], [h1, v1, t22, u11, u21],
   [h1, v1, t22, u12, u22], [h1, v1, t22, u21, u22], [h1, v2, t20, u10, u12],
   [h1, v2, t20, u10, u20], [h1, v2, t20, u12, u22], [h1, v2, t20, u20, u22],
   [h1, t00, t01, t10, u00], [h1, t00, t02, t10, u02], [h1, t00, t10, u00, u02],
   [h1, t01, t02, t12, u01], [h1, t01, t10, t11, u00], [h1, t01, t11, t12, u01],
   [h1, t01, t11, u00, u01], [h1, t02, t10, t12, u02], [h1, t02, t12, u01, u02],
   [h1, t20, t21, u10, u20], [h1, t20, t22, u12, u22], [h1, t21, t22, u11, u21],
   [h2, v0, v1, u01, u21], [h2, v0, v2, u00, u20], [h2, v0, t01, u00, u01],
   [h2, v0, t01, u00, u20], [h2, v0, t01, u01, u21], [h2, v0, t01, u20, u21],
   [h2, v1, v2, u02, u22], [h2, v1, t02, u01, u02], [h2, v1, t02, u01, u21],
   [h2, v1, t02, u02, u22], [h2, v1, t02, u21, u22], [h2, v2, t00, u00, u02],
   [h2, v2, t00, u00, u20], [h2, v2, t00, u02, u22], [h2, v2, t00, u20, u22],
   [h2, t00, t01, u00, u20], [h2, t00, t02, u02, u22], [h2, t01, t02, u01, u21],
   [h2, t10, t11, t21, u10], [h2, t10, t12, t20, u12], [h2, t10, t20, t21, u10],
   [h2, t10, t20, u10, u12], [h2, t11, t12, t21, u11], [h2, t11, t21, u10, u11],
   [h2, t12, t20, t22, u12], [h2, t12, t21, t22, u11], [h2, t12, t22, u11, u12],
   [v0, v1, t00, t10, t20], [v0, v1, t00, t10, u00], [v0, v1, t00, t20, u20],
   [v0, v1, t00, u00, u20], [v0, v1, t01, t11, u00], [v0, v1, t01, t11, u01],
   [v0, v1, t01, t21, u20], [v0, v1, t01, t21, u21], [v0, v1, t01, u00, u20],
   [v0, v1, t01, u01, u21], [v0, v1, t10, t20, u10], [v0, v1, t10, u00, u10],
   [v0, v1, t11, t21, u10], [v0, v1, t11, t21, u11], [v0, v1, t11, u00, u10],
   [v0, v1, t11, u01, u11], [v0, v1, t20, u10, u20], [v0, v1, t21, u10, u20],
   [v0, v1, t21, u11, u21], [v0, v2, t00, t10, u00], [v0, v2, t00, t10, u02],
   [v0, v2, t00, t20, u20], [v0, v2, t00, t20, u22], [v0, v2, t00, u00, u20],
   [v0, v2, t00, u02, u22], [v0, v2, t02, t12, t22], [v0, v2, t02, t12, u02],
   [v0, v2, t02, t22, u22], [v0, v2, t02, u02, u22], [v0, v2, t10, t20, u10],
   [v0, v2, t10, t20, u12], [v0, v2, t10, u00, u10], [v0, v2, t10, u02, u12],
   [v0, v2, t12, t22, u12], [v0, v2, t12, u02, u12], [v0, v2, t20, u10, u20],
   [v0, v2, t20, u12, u22], [v0, v2, t22, u12, u22], [v0, t00, t02, t10, u02],
   [v0, t00, t02, t20, u22], [v0, t00, t02, u02, u22], [v0, t01, t11, u00, u01],
   [v0, t01, t21, u20, u21], [v0, t02, t10, t12, u02], [v0, t02, t20, t22, u22],
   [v0, t10, t12, t20, u12], [v0, t10, t12, u02, u12], [v0, t11, t21, u10, u11],
   [v0, t12, t20, t22, u12], [v0, t20, t22, u12, u22], [v1, v2, t01, t11, t21],
   [v1, v2, t01, t11, u01], [v1, v2, t01, t21, u21], [v1, v2, t01, u01, u21],
   [v1, v2, t02, t12, u01], [v1, v2, t02, t12, u02], [v1, v2, t02, t22, u21],
   [v1, v2, t02, t22, u22], [v1, v2, t02, u01, u21], [v1, v2, t02, u02, u22],
   [v1, v2, t11, t21, u11], [v1, v2, t11, u01, u11], [v1, v2, t12, t22, u11],
   [v1, v2, t12, t22, u12], [v1, v2, t12, u01, u11], [v1, v2, t12, u02, u12],
   [v1, v2, t21, u11, u21], [v1, v2, t22, u11, u21], [v1, v2, t22, u12, u22],
   [v1, t00, t01, t10, u00], [v1, t00, t01, t20, u20], [v1, t00, t01, u00, u20],
   [v1, t01, t10, t11, u00], [v1, t01, t20, t21, u20], [v1, t02, t12, u01, u02],
   [v1, t02, t22, u21, u22], [v1, t10, t11, t21, u10], [v1, t10, t11, u00, u10],
   [v1, t10, t20, t21, u10], [v1, t12, t22, u11, u12], [v1, t20, t21, u10, u20],
   [v2, t00, t10, u00, u02], [v2, t00, t20, u20, u22], [v2, t01, t02, t12, u01],
   [v2, t01, t02, t21, u21], [v2, t01, t02, u01, u21], [v2, t01, t11, t12, u01],
   [v2, t02, t21, t22, u21], [v2, t10, t20, u10, u12], [v2, t11, t12, t21, u11],
   [v2, t11, t12, u01, u11], [v2, t12, t21, t22, u11], [v2, t21, t22, u11, u21]]

/-- The determinant vanishes here by convention on malformed input. -/
def cellDet : List Pt4 → Int
  | [a,b,c,d,e] => orient4 a b c d e
  | _ => 0

/-- Every tetrahedron together with its opposite vertex. -/
def incidences : List Pt4 → List (List Pt4 × Pt4)
  | [a,b,c,d,e] =>
    [([b,c,d,e], a), ([a,c,d,e], b), ([a,b,d,e], c), ([a,b,c,e], d), ([a,b,c,d], e)]
  | _ => []

private def faceKey (F : List Pt4) : Nat :=
  F.foldl (fun i p => 24 * i + pts24.idxOf p) 0

private def orderFacets : Nat → List (List Pt4 × Pt4) → List (List Pt4 × Pt4)
  | 0, xs => xs
  | k + 1, xs =>
    let lo := fun i : List Pt4 × Pt4 => !(faceKey i.1).testBit k
    match xs with
    | [] => []
    | _ => orderFacets k (xs.filter lo) ++ orderFacets k (xs.filter (fun i => !lo i))

private def insertFacet (i : List Pt4 × Pt4) (gs : List (List Pt4 × List Pt4)) :=
  match gs with
  | [] => [(i.1,[i.2])]
  | (F,vs)::rest =>
    if i.1 = F then (F,i.2::vs)::rest else (i.1,[i.2])::gs

/-- Each tetrahedron is recorded with all of its opposite vertices. -/
def facetStars : List (List Pt4 × List Pt4) :=
  (orderFacets 19 (cells252.flatMap incidences)).foldr insertFacet []

private theorem orderFacets_perm (k : Nat) (xs : List (List Pt4 × Pt4)) :
    orderFacets k xs ~ xs := by
  induction k generalizing xs with
  | zero => exact Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact Perm.refl _
    | cons x xs =>
      rw [orderFacets]
      exact ((ih _).append (ih _)).trans (filter_append_perm _ _)
      · simp

def expandFacet (g : List Pt4 × List Pt4) : List (List Pt4 × Pt4) :=
  g.2.map (fun p => (g.1, p))

private theorem expand_insert (i : List Pt4 × Pt4) (gs : List (List Pt4 × List Pt4)) :
    (insertFacet i gs).flatMap expandFacet = i :: gs.flatMap expandFacet := by
  rcases i with ⟨F,p⟩
  rcases gs with _ | ⟨⟨G,vs⟩, gs⟩
  · rfl
  by_cases h : F = G
  · subst G
    simp [insertFacet, expandFacet]
  · simp [insertFacet, expandFacet, h]

private theorem expand_fold (xs : List (List Pt4 × Pt4)) :
    (xs.foldr insertFacet []).flatMap expandFacet = xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [foldr_cons, expand_insert, ih]

/-- All incidences, including multiplicities, survive sorting and grouping. -/
theorem facetStars_perm :
    facetStars.flatMap expandFacet ~ cells252.flatMap incidences := by
  unfold facetStars
  rw [expand_fold]
  exact orderFacets_perm _ _

private def ascending (key : List Pt4 → Nat) : List (List Pt4) → Bool
  | a :: b :: xs => decide (key a < key b) && ascending key (b :: xs)
  | _ => true

private theorem ascending_sound (key : List Pt4 → Nat) {xs : List (List Pt4)}
    (h : ascending key xs = true) : xs.Nodup := by
  suffices xs.Pairwise (fun a b => key a < key b) from
    this.imp (fun {a b} lt eq => Nat.ne_of_lt lt (congrArg key eq))
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      rw [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
      have rest := ih h.2
      refine pairwise_cons.mpr ⟨?_, rest⟩
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 ((pairwise_cons.mp rest).1 x hx)

set_option maxHeartbeats 3000000 in
theorem pts24_cells252 :
    cells252.length = 252 ∧ cells252.Nodup ∧ coreK ⊆ cells252 ∧
    (∀ s ∈ cells252, s <+ pts24 ∧ s.length = 5 ∧ cellDet s ≠ 0) ∧
    (∀ p ∈ pts24, ∃ s ∈ cells252, p ∈ s) ∧
    (cells252.map (fun s => (cellDet s).natAbs)).sum = 4_360_027_001_882 := by
  have order : ascending faceKey cells252 = true := by decide +kernel
  refine ⟨by decide +kernel, ascending_sound faceKey order, ?_, ?_, ?_, by decide +kernel⟩
  · have h : coreK.all (fun s => decide (s ∈ cells252)) = true := by decide +kernel
    exact fun {s} hs => of_decide_eq_true (all_eq_true.mp h s hs)
  · have h : cells252.all (fun s => decide (s <+ pts24 ∧ s.length = 5 ∧ cellDet s ≠ 0)) = true :=
      by decide +kernel
    exact fun s hs => of_decide_eq_true (all_eq_true.mp h s hs)
  · have h : pts24.all (fun p => cells252.any (fun s => decide (p ∈ s))) = true :=
      by decide +kernel
    simpa only [all_eq_true, any_eq_true, decide_eq_true_eq] using h

/-- Evaluate a signed tetrahedron half-space test. -/
def side4 (F : List Pt4) (p : Pt4) : Int := cellDet (p :: F)

/-- A singleton incidence must strictly support the configuration and extra point.
    A double incidence must have its apices on opposite sides. -/
def validStar (g : List Pt4 × List Pt4) : Bool :=
  match g.2 with
  | [_] => pts24.all fun p =>
      decide (p ∈ g.1 ∨ 0 < side4 g.1 extraPt * side4 g.1 p)
  | [p,q] => decide (side4 g.1 p * side4 g.1 q < 0)
  | _ => false

def boundary48 : List (List Pt4) :=
  (facetStars.filter fun g => g.2.length == 1).map Prod.fst

def interior606 : List (List Pt4) :=
  (facetStars.filter fun g => g.2.length == 2).map Prod.fst

set_option maxHeartbeats 20000000 in
private theorem checkedStars :
    ascending faceKey (facetStars.map Prod.fst) = true ∧
    facetStars.all validStar = true ∧
    boundary48.length = 48 ∧ interior606.length = 606 ∧
    (boundary48.map (fun f => (side4 f extraPt).natAbs)).sum = 4_360_027_001_882 ∧
    pts24.filter (fun p => boundary48.any (fun f => decide (p ∈ f))) = pts24.take 15 := by
  decide +kernel

/-- The finite face-incidence and support certificate on the perturbed
    lattice. Every interior pair has opposite orientations, and every
    boundary tetrahedron strictly supports all vertices outside it. -/
theorem pts24_facet_certificate :
    facetStars.flatMap expandFacet ~ cells252.flatMap incidences ∧
    (facetStars.map Prod.fst).Nodup ∧
    (∀ g ∈ facetStars,
      (∃ p, g.2 = [p] ∧ ∀ x ∈ pts24, x ∉ g.1 →
          0 < side4 g.1 extraPt * side4 g.1 x) ∨
      (∃ p q, g.2 = [p,q] ∧ side4 g.1 p * side4 g.1 q < 0)) ∧
    boundary48.length = 48 ∧ interior606.length = 606 ∧
    (boundary48.map (fun f => (side4 f extraPt).natAbs)).sum = 4_360_027_001_882 ∧
    pts24.filter (fun p => boundary48.any (fun f => decide (p ∈ f))) = pts24.take 15 := by
  refine ⟨facetStars_perm, ascending_sound faceKey checkedStars.1, ?_, checkedStars.2.2⟩
  intro g hg
  have h := all_eq_true.mp checkedStars.2.1 g hg
  unfold validStar at h
  split at h
  · rename_i p hp
    refine .inl ⟨p, hp, ?_⟩
    intro x hx hxf
    exact (of_decide_eq_true (all_eq_true.mp h x hx)).resolve_left hxf
  · rename_i p q hpq
    exact .inr ⟨p, q, hpq, of_decide_eq_true h⟩
  · exact Bool.noConfusion h

/-! ## A direct certificate against strict lifting heights -/

/-- Coefficient of the height at p in |d(S)| times the gap between the
    height of q and its affine interpolation on S. Only the five vertices
    and q contribute. The vertex order is preserved in each replacement. -/
def liftCoeff (S : List Pt4) (q p : Pt4) : Int :=
  let D := cellDet S
  if p = q then D.natAbs
  else if p ∈ S then
    let L := cellDet (S.map fun v => if v = p then q else v)
    if D < 0 then L else -L
  else 0

structure LiftTerm where
  S : List Pt4
  q : Pt4
  m : Int

def dualCoeff : List LiftTerm → Pt4 → Int
  | [], _ => 0
  | t :: ts, p => t.m * liftCoeff t.S t.q p + dualCoeff ts p

/-- Positive dependence between 20 of the 684 strict lifting constraints.
    Each entry specifies a cell, an external point and its multiplier. -/
def liftDual : List LiftTerm :=
  [⟨cell 0, t22,
    6661486087502234910306205392206609053296549648023552497219248646574472424046269766107682710714708094594340755212783426888163363431581335981990938219093940347384098518915721397685844939584201280⟩,
   ⟨cell 2, t20,
    4749970705248218808834552456156120155042509944399206315195027632149195326013832286219948383495986187960988361541737884509167953789276798974858342026999582398595790371781453791519466349869333440⟩,
   ⟨cell 3, h0,
    10310758629873603048550937776597252277382960910381561011065799900349410558279695080826450648938126681528061937162296072004660066002809386500928037777254679064122243136808682158591702523010069560⟩,
   ⟨cell 4, t02,
    865829838497931447740154412921688718551112548194059596042065297739763150860588987469600285319197536442838665617240649492942508158971613904001708398083209276039752619659907032421590406586286590⟩,
   ⟨cell 5, t01,
    1350601248087230465840751399753159610646487701523803086064158913084426503751250312490849172372335176132411898815137917052970435329327092492701104932276700652202381712913700640707986752440278480⟩,
   ⟨cell 6, t12,
    8120796473588976040608277208521246490011173727922411854405297066449789548484731918700041060939675220960976586690284811499111419779350443864089309653462219832824221293722859729379340117488150400⟩,
   ⟨cell 7, t10,
    631455524016423251665111111571764486620663830963320021494716207999125243870204439331442375279671868289395468982694466838545765230329899110080975555394618430420088371548427360891087103739098355⟩,
   ⟨cell 8, t10,
    1531937171782968155625137454452043933489305951558583428830244491620696938764195954429367415468816042475342698486154819904824231012926624475847178500770982999611859159411213759515368521937100800⟩,
   ⟨cell 10, t10,
    907243891764505819121244243238427829124773466856470149127255950473623043516810009961428502910251473171883438310878787082228539410743357000637643733551246320763541324996488814017182440946222660⟩,
   ⟨cell 12, t22,
    3411252654947841137849642905032771150180875325247246635610183754072594205018325713851098516035962112326982295595572902035355277932633277856779077392258877452256530910515962287875319611583834480⟩,
   ⟨cell 13, t10,
    2543154253291244449224699411923497189900373667483984050431729590143770031354369041039178404125620103239791643527873103451503928245049677775421965963932466369074851563096140207847388298733659460⟩,
   ⟨cell 14, t21,
    7075376824711562037598623374238192591273289567996105563696406982063277043159278637113953142729498558620245103704258111132453334602984229735040702004491800724326176616503089279284760216031133550⟩,
   ⟨cell 15, t12,
    660110363199424537790354617539824243581168907400252348084501255076743774116635304244322090383897584829292389329890201602078232516373219942254885274549200640874213647321369835687738297278407764⟩,
   ⟨cell 19, t21,
    3223600924521851377592165786634553866376388518381285152975041963265426854810214111775307699488918654194164739467496926661182400116337391065274870341308732753125648646087549274079468796339835840⟩,
   ⟨cell 20, t20,
    6306629161152402127913704229379164084790484581567179260931881032693341118985620061386639605843042835596410852066028363416032262929468498832225012415973739022024596622466199217041905484381447610⟩,
   ⟨cell 21, t01,
    10472984070500031212265652575244202733559054185998690724318518734459133682614584322857802581272533338380983669019849317959669239910805086115579040552235932387235098168203864692183691530617602220⟩,
   ⟨cell 22, t01,
    1020389190685710716635401260172031469364843508573130726456018102807603079377939921587530391306389786505218418636917086349618327572182964246634069409107096108094859950153775241308688432645707000⟩,
   ⟨cell 28, t10,
    2140137299273212347281036068797268930394307135421113705945816461623759307934664599656306378046987648450706627701362357487866693338963338160616909609047178778386436014832702957397057475351906940⟩,
   ⟨cell 29, t01,
    8131664451517536307380068863177932929854691506375035926773306453650516216797866011066111067222544021363893349111919741459971716019817083907482741406037578804601294228670384528452653617277207680⟩,
   ⟨cell 32, t21,
    12985924545283332948553959948625736389353233521047320022518329644072761716531589648974551114640682498980289156234289510199566954914889793307288021168974458367153849079845856466642597700826155330⟩]

/-- The multipliers are strictly positive, and all 24 columns cancel. -/
theorem liftDual_verified :
    liftDual.length = 20 ∧
    (∀ t ∈ liftDual, t.S ∈ coreK ∧ t.q ∈ pts24 ∧ t.q ∉ t.S ∧ 0 < t.m) ∧
    (∀ p ∈ pts24, dualCoeff liftDual p = 0) := by
  decide +kernel

section Heights

open Lean.Grind
open Lean.Grind.AddCommMonoid Lean.Grind.IntModule

universe u
variable {H : Type u} [IntModule H]

/-- An integral linear form on heights. No division or approximation. -/
def heightSum (h : Pt4 → H) (c : Pt4 → Int) : List Pt4 → H
  | [] => 0
  | p :: ps => c p • h p + heightSum h c ps

private theorem heightSum_zero (h : Pt4 → H) (c : Pt4 → Int) (ps : List Pt4)
    (hz : ∀ p ∈ ps, c p = 0) : heightSum h c ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [heightSum, hz p mem_cons_self, zero_zsmul, zero_add]
    exact ih fun v hv => hz v (mem_cons_of_mem _ hv)

private theorem heightSum_cons (h : Pt4 → H) (t : LiftTerm) (ts : List LiftTerm)
    (ps : List Pt4) :
    heightSum h (dualCoeff (t :: ts)) ps =
      t.m • heightSum h (liftCoeff t.S t.q) ps + heightSum h (dualCoeff ts) ps := by
  induction ps with
  | nil => simp only [heightSum, zsmul_zero, add_zero]
  | cons p ps ih =>
    rw [heightSum, ih, heightSum, heightSum,
        dualCoeff, add_zsmul, mul_zsmul, zsmul_add]
    rw [add_assoc, add_assoc, add_left_comm (dualCoeff ts p • h p) _ _]

variable [LE H] [LT H] [Std.IsPreorder H] [Std.LawfulOrderLT H] [OrderedAdd H]

/-- Strict height inequalities for the specified cells, cleared of denominators. -/
def StrictLifting (K : List (List Pt4)) (h : Pt4 → H) : Prop :=
  ∀ S, HasCell K S → ∀ q ∈ pts24, q ∉ S → 0 < heightSum h (liftCoeff S q) pts24

private theorem dual_pos (h : Pt4 → H)
    (strict : ∀ S ∈ coreK, ∀ q ∈ pts24, q ∉ S → 0 < heightSum h (liftCoeff S q) pts24)
    (ts : List LiftTerm) (hne : ts ≠ [])
    (ok : ∀ t ∈ ts, t.S ∈ coreK ∧ t.q ∈ pts24 ∧ t.q ∉ t.S ∧ 0 < t.m) :
    0 < heightSum h (dualCoeff ts) pts24 := by
  induction ts with
  | nil => exact False.elim (hne rfl)
  | cons t ts ih =>
    obtain ⟨hs, hq, out, hm⟩ := ok t mem_cons_self
    have pos := (OrderedAdd.zsmul_pos_iff t.m (strict _ hs _ hq out)).mpr hm
    rw [heightSum_cons]
    by_cases he : ts = []
    · subst ts
      rw [heightSum_zero h (dualCoeff []) _ (fun _ _ => rfl), add_zero]
      exact pos
    · have tail := ih he fun u hu => ok u (mem_cons_of_mem _ hu)
      simpa only [add_zero] using OrderedAdd.add_lt_add pos tail

/-- No ordered integer module of heights can satisfy these strict inequalities.
    This applies to any collection of maximal cells containing K. -/
theorem pts24_no_strict_lifting (h : Pt4 → H) {T : List (List Pt4)}
    (sub : ContainsCells T coreK) : ¬ StrictLifting T h := by
  intro strict
  obtain ⟨_, ok, zero⟩ := liftDual_verified
  have pos := dual_pos h (fun S hs => strict S (sub S hs)) liftDual (by decide) ok
  rw [heightSum_zero h _ _ zero] at pos
  exact Lean.Grind.Preorder.lt_irrefl _ pos

/-- Every endpoint of an abstract flip path from the 252 cells retains
    the entire core, uses all 24 points and admits no strict lifting. -/
theorem pts24_flip_path {T : List (List Pt4)} (path : FlipPath pts24 cells252 T) :
    ContainsCells T coreK ∧ (∀ p ∈ pts24, ∃ S ∈ T, p ∈ S) ∧
    ∀ h : Pt4 → H, ¬ StrictLifting T h := by
  have keep := flipPath_preserves pts24_flip_obstruction
    (containsCells_of_subset pts24_cells252.2.2.1) path
  refine ⟨keep, ?_, fun h => pts24_no_strict_lifting h keep⟩
  intro p hp
  obtain ⟨S, hS, hm⟩ := coreK_stats.2.2.2 p hp
  obtain ⟨A, hA, perm⟩ := keep S hS
  exact ⟨A, hA, perm.subset hm⟩

end Heights

end FlipGraphR4Core

#print axioms FlipGraphR4Core.pts24_sharp_orientation_bounds
#print axioms FlipGraphR4Core.coreK_stats
#print axioms FlipGraphR4Core.obstructionTable_verified
#print axioms FlipGraphR4Core.pts24_flip_obstruction
#print axioms FlipGraphR4Core.coreK_obstructs_extended
#print axioms FlipGraphR4Core.pts24_cells252
#print axioms FlipGraphR4Core.pts24_facet_certificate
#print axioms FlipGraphR4Core.liftDual_verified
#print axioms FlipGraphR4Core.pts24_no_strict_lifting
#print axioms FlipGraphR4Core.pts24_flip_path
