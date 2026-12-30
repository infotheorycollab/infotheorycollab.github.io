import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Multicast Network Coding Field Size: Core Definitions

Core definitions for *Parameterized Field-Size Upper Bounds and Strict Rate-Three Separations
for Scalar Linear Multicast Network Coding*:

- Acyclic multicast networks `MulticastNetwork N h`, scalar linear network codes
  `ScalarLinearCode`, solvability over a finite field `F` (`IsSolvableOver`) and over a
  field size `q` (`IsSolvableOverFieldSize`), minimum field size `qMinNet` (`q(𝒩)`), and
  worst-case minimum field size `qMin N h` (`q_min(N, h)`).
- Subtree DAGs `SubtreeDAG N h`, directed vertex paths, vertex cuts, vertex-cut connectivity
  `kappa`, vertex-disjoint paths `HasVertexDisjointPaths`, reduced subtree DAGs of a multicast
  network (`ReducedSubtreeDAG`), `U2`, `U3`, `k2`, `k2Net`, and valid projective/vector
  assignments (`IsValidSubtreeAssignment`).
- Projective plane helpers on nonzero vectors in `Fin 3 → F`: proportionality `PropEq`,
  collinearity `Collinear`, and the standard conic `standardConic` / even-`q` hyperoval.
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators

/-- A finite directed acyclic multigraph with `nV` vertices (`Fin nV`) and `nE` edges (`Fin nE`),
topologically ordered so that every edge satisfies `src e < dst e`. -/
structure AcyclicMultigraph where
  nV : ℕ
  nE : ℕ
  src : Fin nE → Fin nV
  dst : Fin nE → Fin nV
  acyclic : ∀ e : Fin nE, src e < dst e

/-- A list of edges forms a directed path from `u` to `v` in `G`. -/
def IsEdgePath (G : AcyclicMultigraph) : Fin G.nV → Fin G.nV → List (Fin G.nE) → Prop
  | u, v, [] => u = v
  | u, v, e :: es => G.src e = u ∧ IsEdgePath G (G.dst e) v es

/-- There exist `h` edge-disjoint directed paths from `s` to `t` in `G` (trivially true if
`t = s`, corresponding to the convention that a sink at the source needs no incoming edges). -/
def HasEdgeDisjointPaths (G : AcyclicMultigraph) (s t : Fin G.nV) (h : ℕ) : Prop :=
  t = s ∨ ∃ paths : Fin h → List (Fin G.nE),
    (∀ k, IsEdgePath G s t (paths k)) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → List.Disjoint (paths k₁) (paths k₂))

/-- A rate-`h` multicast network with `N` sinks (Definition 1). -/
structure MulticastNetwork (N h : ℕ) where
  graph : AcyclicMultigraph
  source : Fin graph.nV
  sinks : Fin N → Fin graph.nV
  minCut : ∀ j : Fin N, HasEdgeDisjointPaths graph source (sinks j) h

/-- Incoming edges to vertex `u` in `G`. -/
def inEdges (G : AcyclicMultigraph) (u : Fin G.nV) : Set (Fin G.nE) :=
  { e : Fin G.nE | G.dst e = u }

/-- A scalar linear network code of rate `h` over a field `F` for a multicast network `𝒩`
(Definition 1). -/
structure ScalarLinearCode {N h : ℕ} (𝒩 : MulticastNetwork N h) (F : Type*) [Field F] where
  vec : Fin 𝒩.graph.nE → (Fin h → F)
  localSpan : ∀ e : Fin 𝒩.graph.nE, 𝒩.graph.src e ≠ 𝒩.source →
    vec e ∈ Submodule.span F (vec '' inEdges 𝒩.graph (𝒩.graph.src e))
  sinkDecode : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source →
    Submodule.span F (vec '' inEdges 𝒩.graph (𝒩.sinks j)) = ⊤

/-- `𝒩` admits a scalar linear network code over the field `F`. -/
def IsSolvableOver {N h : ℕ} (𝒩 : MulticastNetwork N h) (F : Type*) [Field F] : Prop :=
  Nonempty (ScalarLinearCode 𝒩 F)

/-- `𝒩` admits a scalar linear network code over some finite field of cardinality `q`. -/
def IsSolvableOverFieldSize {N h : ℕ} (𝒩 : MulticastNetwork N h) (q : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧ IsSolvableOver 𝒩 F

/-- Solvability is invariant under field isomorphism. -/
lemma isSolvableOver_of_ringEquiv {N h : ℕ} {𝒩 : MulticastNetwork N h}
    {F K : Type*} [Field F] [Field K] (e : F ≃+* K) (hS : IsSolvableOver 𝒩 F) :
    IsSolvableOver 𝒩 K := by
  rcases hS with ⟨C⟩
  refine ⟨⟨fun ed i => e (C.vec ed i), ?_, ?_⟩⟩
  · intro ed hsrc
    have hmem := C.localSpan ed hsrc
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem ⊢
    rcases hmem with ⟨l, hl, heq⟩
    refine ⟨l.mapRange e (map_zero e), ?_, ?_⟩
    · rw [Finsupp.mem_supported] at hl ⊢
      exact Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_mapRange) hl
    · ext i
      have hi := congr_fun heq i
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      rw [← hi, map_sum]
      rw [Finset.sum_subset (Finsupp.support_mapRange (g := l) (f := e) (hf := map_zero e)) (fun x _ hx => by
        rw [Finsupp.notMem_support_iff] at hx; simp [hx])]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finsupp.mapRange_apply, map_mul]
  · intro j hsink
    rw [eq_top_iff]
    intro v _
    have hv : (fun i => e.symm (v i)) ∈ (⊤ : Submodule F (Fin h → F)) := trivial
    rw [← C.sinkDecode j hsink, Finsupp.mem_span_image_iff_linearCombination] at hv
    rcases hv with ⟨l, hl, heq⟩
    rw [Finsupp.mem_span_image_iff_linearCombination]
    refine ⟨l.mapRange e (map_zero e), ?_, ?_⟩
    · rw [Finsupp.mem_supported] at hl ⊢
      exact Set.Subset.trans (Finset.coe_subset.mpr Finsupp.support_mapRange) hl
    · ext i
      have hi := congr_fun heq i
      have hi' : e ((Finsupp.linearCombination F C.vec l) i) = v i := by
        rw [hi, e.apply_symm_apply]
      rw [← hi']
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, map_sum]
      rw [Finset.sum_subset (Finsupp.support_mapRange (g := l) (f := e) (hf := map_zero e)) (fun x _ hx => by
        rw [Finsupp.notMem_support_iff] at hx; simp [hx])]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finsupp.mapRange_apply, map_mul]

/-- The least prime power `q` for which `𝒩` admits a scalar linear code over `𝔽_q`. -/
noncomputable def qMinNet {N h : ℕ} (𝒩 : MulticastNetwork N h) : ℕ :=
  sInf { q : ℕ | IsSolvableOverFieldSize 𝒩 q }

/-- Worst-case minimum field size `q_min(N, h)` across all `N`-sink rate-`h` multicast
networks. -/
noncomputable def qMin (N h : ℕ) : ℕ :=
  sSup { q : ℕ | ∃ 𝒩 : MulticastNetwork N h, qMinNet 𝒩 = q }

/-- Rounding up to the nearest prime power `[x]_pp`. -/
noncomputable def nextPrimePower (x : ℕ) : ℕ :=
  sInf { q : ℕ | IsPrimePow q ∧ x ≤ q }

/-! ### Subtree DAGs and Vertex-Cut Connectivity -/

/-- A finite subtree DAG on `Fin n` with sources `S = {0, ..., h-1}`, parent sets
`parents i ⊆ {0, ..., i-1}`, and `N` sink `h`-tuples. -/
structure SubtreeDAG (N h : ℕ) where
  n : ℕ
  hn : h ≤ n
  parents : Fin n → Finset (Fin n)
  parents_lt : ∀ i p, p ∈ parents i → p < i
  parents_source : ∀ i : Fin n, i.val < h → parents i = ∅
  parents_nonempty : ∀ i : Fin n, h ≤ i.val → (parents i).Nonempty
  sinks : Fin N → Fin h → Fin n

/-- The source set `S = {i : Fin Γ.n | i.val < h}` of a subtree DAG. -/
def SubtreeDAG.sources {N h : ℕ} (Γ : SubtreeDAG N h) : Finset (Fin Γ.n) :=
  Finset.univ.filter fun i => i.val < h

/-- A nonempty list of vertices in `Γ` is a directed vertex path from `S` if its head is in `S`
and each step moves from a parent to a child. -/
def IsVertexPath {N h : ℕ} (Γ : SubtreeDAG N h) : List (Fin Γ.n) → Prop
  | [] => False
  | [x] => x.val < h
  | x :: y :: rest => x ∈ Γ.parents y ∧ IsVertexPathAux Γ y rest
where
  IsVertexPathAux (Γ : SubtreeDAG N h) : Fin Γ.n → List (Fin Γ.n) → Prop
    | _, [] => True
    | x, y :: rest => x ∈ Γ.parents y ∧ IsVertexPathAux Γ y rest

/-- Alternative clean inductive predicate for directed vertex paths in `Γ` from `S` to `v`. -/
inductive VertexPathFromS {N h : ℕ} (Γ : SubtreeDAG N h) : Fin Γ.n → List (Fin Γ.n) → Prop
  | source (s : Fin Γ.n) (hs : s.val < h) : VertexPathFromS Γ s [s]
  | step {u v : Fin Γ.n} {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ u L)
      (huv : u ∈ Γ.parents v) : VertexPathFromS Γ v (L ++ [v])

lemma VertexPathFromS.mem_last {N h : ℕ} {Γ : SubtreeDAG N h} {v : Fin Γ.n}
    {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ v L) : v ∈ L := by
  cases hL with
  | source s _ => simp
  | step _ _ => simp

lemma VertexPathFromS.exists_source {N h : ℕ} {Γ : SubtreeDAG N h} {v : Fin Γ.n}
    {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ v L) : ∃ s ∈ L, s.val < h := by
  induction hL with
  | source s hs => exact ⟨s, by simp, hs⟩
  | step _ _ ih =>
    rcases ih with ⟨s, hs, hsh⟩
    exact ⟨s, List.mem_append_left _ hs, hsh⟩

/-- `C` is a vertex cut separating `S` from `X` in `Γ` if every directed path from `S` to any
vertex of `X` meets `C`. -/
def IsVertexCut {N h : ℕ} (Γ : SubtreeDAG N h) (X C : Finset (Fin Γ.n)) : Prop :=
  ∀ x ∈ X, ∀ L, VertexPathFromS Γ x L → ∃ c ∈ C, c ∈ L

lemma isVertexCut_self {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) :
    IsVertexCut Γ X X := fun x hx _ hL => ⟨x, hx, hL.mem_last⟩

lemma isVertexCut_sources {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) :
    IsVertexCut Γ X Γ.sources := by
  intro x _ L hL
  rcases hL.exists_source with ⟨s, hsL, hsh⟩
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh⟩, hsL⟩

/-- Vertex-cut connectivity `κ(X)` in `Γ`. -/
noncomputable def kappa {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) : ℕ :=
  sInf { k : ℕ | ∃ C : Finset (Fin Γ.n), IsVertexCut Γ X C ∧ C.card = k }

lemma kappa_le_of_isVertexCut {N h : ℕ} {Γ : SubtreeDAG N h} {X C : Finset (Fin Γ.n)}
    (hC : IsVertexCut Γ X C) : kappa Γ X ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma exists_min_vertexCut {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) :
    ∃ C : Finset (Fin Γ.n), IsVertexCut Γ X C ∧ C.card = kappa Γ X := by
  have hne : { k : ℕ | ∃ C : Finset (Fin Γ.n), IsVertexCut Γ X C ∧ C.card = k }.Nonempty :=
    ⟨X.card, X, isVertexCut_self Γ X, rfl⟩
  exact Nat.sInf_mem hne

lemma kappa_mono {N h : ℕ} (Γ : SubtreeDAG N h) {X Y : Finset (Fin Γ.n)} (hXY : X ⊆ Y) :
    kappa Γ X ≤ kappa Γ Y := by
  rcases exists_min_vertexCut Γ Y with ⟨C, hC, hcard⟩
  rw [← hcard]
  exact kappa_le_of_isVertexCut fun x hx L hL => hC x (hXY hx) L hL

lemma kappa_le_card {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) :
    kappa Γ X ≤ X.card :=
  kappa_le_of_isVertexCut (isVertexCut_self Γ X)

lemma kappa_le_h {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) :
    kappa Γ X ≤ h := by
  have hcard : Γ.sources.card = h := by
    have : Γ.sources = Finset.univ.filter (fun i : Fin Γ.n => i.val < h) := rfl
    rw [this]
    have hbij : (Finset.univ.filter (fun i : Fin Γ.n => i.val < h)).card =
        (Finset.univ : Finset (Fin h)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro b _
        exact ⟨⟨b.val, lt_of_lt_of_le b.isLt Γ.hn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    rw [hbij, Finset.card_fin]
  calc kappa Γ X ≤ Γ.sources.card := kappa_le_of_isVertexCut (isVertexCut_sources Γ X)
    _ = h := hcard

/-- There exist `k` vertex-disjoint directed paths in `Γ` from `S` to distinct vertices of `X`. -/
def HasVertexDisjointPaths {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)) (k : ℕ) : Prop :=
  ∃ (endpt : Fin k → Fin Γ.n) (paths : Fin k → List (Fin Γ.n)),
    (∀ i, endpt i ∈ X) ∧
    (∀ i, VertexPathFromS Γ (endpt i) (paths i)) ∧
    (∀ i j, i ≠ j → List.Disjoint (paths i) (paths j))

lemma le_kappa_of_hasVertexDisjointPaths {N h : ℕ} {Γ : SubtreeDAG N h} {X : Finset (Fin Γ.n)}
    {k : ℕ} (hP : HasVertexDisjointPaths Γ X k) : k ≤ kappa Γ X := by
  rcases hP with ⟨endpt, paths, hend, hpath, hdisj⟩
  rcases exists_min_vertexCut Γ X with ⟨C, hC, hcard⟩
  rw [← hcard]
  have hpick : ∀ i : Fin k, ∃ c ∈ C, c ∈ paths i := fun i => hC (endpt i) (hend i) (paths i) (hpath i)
  choose f hfC hfp using hpick
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := hdisj i j hne (hfp i)
    rw [hij] at this
    exact this (hfp j)
  calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ C.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfC i)

/-- The set of vertices entering sink `j` in `Γ`. -/
def SubtreeDAG.sinkSet {N h : ℕ} (Γ : SubtreeDAG N h) (j : Fin N) : Finset (Fin Γ.n) :=
  Finset.univ.image (Γ.sinks j)

/-- A valid projective/vector assignment for `Γ` over `F` (Lemma 1). -/
structure ValidSubtreeAssignment {N h : ℕ} (Γ : SubtreeDAG N h) (F : Type*) [Field F] where
  vec : Fin Γ.n → (Fin h → F)
  vec_ne_zero : ∀ i, vec i ≠ 0
  localSpan : ∀ i : Fin Γ.n, h ≤ i.val →
    vec i ∈ Submodule.span F (vec '' (Γ.parents i : Set (Fin Γ.n)))
  sinkIndep : ∀ j : Fin N, LinearIndependent F (fun k : Fin h => vec (Γ.sinks j k))

/-- A normalized valid assignment with `vec i = e_i` for `i < h`. -/
structure NormalizedSubtreeAssignment {N h : ℕ} (Γ : SubtreeDAG N h) (F : Type*) [Field F]
    extends ValidSubtreeAssignment Γ F where
  source_std : ∀ i : Fin h, vec ⟨i.val, lt_of_lt_of_le i.isLt Γ.hn⟩ = Pi.single i 1

/-- The set `U_2` of min-cut-2 coding subtrees at rate 3. -/
noncomputable def SubtreeDAG.U2 {N : ℕ} (Γ : SubtreeDAG N 3) : Finset (Fin Γ.n) := by
  classical
  exact Finset.univ.filter fun i => 3 ≤ i.val ∧ kappa Γ (Γ.parents i) = 2

/-- The set `U_3` of min-cut-3 coding subtrees at rate 3. -/
noncomputable def SubtreeDAG.U3 {N : ℕ} (Γ : SubtreeDAG N 3) : Finset (Fin Γ.n) := by
  classical
  exact Finset.univ.filter fun i => 3 ≤ i.val ∧ kappa Γ (Γ.parents i) = 3

/-- The min-cut-2 coding subtree count `k_2(Γ) = |U_2|`. -/
noncomputable def SubtreeDAG.k2 {N : ℕ} (Γ : SubtreeDAG N 3) : ℕ :=
  Γ.U2.card

/-- A reduced subtree DAG `Γ` of a rate-`h` multicast network `𝒩` is a subtree DAG whose
non-source vertices all have `2 ≤ κ(parents i) ≤ h`, whose sinks all have `κ(sinkSet j) = h`,
and whose edges lift back to `𝒩` via a subtree-root assignment map (capturing the contraction
of min-cut-1 subtrees from Section II-A). -/
structure ReducedSubtreeDAGOf {N h : ℕ} (𝒩 : MulticastNetwork N h) where
  dag : SubtreeDAG N h
  nonSource_kappa : ∀ i : Fin dag.n, h ≤ i.val → 2 ≤ kappa dag (dag.parents i)
  sink_kappa : ∀ j : Fin N, kappa dag (dag.sinkSet j) = h
  /-- Lifting map sending each valid subtree assignment over any field `F` to a scalar linear
  code of `𝒩` (constructed by uncontracting min-cut-1 subtrees and copying along subtree edges,
  as in Lemma 1(1)). -/
  edgeOfSubtree : Fin 𝒩.graph.nE → Option (Fin dag.n)
  edge_span : ∀ e : Fin 𝒩.graph.nE, 𝒩.graph.src e ≠ 𝒩.source →
    ∀ w : Fin dag.n, edgeOfSubtree e = some w →
      (∃ e' : Fin 𝒩.graph.nE, 𝒩.graph.dst e' = 𝒩.graph.src e ∧ edgeOfSubtree e' = some w) ∨
      (h ≤ w.val ∧ ∀ p ∈ dag.parents w,
        ∃ e' : Fin 𝒩.graph.nE, 𝒩.graph.dst e' = 𝒩.graph.src e ∧ edgeOfSubtree e' = some p)
  sink_cover : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source →
    ∀ k : Fin h, ∃ e' : Fin 𝒩.graph.nE,
      𝒩.graph.dst e' = 𝒩.sinks j ∧ edgeOfSubtree e' = some (dag.sinks j k)

/-- Minimum min-cut-2 coding subtree count `k_2(𝒩)` over all valid reduced subtree DAGs of `𝒩`. -/
noncomputable def k2Net {N : ℕ} (𝒩 : MulticastNetwork N 3) : ℕ :=
  sInf { k : ℕ | ∃ R : ReducedSubtreeDAGOf 𝒩, R.dag.k2 = k }

/-! ### Projective Geometry Helpers in `F³` -/

/-- Two nonzero vectors in `F³` represent the same point of `PG(2, F)`. -/
def PropEq {F : Type*} [Field F] (u v : Fin 3 → F) : Prop :=
  ∃ c : F, c ≠ 0 ∧ u = c • v

/-- Three vectors in `F³` are collinear (linearly dependent). -/
def Collinear {F : Type*} [Field F] (u v w : Fin 3 → F) : Prop :=
  Matrix.det (Matrix.of ![u, v, w]) = 0

lemma propEq_refl {F : Type*} [Field F] (u : Fin 3 → F) : PropEq u u :=
  ⟨1, one_ne_zero, by simp⟩

lemma propEq_symm {F : Type*} [Field F] {u v : Fin 3 → F} (h : PropEq u v) : PropEq v u := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨c⁻¹, inv_ne_zero hc, by simp [smul_smul, inv_mul_cancel₀ hc]⟩

lemma propEq_trans {F : Type*} [Field F] {u v w : Fin 3 → F}
    (h1 : PropEq u v) (h2 : PropEq v w) : PropEq u w := by
  rcases h1 with ⟨c1, hc1, rfl⟩
  rcases h2 with ⟨c2, hc2, rfl⟩
  exact ⟨c1 * c2, mul_ne_zero hc1 hc2, by rw [smul_smul]⟩

lemma det3_eq {F : Type*} [CommRing F] (u v w : Fin 3 → F) :
    Matrix.det (Matrix.of ![u, v, w]) =
      u 0 * (v 1 * w 2 - v 2 * w 1) -
      u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

lemma linearIndependent_fin3_iff_det_ne_zero {F : Type*} [Field F] (u v w : Fin 3 → F) :
    LinearIndependent F ![u, v, w] ↔ Matrix.det (Matrix.of ![u, v, w]) ≠ 0 := by
  have h1 : LinearIndependent F ![u, v, w] ↔ IsUnit (Matrix.of ![u, v, w]) :=
    Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![u, v, w])
  rw [h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Standard conic point `(1, t, t²)` for `t ∈ F`. -/
def conicPt {F : Type*} [Field F] (t : F) : Fin 3 → F := ![1, t, t ^ 2]

/-- Point at infinity `(0, 0, 1)` on the standard conic. -/
def conicInf (F : Type*) [Field F] : Fin 3 → F := ![0, 0, 1]

/-- Nucleus `(0, 1, 0)` of the standard conic in characteristic 2. -/
def conicNucleus (F : Type*) [Field F] : Fin 3 → F := ![0, 1, 0]

lemma conicPt_ne_zero {F : Type*} [Field F] (t : F) : conicPt t ≠ 0 := by
  intro h
  have := congr_fun h 0
  simp [conicPt] at this

lemma conicInf_ne_zero (F : Type*) [Field F] : conicInf F ≠ 0 := by
  intro h
  have := congr_fun h 2
  simp [conicInf] at this

lemma conicNucleus_ne_zero (F : Type*) [Field F] : conicNucleus F ≠ 0 := by
  intro h
  have := congr_fun h 1
  simp [conicNucleus] at this

lemma det_conicPt_three {F : Type*} [Field F] (a b c : F) :
    Matrix.det (Matrix.of ![conicPt a, conicPt b, conicPt c]) = (b - a) * (c - a) * (c - b) := by
  rw [det3_eq]
  simp [conicPt]
  ring

lemma det_conicPt_two_inf {F : Type*} [Field F] (a b : F) :
    Matrix.det (Matrix.of ![conicPt a, conicPt b, conicInf F]) = b - a := by
  rw [det3_eq]
  simp [conicPt, conicInf]

lemma det_conicPt_two_nucleus {F : Type*} [Field F] (a b : F) :
    Matrix.det (Matrix.of ![conicPt a, conicPt b, conicNucleus F]) = a ^ 2 - b ^ 2 := by
  rw [det3_eq]
  simp [conicPt, conicNucleus]
  ring

lemma det_conicPt_inf_nucleus {F : Type*} [Field F] (a : F) :
    Matrix.det (Matrix.of ![conicPt a, conicInf F, conicNucleus F]) = -1 := by
  rw [det3_eq]
  simp [conicPt, conicInf, conicNucleus]

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
