import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.CitedInputs

/-!
# Lemmas 1 and 2: Subtree-DAG Equivalence and Vertex-Cut Submodularity

Formalizes:
- **Lemma 1** (`lem:equiv`):
  - `lemma1_part1`: any valid vector assignment on a reduced subtree DAG `R` of `𝒩` lifts to
    a scalar linear network code of `𝒩` over `F`.
  - `lemma1_part2`: every subtree DAG `Γ` with `N ≥ 1`, `h ≥ 2`, and `h` vertex-disjoint paths
    from `S` to each sink realizes an explicit multicast network `𝒩(Γ)` that is solvable over
    `F` iff `Γ` admits a normalized nowhere-zero vector assignment over `F`.
- **Lemma 2** (`lem:submod`):
  - `lemma2_part1`: `κ(parents u ∪ {u}) = κ(parents u)` for every non-source `u`.
  - `lemma2_part2`: `κ(X ∪ Y) + κ(X ∩ Y) ≤ κ(X) + κ(Y)` for all `X, Y ⊆ V(Γ)`.
- Plus gammoid-matroid corollaries of Lemma 2 used in Section III (parent selection and
  Case-1 routing without needing Menger's theorem).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators

/-! ### Lemma 1, Part (1) -/

/-- **Lemma 1(1)** (`lem:equiv`): If a reduced subtree DAG `R` of a rate-`h` multicast network
`𝒩` admits a valid vector assignment over `F`, then `𝒩` admits a scalar linear code of rate `h`
over `F`. -/
theorem lemma1_part1 {N h : ℕ} {𝒩 : MulticastNetwork N h} {F : Type*} [Field F]
    (R : ReducedSubtreeDAGOf 𝒩) (A : ValidSubtreeAssignment R.dag F) :
    IsSolvableOver 𝒩 F := by
  let vecE : Fin 𝒩.graph.nE → (Fin h → F) := fun e =>
    match R.edgeOfSubtree e with
    | some w => A.vec w
    | none => 0
  refine ⟨⟨vecE, ?_, ?_⟩⟩
  · intro e hsrc
    cases he : R.edgeOfSubtree e with
    | none =>
      simp only [vecE, he]
      exact Submodule.zero_mem _
    | some w =>
      simp only [vecE, he]
      rcases R.edge_span e hsrc w he with ⟨e', hdst, he'⟩ | ⟨hw, hpar⟩
      · apply Submodule.subset_span
        exact ⟨e', hdst, by simp [vecE, he']⟩
      · have hmem := A.localSpan w hw
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨p, hp, rfl⟩
        rcases hpar p hp with ⟨e', hdst, he'⟩
        exact ⟨e', hdst, by simp [vecE, he']⟩
  · intro j hsink
    have hli := A.sinkIndep j
    have htop : Submodule.span F (Set.range fun k : Fin h => A.vec (R.dag.sinks j k)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Module.finrank_pi, Fintype.card_fin]
    rw [eq_top_iff, ← htop]
    refine Submodule.span_mono ?_
    rintro _ ⟨k, rfl⟩
    rcases R.sink_cover j hsink k with ⟨e', hdst, he'⟩
    exact ⟨e', hdst, by simp [vecE, he']⟩

/-- The minimum coding-subtree count is attained whenever the network has a reduced
subtree DAG. -/
theorem exists_reduced_subtree_dag_minimizer {N : ℕ} (𝒩 : MulticastNetwork N 3)
    (h : Nonempty (ReducedSubtreeDAGOf 𝒩)) :
    ∃ R : ReducedSubtreeDAGOf 𝒩, R.dag.k2 = k2Net 𝒩 := by
  obtain ⟨R⟩ := h
  exact Nat.sInf_mem (show { k : ℕ | ∃ R : ReducedSubtreeDAGOf 𝒩, R.dag.k2 = k }.Nonempty from
    ⟨R.dag.k2, R, rfl⟩)

/-! ### Lemma 1, Part (2): Vertex-Splitting Network Construction -/

section VertexSplitting

variable {N h : ℕ} (Γ : SubtreeDAG N h)

/-- Number of vertices in the vertex-splitting network `𝒩(Γ)`:
`0` is source `s`, `1 + 2*i` is `i_in`, `2 + 2*i` is `i_out`, `1 + 2*Γ.n + j` is sink `t_j`. -/
def splitNV : ℕ := 1 + 2 * Γ.n + N

def splitSrcV : Fin (splitNV Γ) := ⟨0, by unfold splitNV; omega⟩

def splitInV (i : Fin Γ.n) : Fin (splitNV Γ) :=
  ⟨1 + 2 * i.val, by unfold splitNV; omega⟩

def splitOutV (i : Fin Γ.n) : Fin (splitNV Γ) :=
  ⟨2 + 2 * i.val, by unfold splitNV; omega⟩

def splitSinkV (j : Fin N) : Fin (splitNV Γ) :=
  ⟨1 + 2 * Γ.n + j.val, by unfold splitNV; omega⟩

/-- Inductive edge descriptors for `𝒩(Γ)` so every edge has a clean tag. -/
inductive SplitEdge (Γ : SubtreeDAG N h) : Type
  | srcToIn (k : Fin h) : SplitEdge Γ
  | inToOut (i : Fin Γ.n) : SplitEdge Γ
  | parToIn (i : Fin Γ.n) (p : Fin Γ.n) (hp : p ∈ Γ.parents i) : SplitEdge Γ
  | outToSink (j : Fin N) (k : Fin h) : SplitEdge Γ
  deriving DecidableEq

def splitEdgeSrc : SplitEdge Γ → Fin (splitNV Γ)
  | .srcToIn _ => splitSrcV Γ
  | .inToOut i => splitInV Γ i
  | .parToIn _ p _ => splitOutV Γ p
  | .outToSink j k => splitOutV Γ (Γ.sinks j k)

def splitEdgeDst : SplitEdge Γ → Fin (splitNV Γ)
  | .srcToIn k => splitInV Γ ⟨k.val, lt_of_lt_of_le k.isLt Γ.hn⟩
  | .inToOut i => splitOutV Γ i
  | .parToIn i _ _ => splitInV Γ i
  | .outToSink j _ => splitSinkV Γ j

lemma splitEdge_lt (e : SplitEdge Γ) : splitEdgeSrc Γ e < splitEdgeDst Γ e := by
  cases e with
  | srcToIn k =>
    simp [splitEdgeSrc, splitEdgeDst, splitSrcV, splitInV, Fin.lt_def]
  | inToOut i =>
    simp [splitEdgeSrc, splitEdgeDst, splitInV, splitOutV, Fin.lt_def]
  | parToIn i p hp =>
    have hlt : p.val < i.val := Γ.parents_lt i p hp
    simp only [splitEdgeSrc, splitEdgeDst, splitOutV, splitInV, Fin.lt_def]
    omega
  | outToSink j k =>
    have hlt := (Γ.sinks j k).isLt
    simp only [splitEdgeSrc, splitEdgeDst, splitOutV, splitSinkV, Fin.lt_def]
    omega

/-- Explicit list of all `SplitEdge Γ` elements (no duplicate elements). -/
noncomputable def allSplitEdges : List (SplitEdge Γ) :=
  (List.finRange h).map SplitEdge.srcToIn ++
  (List.finRange Γ.n).map SplitEdge.inToOut ++
  (List.finRange Γ.n).flatMap (fun i =>
    (Γ.parents i).attach.toList.map fun p => SplitEdge.parToIn i p.1 p.2) ++
  (List.finRange N).flatMap (fun j =>
    (List.finRange h).map fun k => SplitEdge.outToSink j k)

lemma mem_allSplitEdges (e : SplitEdge Γ) : e ∈ allSplitEdges Γ := by
  cases e with
  | srcToIn k =>
    simp [allSplitEdges]
  | inToOut i =>
    simp [allSplitEdges]
  | parToIn i p hp =>
    simp only [allSplitEdges, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and]
    left; right
    refine ⟨i, ⟨p, hp⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
  | outToSink j k =>
    simp only [allSplitEdges, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and]
    right
    exact ⟨j, k, rfl⟩

lemma nodup_allSplitEdges : (allSplitEdges Γ).Nodup := by
  unfold allSplitEdges
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact (List.nodup_finRange h).map (fun _ _ h => by cases h; rfl)
  · exact (List.nodup_finRange Γ.n).map (fun _ _ h => by cases h; rfl)
  · intro x hx y hy hxy; simp at hx hy; rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩; cases hxy
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => (Finset.nodup_toList _).map (fun a b hab => Subtype.ext (by injection hab)), ?_⟩
    exact (List.nodup_finRange Γ.n).pairwise_of_forall_ne fun i _ j _ hne e he₁ he₂ => by
      simp only [List.mem_map] at he₁ he₂
      rcases he₁ with ⟨a, _, rfl⟩
      rcases he₂ with ⟨b, _, h2⟩
      injection h2 with h_ij
      exact hne h_ij.symm
  · intro x hx y hy hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    rcases hy with ⟨_, _, _, _, rfl⟩
    rcases hx with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases hxy <;> cases h1
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_finRange h).map (fun a b hab => by cases hab; rfl), ?_⟩
    exact (List.nodup_finRange N).pairwise_of_forall_ne fun j₁ _ j₂ _ hne e he₁ he₂ => by
      simp only [List.mem_map] at he₁ he₂
      rcases he₁ with ⟨_, _, rfl⟩
      rcases he₂ with ⟨_, _, h2⟩
      cases h2
      exact hne rfl
  · intro x hx y hy hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    rcases hy with ⟨_, _, _, _, rfl⟩
    rcases hx with (⟨_, _, h1⟩ | ⟨_, _, h1⟩) | ⟨_, _, _, _, h1⟩ <;> cases hxy <;> cases h1

/-- The underlying `AcyclicMultigraph` of `𝒩(Γ)`. -/
noncomputable def splitGraph : AcyclicMultigraph where
  nV := splitNV Γ
  nE := (allSplitEdges Γ).length
  src e := splitEdgeSrc Γ ((allSplitEdges Γ)[e.val]'e.isLt)
  dst e := splitEdgeDst Γ ((allSplitEdges Γ)[e.val]'e.isLt)
  acyclic e := splitEdge_lt Γ ((allSplitEdges Γ)[e.val]'e.isLt)

/-- Convert a `SplitEdge Γ` into an edge index `Fin (splitGraph Γ).nE`. -/
noncomputable def splitEdgeIdx (e : SplitEdge Γ) : Fin (splitGraph Γ).nE :=
  ⟨(allSplitEdges Γ).idxOf e, List.idxOf_lt_length_iff.mpr (mem_allSplitEdges Γ e)⟩

@[simp] lemma allSplitEdges_get_splitEdgeIdx (e : SplitEdge Γ) :
    (allSplitEdges Γ)[(splitEdgeIdx Γ e).val]'(splitEdgeIdx Γ e).isLt = e := by
  simp [splitEdgeIdx]

@[simp] lemma splitGraph_src_idx (e : SplitEdge Γ) :
    (splitGraph Γ).src (splitEdgeIdx Γ e) = splitEdgeSrc Γ e := by
  change splitEdgeSrc Γ ((allSplitEdges Γ)[(splitEdgeIdx Γ e).val]'(splitEdgeIdx Γ e).isLt) = _
  rw [allSplitEdges_get_splitEdgeIdx]

@[simp] lemma splitGraph_dst_idx (e : SplitEdge Γ) :
    (splitGraph Γ).dst (splitEdgeIdx Γ e) = splitEdgeDst Γ e := by
  change splitEdgeDst Γ ((allSplitEdges Γ)[(splitEdgeIdx Γ e).val]'(splitEdgeIdx Γ e).isLt) = _
  rw [allSplitEdges_get_splitEdgeIdx]

lemma splitEdgeIdx_injective : Function.Injective (splitEdgeIdx Γ) := by
  intro e₁ e₂ h
  have h1 := allSplitEdges_get_splitEdgeIdx Γ e₁
  have h2 := allSplitEdges_get_splitEdgeIdx Γ e₂
  rw [h] at h1
  exact h1.symm.trans h2

lemma isEdgePath_append {G : AcyclicMultigraph} {u v w : Fin G.nV} {p q : List (Fin G.nE)}
    (hp : IsEdgePath G u v p) (hq : IsEdgePath G v w q) :
    IsEdgePath G u w (p ++ q) := by
  induction p generalizing u with
  | nil =>
    simp only [IsEdgePath] at hp
    simpa [hp] using hq
  | cons e es ih =>
    rcases hp with ⟨hsrc, hrest⟩
    exact ⟨hsrc, ih hrest⟩

/-- Lift a vertex path `L` from `S` to `v` in `Γ` to an edge path from `splitSrcV` to
`splitOutV v` in `splitGraph Γ`, tracking that every edge's target vertex lies in `L`. -/
lemma exists_liftVertexPath {v : Fin Γ.n} {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ v L) :
    ∃ edgePath : List (Fin (splitGraph Γ).nE),
      IsEdgePath (splitGraph Γ) (splitSrcV Γ) (splitOutV Γ v) edgePath ∧
      ∀ e ∈ edgePath, ∃ x ∈ L,
        (∃ hx : x.val < h, e = splitEdgeIdx Γ (.srcToIn ⟨x.val, hx⟩)) ∨
        e = splitEdgeIdx Γ (.inToOut x) ∨
        (∃ p hp, e = splitEdgeIdx Γ (.parToIn x p hp)) := by
  induction hL with
  | source s hs =>
    refine ⟨[splitEdgeIdx Γ (.srcToIn ⟨s.val, hs⟩), splitEdgeIdx Γ (.inToOut s)], ?_, ?_⟩
    · simp only [IsEdgePath, splitGraph_src_idx, splitGraph_dst_idx, splitEdgeSrc, splitEdgeDst]
      exact ⟨rfl, rfl, rfl⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨s, by simp, Or.inl ⟨hs, rfl⟩⟩
      · exact ⟨s, by simp, Or.inr (Or.inl rfl)⟩
  | step hL' huv ih =>
    rename_i u w L'
    rcases ih with ⟨ep, hep, hmem⟩
    refine ⟨ep ++ [splitEdgeIdx Γ (.parToIn w u huv), splitEdgeIdx Γ (.inToOut w)], ?_, ?_⟩
    · refine isEdgePath_append hep ?_
      simp only [IsEdgePath, splitGraph_src_idx, splitGraph_dst_idx, splitEdgeSrc, splitEdgeDst]
      exact ⟨rfl, rfl, rfl⟩
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · rcases hmem e he with ⟨x, hx, hd⟩
        exact ⟨x, List.mem_append_left _ hx, hd⟩
      · exact ⟨w, by simp, Or.inr (Or.inr ⟨u, huv, rfl⟩)⟩
      · exact ⟨w, by simp, Or.inr (Or.inl rfl)⟩

lemma splitEdgeIdx_ne_of_vertex_ne {x y : Fin Γ.n} (hxy : x ≠ y)
    {e₁ e₂ : Fin (splitGraph Γ).nE}
    (h₁ : (∃ hx : x.val < h, e₁ = splitEdgeIdx Γ (.srcToIn ⟨x.val, hx⟩)) ∨
      e₁ = splitEdgeIdx Γ (.inToOut x) ∨
      (∃ p hp, e₁ = splitEdgeIdx Γ (.parToIn x p hp)))
    (h₂ : (∃ hy : y.val < h, e₂ = splitEdgeIdx Γ (.srcToIn ⟨y.val, hy⟩)) ∨
      e₂ = splitEdgeIdx Γ (.inToOut y) ∨
      (∃ p hp, e₂ = splitEdgeIdx Γ (.parToIn y p hp))) :
    e₁ ≠ e₂ := by
  intro heq
  rcases h₁ with ⟨hx, rfl⟩ | rfl | ⟨p₁, hp₁, rfl⟩ <;>
  rcases h₂ with ⟨hy, h2⟩ | h2 | ⟨p₂, hp₂, h2⟩
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2)
    have h4 : (⟨x.val, hx⟩ : Fin h) = ⟨y.val, hy⟩ := by injection h3
    exact hxy (Fin.ext (Fin.mk.inj h4))
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); exact hxy (by injection h3)
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); cases h3
  · have h3 := splitEdgeIdx_injective Γ (heq.trans h2); exact hxy (by injection h3)

/-- The explicit multicast network `𝒩(Γ)` constructed from a subtree DAG `Γ` whose sinks each
admit `h` vertex-disjoint paths from `S`. -/
noncomputable def splitNetwork
    (hdisj : ∀ j : Fin N, HasVertexDisjointPaths Γ (Γ.sinkSet j) h) :
    MulticastNetwork N h where
  graph := splitGraph Γ
  source := splitSrcV Γ
  sinks := splitSinkV Γ
  minCut := fun j => by
    right
    rcases hdisj j with ⟨endpt, paths, hend, hpath, hpdisj⟩
    have hidx : ∀ k : Fin h, ∃ k' : Fin h, Γ.sinks j k' = endpt k := by
      intro k
      have hk := hend k
      simp only [SubtreeDAG.sinkSet, Finset.mem_image, Finset.mem_univ, true_and] at hk
      exact hk
    choose idx hidx using hidx
    have hend_inj : Function.Injective endpt := by
      intro k₁ k₂ heq
      by_contra hne
      have h1 := (hpath k₁).mem_last
      have h2 := (hpath k₂).mem_last
      rw [← heq] at h2
      exact hpdisj k₁ k₂ hne h1 h2
    have hidx_inj : Function.Injective idx := by
      intro k₁ k₂ heq
      apply hend_inj
      rw [← hidx k₁, ← hidx k₂, heq]
    have hlift : ∀ k : Fin h, ∃ ep, IsEdgePath (splitGraph Γ) (splitSrcV Γ) (splitOutV Γ (endpt k)) ep ∧
        ∀ e ∈ ep, ∃ x ∈ paths k,
          (∃ hx : x.val < h, e = splitEdgeIdx Γ (.srcToIn ⟨x.val, hx⟩)) ∨
          e = splitEdgeIdx Γ (.inToOut x) ∨
          (∃ p hp, e = splitEdgeIdx Γ (.parToIn x p hp)) :=
      fun k => exists_liftVertexPath Γ (hpath k)
    choose ep hep hep_mem using hlift
    refine ⟨fun k => ep k ++ [splitEdgeIdx Γ (.outToSink j (idx k))], ?_, ?_⟩
    · intro k
      refine isEdgePath_append (hep k) ?_
      simp only [IsEdgePath, splitGraph_src_idx, splitGraph_dst_idx, splitEdgeSrc, splitEdgeDst, hidx k]
      exact ⟨rfl, rfl⟩
    · intro k₁ k₂ hne e he₁ he₂
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rcases he₁ with he₁ | rfl <;> rcases he₂ with he₂ | h2
      · rcases hep_mem k₁ e he₁ with ⟨x₁, hx₁, hd₁⟩
        rcases hep_mem k₂ e he₂ with ⟨x₂, hx₂, hd₂⟩
        have hxy : x₁ ≠ x₂ := fun h => hpdisj k₁ k₂ hne hx₁ (h ▸ hx₂)
        exact splitEdgeIdx_ne_of_vertex_ne Γ hxy hd₁ hd₂ rfl
      · rcases hep_mem k₁ e he₁ with ⟨_, _, hd₁⟩
        rcases hd₁ with ⟨_, h1⟩ | h1 | ⟨_, _, h1⟩
        · have := splitEdgeIdx_injective Γ (h1.symm.trans h2); cases this
        · have := splitEdgeIdx_injective Γ (h1.symm.trans h2); cases this
        · have := splitEdgeIdx_injective Γ (h1.symm.trans h2); cases this
      · rcases hep_mem k₂ _ he₂ with ⟨_, _, hd₂⟩
        rcases hd₂ with ⟨_, h1⟩ | h1 | ⟨_, _, h1⟩
        · have := splitEdgeIdx_injective Γ h1; cases this
        · have := splitEdgeIdx_injective Γ h1; cases this
        · have := splitEdgeIdx_injective Γ h1; cases this
      · have h3 := splitEdgeIdx_injective Γ h2
        have h4 : idx k₁ = idx k₂ := by injection h3
        exact hne (hidx_inj h4)

/-- **Lemma 1(2)** (`lem:equiv`): `splitNetwork Γ hdisj` admits a scalar linear code over `F`
if and only if `Γ` admits a normalized nowhere-zero vector assignment over `F`. -/
theorem lemma1_part2 {N h : ℕ} (hN : 1 ≤ N) (Γ : SubtreeDAG N h)
    (hdisj : ∀ j : Fin N, HasVertexDisjointPaths Γ (Γ.sinkSet j) h)
    (F : Type*) [Field F] :
    IsSolvableOver (splitNetwork Γ hdisj) F ↔ Nonempty (NormalizedSubtreeAssignment Γ F) := by
  classical
  constructor
  · rintro ⟨C⟩
    -- Extract the vector u i on edge i_in → i_out
    let u : Fin Γ.n → (Fin h → F) := fun i => C.vec (splitEdgeIdx Γ (.inToOut i))
    -- Helper: every edge whose src is splitOutV i carries a scalar multiple of u i
    have hout_span : ∀ e : Fin (splitGraph Γ).nE, ∀ i : Fin Γ.n,
        (splitGraph Γ).src e = splitOutV Γ i →
        C.vec e ∈ Submodule.span F ({u i} : Set (Fin h → F)) := by
      intro e i hsrc
      have hne : (splitNetwork Γ hdisj).graph.src e ≠ (splitNetwork Γ hdisj).source := by
        change (splitGraph Γ).src e ≠ splitSrcV Γ
        rw [hsrc]; intro h; have := congr_arg Fin.val h; simp [splitOutV, splitSrcV] at this
      have hmem := C.localSpan e hne
      simp only [splitNetwork] at hmem
      rw [hsrc] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨e', hdst', rfl⟩
      have he' : (allSplitEdges Γ)[e'.val]'e'.isLt = .inToOut i := by
        change splitEdgeDst Γ ((allSplitEdges Γ)[e'.val]'e'.isLt) = splitOutV Γ i at hdst'
        cases hce : (allSplitEdges Γ)[e'.val]'e'.isLt with
        | srcToIn k =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV, splitOutV] at this; omega
        | inToOut i' =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitOutV] at this
          exact congr_arg SplitEdge.inToOut (Fin.ext (by omega))
        | parToIn i' p hp =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV, splitOutV] at this; omega
        | outToSink j k =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitSinkV, splitOutV] at this
          have := i.isLt; omega
      have he'_eq : e' = splitEdgeIdx Γ (.inToOut i) := by
        apply Fin.ext
        have hnodup := nodup_allSplitEdges Γ
        have h1 := allSplitEdges_get_splitEdgeIdx Γ (.inToOut i)
        have := List.Nodup.getElem_inj_iff hnodup |>.mp (he'.trans h1.symm)
        exact this
      simp only [u, he'_eq, Set.mem_singleton_iff]
    -- Local span for u at every non-source i ≥ h
    have hu_span : ∀ i : Fin Γ.n, h ≤ i.val →
        u i ∈ Submodule.span F (u '' (Γ.parents i : Set (Fin Γ.n))) := by
      intro i hi
      have hsrc_ne : (splitNetwork Γ hdisj).graph.src (splitEdgeIdx Γ (.inToOut i)) ≠
          (splitNetwork Γ hdisj).source := by
        change (splitGraph Γ).src (splitEdgeIdx Γ (.inToOut i)) ≠ splitSrcV Γ
        rw [splitGraph_src_idx]; intro h; have := congr_arg Fin.val h; simp [splitEdgeSrc, splitInV, splitSrcV] at this
      have hmem := C.localSpan (splitEdgeIdx Γ (.inToOut i)) hsrc_ne
      simp only [splitNetwork, splitGraph_src_idx, splitEdgeSrc] at hmem
      have hsub : C.vec '' inEdges (splitGraph Γ) (splitInV Γ i) ⊆
          (Submodule.span F (u '' (Γ.parents i : Set (Fin Γ.n))) : Set (Fin h → F)) := by
        rintro _ ⟨e', hdst', rfl⟩
        change splitEdgeDst Γ ((allSplitEdges Γ)[e'.val]'e'.isLt) = splitInV Γ i at hdst'
        cases hce : (allSplitEdges Γ)[e'.val]'e'.isLt with
        | srcToIn k =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV] at this
          have := k.isLt; omega
        | inToOut i' =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitOutV, splitInV] at this; omega
        | parToIn i' p hp =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV] at this
          have hi' : i' = i := Fin.ext (by omega)
          subst hi'
          have hsrc' : (splitGraph Γ).src e' = splitOutV Γ p := by
            change splitEdgeSrc Γ ((allSplitEdges Γ)[e'.val]'e'.isLt) = _; rw [hce]; rfl
          have h1 := hout_span e' p hsrc'
          refine Submodule.span_mono ?_ h1
          rintro _ rfl
          exact ⟨p, hp, rfl⟩
        | outToSink j k =>
          rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitSinkV, splitInV] at this
          have := i.isLt; omega
      exact Submodule.span_le.mpr hsub hmem
    -- Every sink j has u (Γ.sinks j ·) spanning ⊤, hence linearly independent
    have hu_sink_span : ∀ j : Fin N,
        Submodule.span F (Set.range fun k : Fin h => u (Γ.sinks j k)) = ⊤ := by
      intro j
      have hne : (splitNetwork Γ hdisj).sinks j ≠ (splitNetwork Γ hdisj).source := by
        change splitSinkV Γ j ≠ splitSrcV Γ
        intro h; have := congr_arg Fin.val h; simp [splitSinkV, splitSrcV] at this
      have hdec := C.sinkDecode j hne
      simp only [splitNetwork] at hdec
      rw [eq_top_iff, ← hdec]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e', hdst', rfl⟩
      change splitEdgeDst Γ ((allSplitEdges Γ)[e'.val]'e'.isLt) = splitSinkV Γ j at hdst'
      cases hce : (allSplitEdges Γ)[e'.val]'e'.isLt with
      | srcToIn k =>
        rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV, splitSinkV] at this
        have := k.isLt; have := Γ.hn; omega
      | inToOut i' =>
        rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitOutV, splitSinkV] at this
        have := i'.isLt; omega
      | parToIn i' p hp =>
        rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitInV, splitSinkV] at this
        have := i'.isLt; omega
      | outToSink j' k =>
        rw [hce] at hdst'; have := congr_arg Fin.val hdst'; simp [splitEdgeDst, splitSinkV] at this
        have hj' : j' = j := Fin.ext (by omega)
        subst hj'
        have hsrc' : (splitGraph Γ).src e' = splitOutV Γ (Γ.sinks j' k) := by
          change splitEdgeSrc Γ ((allSplitEdges Γ)[e'.val]'e'.isLt) = _; rw [hce]; rfl
        have h1 := hout_span e' (Γ.sinks j' k) hsrc'
        refine Submodule.span_mono ?_ h1
        rintro _ rfl
        exact ⟨k, rfl⟩
    -- Helper: any family f : Fin h → (Fin h → F) spanning ⊤ is linearly independent
    have hli_of_span : ∀ f : Fin h → (Fin h → F),
        Submodule.span F (Set.range f) = ⊤ → LinearIndependent F f := by
      intro f hsp
      have hsurj : Function.Surjective (Fintype.linearCombination F f) := by
        rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hsp]
      have hinj : Function.Injective (Fintype.linearCombination F f) :=
        LinearMap.injective_iff_surjective.mpr hsurj
      exact Fintype.linearIndependent_iff.mpr fun g hg => by
        have h0 : Fintype.linearCombination F f g = Fintype.linearCombination F f 0 := by
          simpa [Fintype.linearCombination_apply] using hg
        exact congr_fun (hinj h0)
    -- Every u i lies in span of {u 0, ..., u (h-1)}
    let srcVec : Fin h → (Fin h → F) := fun k => u ⟨k.val, lt_of_lt_of_le k.isLt Γ.hn⟩
    have hu_in_src : ∀ i : Fin Γ.n, u i ∈ Submodule.span F (Set.range srcVec) := by
      intro i
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        by_cases hlt : i.val < h
        · apply Submodule.subset_span
          exact ⟨⟨i.val, hlt⟩, rfl⟩
        · have hmem := hu_span i (by omega)
          refine Submodule.span_le.mpr ?_ hmem
          rintro _ ⟨p, hp, rfl⟩
          exact ih p.val (by have := Γ.parents_lt i p hp; omega) p rfl
    -- Since N ≥ 1, sink 0 spans ⊤, so srcVec spans ⊤ and is a basis!
    have hsrc_span : Submodule.span F (Set.range srcVec) = ⊤ := by
      rw [eq_top_iff, ← hu_sink_span ⟨0, by omega⟩]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hu_in_src (Γ.sinks ⟨0, by omega⟩ k)
    have hsrc_li : LinearIndependent F srcVec := hli_of_span srcVec hsrc_span
    let B : Module.Basis (Fin h) F (Fin h → F) := Module.Basis.mk hsrc_li (le_of_eq hsrc_span.symm)
    -- Apply basis change equiv B.equivFun : (Fin h → F) ≃ₗ[F] (Fin h → F)
    let M : (Fin h → F) ≃ₗ[F] (Fin h → F) := B.equivFun
    let w : Fin Γ.n → (Fin h → F) := fun i => M (u i)
    have hw_src : ∀ k : Fin h, w ⟨k.val, lt_of_lt_of_le k.isLt Γ.hn⟩ = Pi.single k 1 := by
      intro k
      ext j
      change B.equivFun (srcVec k) j = (Pi.single k (1 : F) : Fin h → F) j
      have hBk : srcVec k = B k := by simp [B]
      rw [hBk, Module.Basis.equivFun_self]
      simp [Pi.single_apply, eq_comm]
    have hw_span : ∀ i : Fin Γ.n, h ≤ i.val →
        w i ∈ Submodule.span F (w '' (Γ.parents i : Set (Fin Γ.n))) := by
      intro i hi
      have h1 := hu_span i hi
      have h2 : M (u i) ∈ Submodule.map M.toLinearMap
          (Submodule.span F (u '' (Γ.parents i : Set (Fin Γ.n)))) := ⟨u i, h1, rfl⟩
      rw [Submodule.map_span, ← Set.image_comp] at h2
      exact h2
    have hw_sink_li : ∀ j : Fin N, LinearIndependent F (fun k : Fin h => w (Γ.sinks j k)) := by
      intro j
      exact (hli_of_span _ (hu_sink_span j)).map' M.toLinearMap M.ker
    -- Replace any zero w i (for i ≥ h) by an arbitrary parent's vector via strong recursion
    let v : Fin Γ.n → (Fin h → F) :=
      WellFounded.fix (InvImage.wf (fun i : Fin Γ.n => i.val) wellFounded_lt) fun i rec =>
        if w i ≠ 0 then w i
        else if hi : h ≤ i.val then
          let p := (Γ.parents_nonempty i hi).choose
          rec p (Γ.parents_lt i p (Γ.parents_nonempty i hi).choose_spec)
        else w i
    have hv_eq_of_ne : ∀ i, w i ≠ 0 → v i = w i := by
      intro i hne
      dsimp only [v]
      rw [WellFounded.fix_eq]
      simp [hne]
    have hv_eq_of_zero : ∀ i (hi : h ≤ i.val), w i = 0 →
        v i = v (Γ.parents_nonempty i hi).choose := by
      intro i hi hz
      dsimp only [v]
      rw [WellFounded.fix_eq]
      simp [hz, hi]
    have hv_ne_zero : ∀ i : Fin Γ.n, v i ≠ 0 := by
      intro i
      induction hi : i.val using Nat.strong_induction_on generalizing i with
      | ind m ih =>
        by_cases hw0 : w i = 0
        · by_cases hi' : h ≤ i.val
          · rw [hv_eq_of_zero i hi' hw0]
            exact ih _ (by have := Γ.parents_lt i _ (Γ.parents_nonempty i hi').choose_spec; omega) _ rfl
          · exfalso
            have hlt : i.val < h := by omega
            have := hw_src ⟨i.val, hlt⟩
            have hi'' : (⟨i.val, lt_of_lt_of_le hlt Γ.hn⟩ : Fin Γ.n) = i := Fin.ext rfl
            rw [hi''] at this
            rw [this] at hw0
            have h1 := congr_fun hw0 ⟨i.val, hlt⟩
            simp at h1
        · rw [hv_eq_of_ne i hw0]
          exact hw0
    refine ⟨⟨⟨v, hv_ne_zero, ?_, ?_⟩, ?_⟩⟩
    · intro i hi
      by_cases hw0 : w i = 0
      · rw [hv_eq_of_zero i hi hw0]
        apply Submodule.subset_span
        exact ⟨_, (Γ.parents_nonempty i hi).choose_spec, rfl⟩
      · rw [hv_eq_of_ne i hw0]
        have hmem := hw_span i hi
        rw [Finsupp.mem_span_image_iff_linearCombination] at hmem ⊢
        rcases hmem with ⟨l, hl, heq⟩
        -- Zero out coordinates where w p = 0
        let l' : (Fin Γ.n) →₀ F := l.filter (fun p => w p ≠ 0)
        refine ⟨l', ?_, ?_⟩
        · rw [Finsupp.mem_supported] at hl ⊢
          intro p hp
          apply hl
          simp only [l', Finsupp.mem_support_iff, Finsupp.filter_apply] at hp ⊢
          by_cases hwp : w p ≠ 0 <;> simp_all
        · rw [← heq]
          simp only [Finsupp.linearCombination_apply, Finsupp.sum]
          have hsub : l'.support ⊆ l.support := by
            intro p hp
            simp only [l', Finsupp.mem_support_iff, Finsupp.filter_apply] at hp ⊢
            by_cases hwp : w p ≠ 0 <;> simp_all
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hwp : w p = 0
            · have : l' p = 0 := by simp [l', Finsupp.filter_apply, hwp]
              rw [this, hwp, zero_smul, smul_zero]
            · have : l' p = l p := by simp [l', Finsupp.filter_apply, hwp]
              rw [this, hv_eq_of_ne p hwp]
          · intro p _ hp'
            rw [Finsupp.notMem_support_iff] at hp'
            rw [hp', zero_smul]
    · intro j
      have hli := hw_sink_li j
      have heq : (fun k : Fin h => v (Γ.sinks j k)) = (fun k : Fin h => w (Γ.sinks j k)) :=
        funext fun k => hv_eq_of_ne (Γ.sinks j k) (hli.ne_zero k)
      rw [heq]
      exact hli
    · intro k
      have hne : w ⟨k.val, lt_of_lt_of_le k.isLt Γ.hn⟩ ≠ 0 := by
        rw [hw_src k]
        intro h0
        have := congr_fun h0 k
        simp at this
      exact (hv_eq_of_ne _ hne).trans (hw_src k)
  · rintro ⟨A⟩
    -- Forward direction: construct ScalarLinearCode on splitNetwork from A
    let vecE : Fin (splitGraph Γ).nE → (Fin h → F) := fun e =>
      match (allSplitEdges Γ)[e.val]'e.isLt with
      | .srcToIn k => A.vec ⟨k.val, lt_of_lt_of_le k.isLt Γ.hn⟩
      | .inToOut i => A.vec i
      | .parToIn _ p _ => A.vec p
      | .outToSink j k => A.vec (Γ.sinks j k)
    refine ⟨⟨vecE, ?_, ?_⟩⟩
    · intro (e : Fin (splitGraph Γ).nE) hsrc
      have hsrc' : (splitGraph Γ).src e = splitEdgeSrc Γ ((allSplitEdges Γ)[e.val]'e.isLt) := rfl
      cases hce : (allSplitEdges Γ)[e.val]'e.isLt with
      | srcToIn k =>
        exfalso; apply hsrc; change (splitGraph Γ).src e = splitSrcV Γ; rw [hsrc', hce]; rfl
      | inToOut i =>
        have hve : vecE e = A.vec i := by dsimp only [vecE]; rw [hce]
        rw [hve]
        by_cases hi : i.val < h
        · apply Submodule.subset_span
          refine ⟨splitEdgeIdx Γ (.srcToIn ⟨i.val, hi⟩), ?_, ?_⟩
          · change (splitGraph Γ).dst (splitEdgeIdx Γ (.srcToIn ⟨i.val, hi⟩)) = (splitGraph Γ).src e
            rw [splitGraph_dst_idx, hsrc', hce]; rfl
          · dsimp only [vecE]; rw [allSplitEdges_get_splitEdgeIdx]
        · have hmem := A.localSpan i (by omega)
          refine Submodule.span_mono ?_ hmem
          rintro _ ⟨p, hp, rfl⟩
          refine ⟨splitEdgeIdx Γ (.parToIn i p hp), ?_, ?_⟩
          · change (splitGraph Γ).dst (splitEdgeIdx Γ (.parToIn i p hp)) = (splitGraph Γ).src e
            rw [splitGraph_dst_idx, hsrc', hce]; rfl
          · dsimp only [vecE]; rw [allSplitEdges_get_splitEdgeIdx]
      | parToIn i p hp =>
        have hve : vecE e = A.vec p := by dsimp only [vecE]; rw [hce]
        rw [hve]
        apply Submodule.subset_span
        refine ⟨splitEdgeIdx Γ (.inToOut p), ?_, ?_⟩
        · change (splitGraph Γ).dst (splitEdgeIdx Γ (.inToOut p)) = (splitGraph Γ).src e
          rw [splitGraph_dst_idx, hsrc', hce]; rfl
        · dsimp only [vecE]; rw [allSplitEdges_get_splitEdgeIdx]
      | outToSink j k =>
        have hve : vecE e = A.vec (Γ.sinks j k) := by dsimp only [vecE]; rw [hce]
        rw [hve]
        apply Submodule.subset_span
        refine ⟨splitEdgeIdx Γ (.inToOut (Γ.sinks j k)), ?_, ?_⟩
        · change (splitGraph Γ).dst (splitEdgeIdx Γ (.inToOut (Γ.sinks j k))) = (splitGraph Γ).src e
          rw [splitGraph_dst_idx, hsrc', hce]; rfl
        · dsimp only [vecE]; rw [allSplitEdges_get_splitEdgeIdx]
    · intro j _
      have hli := A.sinkIndep j
      have htop : Submodule.span F (Set.range fun k : Fin h => A.vec (Γ.sinks j k)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli, Module.finrank_pi, Fintype.card_fin]
      rw [eq_top_iff, ← htop]
      refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      refine ⟨splitEdgeIdx Γ (.outToSink j k), ?_, ?_⟩
      · change (splitGraph Γ).dst (splitEdgeIdx Γ (.outToSink j k)) = splitSinkV Γ j
        rw [splitGraph_dst_idx]; rfl
      · dsimp only [vecE]; rw [allSplitEdges_get_splitEdgeIdx]

/-- Lemma 1(2) stated with the printed vertex-cut hypothesis. The cited directed set
version of Menger's theorem supplies the paths used by the explicit split network. -/
theorem lemma1_part2_of_kappa {N h : ℕ} (menger : DirectedVertexMengerInput)
    (hN : 1 ≤ N) (Γ : SubtreeDAG N h)
    (hkappa : ∀ j, kappa Γ (Γ.sinkSet j) = h) (F : Type*) [Field F] :
    let disjoint : ∀ j, HasVertexDisjointPaths Γ (Γ.sinkSet j) h :=
      fun j => by simpa only [hkappa j] using menger.paths Γ (Γ.sinkSet j)
    IsSolvableOver (splitNetwork Γ disjoint) F ↔ Nonempty (NormalizedSubtreeAssignment Γ F) := by
  dsimp only
  exact lemma1_part2 hN Γ _ F

end VertexSplitting

/-! ### Lemma 2: Submodularity of Vertex-Cut Connectivity -/

/-- **Lemma 2(1)** (`lem:submod`): For every non-source vertex `u`,
`κ(parents u ∪ {u}) = κ(parents u)`. -/
theorem lemma2_part1 {N h : ℕ} (Γ : SubtreeDAG N h) (u : Fin Γ.n) (hu : h ≤ u.val) :
    kappa Γ (Γ.parents u ∪ {u}) = kappa Γ (Γ.parents u) := by
  apply le_antisymm
  · rcases exists_min_vertexCut Γ (Γ.parents u) with ⟨C, hC, hcard⟩
    rw [← hcard]
    apply kappa_le_of_isVertexCut
    intro x hx L hL
    simp only [Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hC x hx L hL
    · cases hL with
      | source s hs => omega
      | step hL' hpu =>
        rcases hC _ hpu _ hL' with ⟨c, hcC, hcL'⟩
        exact ⟨c, hcC, List.mem_append_left _ hcL'⟩
  · exact kappa_mono Γ Finset.subset_union_left

/-- Once all non-source vertices have at least two distinct parents, removing at most
one vertex cannot disconnect any other vertex from the sources. In particular each
non-source input set has vertex connectivity at least two. -/
theorem two_le_kappa_parents_of_two_parents {N h : ℕ} (Γ : SubtreeDAG N h)
    (hparents : ∀ v : Fin Γ.n, h ≤ v.val → 2 ≤ (Γ.parents v).card)
    (u : Fin Γ.n) (hu : h ≤ u.val) : 2 ≤ kappa Γ (Γ.parents u) := by
  obtain ⟨C, hcut, hcard⟩ := exists_min_vertexCut Γ (Γ.parents u)
  by_contra! hsmall
  have houtside (v : Fin Γ.n) (hv : h ≤ v.val) : ∃ p ∈ Γ.parents v, p ∉ C := by
    by_contra! hsub
    have hle := Finset.card_le_card (show Γ.parents v ⊆ C from hsub)
    have := hparents v hv
    omega
  have hpath (v : Fin Γ.n) (hv : v ∉ C) :
      ∃ L, VertexPathFromS Γ v L ∧ ∀ x ∈ L, x ∉ C := by
    induction hv' : v.val using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hsource : v.val < h
      · exact ⟨[v], .source v hsource, by simpa⟩
      · obtain ⟨p, hp, hpC⟩ := houtside v (by omega)
        have hp_lt : p.val < n := hv' ▸ Γ.parents_lt v p hp
        obtain ⟨L, hL, hLC⟩ := ih _ hp_lt p hpC rfl
        refine ⟨L ++ [v], .step hL hp, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hLC x hx
        · rw [List.mem_singleton.mp hx]
          exact hv
  obtain ⟨p, hp, hpC⟩ := houtside u hu
  obtain ⟨L, hL, hLC⟩ := hpath p hpC
  obtain ⟨x, hxC, hxL⟩ := hcut p hp L hL
  exact hLC x hxL hxC

/-- Reachable vertices from `S` via a directed path disjoint from `C`. -/
def ReachableAvoiding {N h : ℕ} (Γ : SubtreeDAG N h) (C : Finset (Fin Γ.n))
    (v : Fin Γ.n) : Prop :=
  ∃ L, VertexPathFromS Γ v L ∧ ∀ c ∈ C, c ∉ L

/-- Helper: splitting a path `L` at a vertex `v ∈ L` into a prefix path to `v` and a suffix
walk from `v` to the endpoint. -/
lemma vertexPath_first_in_cut {N h : ℕ} {Γ : SubtreeDAG N h} {C : Finset (Fin Γ.n)}
    {x : Fin Γ.n} {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ x L)
    (hmeet : ∃ c ∈ C, c ∈ L) :
    ∃ v ∈ C, v ∈ L ∧ ∃ Lpre, VertexPathFromS Γ v Lpre ∧
      (∀ z ∈ Lpre, z ∈ L) ∧ (∀ c ∈ C, c ∈ Lpre → c = v) := by
  induction hL with
  | source s hs =>
    rcases hmeet with ⟨c, hcC, hcL⟩
    simp only [List.mem_singleton] at hcL
    subst hcL
    exact ⟨c, hcC, by simp, [c], .source c hs, fun z hz => hz, fun c' _ hc => by simpa using hc⟩
  | step hL' huv ih =>
    rename_i u w L'
    by_cases hpre : ∃ c ∈ C, c ∈ L'
    · rcases ih hpre with ⟨v, hvC, hvL', Lpre, hLpre, hsub, huniq⟩
      exact ⟨v, hvC, List.mem_append_left _ hvL', Lpre, hLpre,
        fun z hz => List.mem_append_left _ (hsub z hz), huniq⟩
    · push_neg at hpre
      rcases hmeet with ⟨c, hcC, hcL⟩
      simp only [List.mem_append, List.mem_singleton] at hcL
      rcases hcL with hcL' | rfl
      · exact absurd hcL' (hpre c hcC)
      · refine ⟨c, hcC, by simp, L' ++ [c], .step hL' huv, fun z hz => hz, ?_⟩
        intro c' hc'C hc'L
        simp only [List.mem_append, List.mem_singleton] at hc'L
        rcases hc'L with hc'L' | rfl
        · exact absurd hc'L' (hpre c' hc'C)
        · rfl

/-- Helper: given a path `L` to `x` meeting `C`, and assuming every vertex `v ∈ L ∩ C` is
reachable avoiding `C'`, we can splice a path avoiding `C'` to reach `x` avoiding `C'` if
no vertex of `L` after the last vertex in `C` lies in `C'`. In fact, we prove directly by
induction on `hL`: if `L` avoids `C₂ := (C_X \ A_Y) ∪ (C_Y \ A_X)`, then either `L` avoids
`C_X`, or `x` is reachable avoiding `C_Y`! -/
lemma splice_avoiding {N h : ℕ} {Γ : SubtreeDAG N h} {C_X C_Y : Finset (Fin Γ.n)}
    {x : Fin Γ.n} {L : List (Fin Γ.n)} (hL : VertexPathFromS Γ x L)
    (havoid : ∀ z ∈ L, (z ∈ C_X → ReachableAvoiding Γ C_Y z) ∧
      (z ∈ C_Y → ReachableAvoiding Γ C_X z)) :
    (∀ c ∈ C_X, c ∉ L) ∨ (∀ c ∈ C_Y, c ∉ L) ∨
      ReachableAvoiding Γ C_X x ∨ ReachableAvoiding Γ C_Y x := by
  induction hL with
  | source s hs =>
    by_cases hsX : s ∈ C_X
    · exact Or.inr (Or.inr (Or.inr ((havoid s (by simp)).1 hsX)))
    · exact Or.inl fun c hcC hcL => hsX (by simpa [List.mem_singleton.mp hcL] using hcC)
  | step hL' huv ih =>
    rename_i u w L'
    have havoid' : ∀ z ∈ L', (z ∈ C_X → ReachableAvoiding Γ C_Y z) ∧
        (z ∈ C_Y → ReachableAvoiding Γ C_X z) :=
      fun z hz => havoid z (List.mem_append_left _ hz)
    by_cases hwX : w ∈ C_X
    · exact Or.inr (Or.inr (Or.inr ((havoid w (by simp)).1 hwX)))
    · by_cases hwY : w ∈ C_Y
      · exact Or.inr (Or.inr (Or.inl ((havoid w (by simp)).2 hwY)))
      · rcases ih havoid' with h1 | h2 | ⟨Q, hQ, hQav⟩ | ⟨Q, hQ, hQav⟩
        · left
          intro c hcC hcL
          simp only [List.mem_append, List.mem_singleton] at hcL
          rcases hcL with hcL' | rfl
          · exact h1 c hcC hcL'
          · exact hwX hcC
        · right; left
          intro c hcC hcL
          simp only [List.mem_append, List.mem_singleton] at hcL
          rcases hcL with hcL' | rfl
          · exact h2 c hcC hcL'
          · exact hwY hcC
        · right; right; left
          refine ⟨Q ++ [w], .step hQ huv, ?_⟩
          intro c hcC hcQ
          simp only [List.mem_append, List.mem_singleton] at hcQ
          rcases hcQ with hcQ | rfl
          · exact hQav c hcC hcQ
          · exact hwX hcC
        · right; right; right
          refine ⟨Q ++ [w], .step hQ huv, ?_⟩
          intro c hcC hcQ
          simp only [List.mem_append, List.mem_singleton] at hcQ
          rcases hcQ with hcQ | rfl
          · exact hQav c hcC hcQ
          · exact hwY hcC

/-- **Lemma 2(2)** (`lem:submod`): Submodularity of vertex-cut connectivity:
`κ(X ∪ Y) + κ(X ∩ Y) ≤ κ(X) + κ(Y)`. -/
theorem lemma2_part2 {N h : ℕ} (Γ : SubtreeDAG N h) (X Y : Finset (Fin Γ.n)) :
    kappa Γ (X ∪ Y) + kappa Γ (X ∩ Y) ≤ kappa Γ X + kappa Γ Y := by
  classical
  rcases exists_min_vertexCut Γ X with ⟨C_X, hCX, hcardX⟩
  rcases exists_min_vertexCut Γ Y with ⟨C_Y, hCY, hcardY⟩
  let A_X : Finset (Fin Γ.n) := Finset.univ.filter (ReachableAvoiding Γ C_X)
  let A_Y : Finset (Fin Γ.n) := Finset.univ.filter (ReachableAvoiding Γ C_Y)
  have hAX_disj : ∀ z ∈ C_X, z ∉ A_X := by
    intro z hz hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨L, hL, hav⟩
    exact hav z hz hL.mem_last
  have hAY_disj : ∀ z ∈ C_Y, z ∉ A_Y := by
    intro z hz hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨L, hL, hav⟩
    exact hav z hz hL.mem_last
  let C1 : Finset (Fin Γ.n) := (C_X ∩ A_Y) ∪ (C_Y ∩ A_X) ∪ (C_X ∩ C_Y)
  let C2 : Finset (Fin Γ.n) := (C_X \ A_Y) ∪ (C_Y \ A_X)
  -- Cardinality identity: |C1| + |C2| = |C_X| + |C_Y|
  have hcard_eq : C1.card + C2.card = C_X.card + C_Y.card := by
    have h1 : C1 ∪ C2 = C_X ∪ C_Y := by
      ext z
      simp only [C1, C2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have h2 : C1 ∩ C2 = C_X ∩ C_Y := by
      ext z
      simp only [C1, C2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨(⟨hX, hAY⟩ | ⟨hY, hAX⟩) | ⟨hX, hY⟩, ⟨hX', hnAY⟩ | ⟨hY', hnAX⟩⟩
        · exact absurd hAY hnAY
        · exact ⟨hX, hY'⟩
        · exact ⟨hX', hY⟩
        · exact absurd hAX hnAX
        · exact ⟨hX, hY⟩
        · exact ⟨hX, hY⟩
      · rintro ⟨hX, hY⟩
        exact ⟨Or.inr ⟨hX, hY⟩, Or.inl ⟨hX, hAY_disj z hY⟩⟩
    have hu := Finset.card_union_add_card_inter C1 C2
    have hu' := Finset.card_union_add_card_inter C_X C_Y
    rw [h1, h2] at hu
    omega
  -- C1 separates S from X ∪ Y
  have hC1 : IsVertexCut Γ (X ∪ Y) C1 := by
    intro x hx L hL
    have hmeet : ∃ c ∈ C_X ∪ C_Y, c ∈ L := by
      rcases Finset.mem_union.mp hx with hxX | hxY
      · rcases hCX x hxX L hL with ⟨c, hc, hcL⟩
        exact ⟨c, Finset.mem_union_left _ hc, hcL⟩
      · rcases hCY x hxY L hL with ⟨c, hc, hcL⟩
        exact ⟨c, Finset.mem_union_right _ hc, hcL⟩
    rcases vertexPath_first_in_cut hL hmeet with ⟨v, hvU, hvL, Lpre, hLpre, _, huniq⟩
    refine ⟨v, ?_, hvL⟩
    simp only [C1, Finset.mem_union, Finset.mem_inter]
    by_cases hvX : v ∈ C_X
    · by_cases hvY : v ∈ C_Y
      · exact Or.inr ⟨hvX, hvY⟩
      · left; left
        refine ⟨hvX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Lpre, hLpre, ?_⟩⟩
        intro c hcY hcLpre
        have hcv : c = v := huniq c (Finset.mem_union_right _ hcY) hcLpre
        exact hvY (hcv ▸ hcY)
    · have hvY : v ∈ C_Y := (Finset.mem_union.mp hvU).resolve_left hvX
      left; right
      refine ⟨hvY, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Lpre, hLpre, ?_⟩⟩
      intro c hcX hcLpre
      have hcv : c = v := huniq c (Finset.mem_union_left _ hcX) hcLpre
      exact hvX (hcv ▸ hcX)
  -- C2 separates S from X ∩ Y
  have hC2 : IsVertexCut Γ (X ∩ Y) C2 := by
    intro x hx L hL
    rcases Finset.mem_inter.mp hx with ⟨hxX, hxY⟩
    by_contra hno
    push_neg at hno
    have havoid : ∀ z ∈ L, (z ∈ C_X → ReachableAvoiding Γ C_Y z) ∧
        (z ∈ C_Y → ReachableAvoiding Γ C_X z) := by
      intro z hzL
      constructor
      · intro hzX
        by_contra hnAY
        have hzC2 : z ∈ C2 := by
          simp only [C2, Finset.mem_union, Finset.mem_sdiff, A_Y, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inl ⟨hzX, hnAY⟩
        exact hno z hzC2 hzL
      · intro hzY
        by_contra hnAX
        have hzC2 : z ∈ C2 := by
          simp only [C2, Finset.mem_union, Finset.mem_sdiff, A_X, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨hzY, hnAX⟩
        exact hno z hzC2 hzL
    rcases splice_avoiding hL havoid with h1 | h2 | ⟨Q, hQ, hQav⟩ | ⟨Q, hQ, hQav⟩
    · rcases hCX x hxX L hL with ⟨c, hc, hcL⟩
      exact h1 c hc hcL
    · rcases hCY x hxY L hL with ⟨c, hc, hcL⟩
      exact h2 c hc hcL
    · rcases hCX x hxX Q hQ with ⟨c, hc, hcQ⟩
      exact hQav c hc hcQ
    · rcases hCY x hxY Q hQ with ⟨c, hc, hcQ⟩
      exact hQav c hc hcQ
  calc kappa Γ (X ∪ Y) + kappa Γ (X ∩ Y)
      ≤ C1.card + C2.card := Nat.add_le_add (kappa_le_of_isVertexCut hC1) (kappa_le_of_isVertexCut hC2)
    _ = C_X.card + C_Y.card := hcard_eq
    _ = kappa Γ X + kappa Γ Y := by rw [hcardX, hcardY]

/-! ### Gammoid-Matroid Corollaries of Lemma 2 -/

lemma kappa_insert_le_add_one {N h : ℕ} (Γ : SubtreeDAG N h) (x : Fin Γ.n) (X : Finset (Fin Γ.n)) :
    kappa Γ (insert x X) ≤ kappa Γ X + 1 := by
  rcases exists_min_vertexCut Γ X with ⟨C, hC, hcard⟩
  have hC' : IsVertexCut Γ (insert x X) (insert x C) := by
    intro y hy L hL
    rcases Finset.mem_insert.mp hy with rfl | hyX
    · exact ⟨y, Finset.mem_insert_self _ _, hL.mem_last⟩
    · rcases hC y hyX L hL with ⟨c, hcC, hcL⟩
      exact ⟨c, Finset.mem_insert_of_mem hcC, hcL⟩
  calc kappa Γ (insert x X) ≤ (insert x C).card := kappa_le_of_isVertexCut hC'
    _ ≤ C.card + 1 := Finset.card_insert_le _ _
    _ = kappa Γ X + 1 := by rw [hcard]

/-- If `κ(A ∪ B) > κ(B)`, then some single element `a ∈ A` already satisfies
`κ(insert a B) = κ(B) + 1` (by submodularity, Lemma 2(2)). -/
lemma exists_mem_kappa_insert_gt {N h : ℕ} (Γ : SubtreeDAG N h) (A B : Finset (Fin Γ.n))
    (hgt : kappa Γ B < kappa Γ (A ∪ B)) :
    ∃ a ∈ A, kappa Γ (insert a B) = kappa Γ B + 1 := by
  classical
  by_contra hno
  push_neg at hno
  have hle_single : ∀ a ∈ A, kappa Γ (insert a B) ≤ kappa Γ B := by
    intro a ha
    have h1 := kappa_insert_le_add_one Γ a B
    have h2 := hno a ha
    omega
  have hind : ∀ S : Finset (Fin Γ.n), S ⊆ A → kappa Γ (S ∪ B) ≤ kappa Γ B := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S haS ih =>
      intro hsub
      have hSsub : S ⊆ A := (Finset.subset_insert a S).trans hsub
      have haA : a ∈ A := hsub (Finset.mem_insert_self a S)
      have hsubm := lemma2_part2 Γ (S ∪ B) (insert a B)
      have hunion : (S ∪ B) ∪ insert a B = insert a S ∪ B := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinter : B ⊆ (S ∪ B) ∩ insert a B := by
        intro z hz; simp [hz]
      have hB_le : kappa Γ B ≤ kappa Γ ((S ∪ B) ∩ insert a B) := kappa_mono Γ hinter
      rw [hunion] at hsubm
      have h1 := ih hSsub
      have h2 := hle_single a haA
      omega
  exact absurd (hind A (Finset.Subset.refl A)) (not_le.mpr hgt)

/-- Parent-replacement lemma (used in Lemma 5 Case 1): if `w` is a non-source vertex and
`κ(insert w B) = κ(B) + 1`, then there exists `p ∈ parents w` such that
`κ(insert p B) = κ(B) + 1`. -/
lemma exists_parent_kappa_insert_eq {N h : ℕ} (Γ : SubtreeDAG N h) {w : Fin Γ.n}
    (hw : h ≤ w.val) (B : Finset (Fin Γ.n)) (hgt : kappa Γ B < kappa Γ (insert w B)) :
    ∃ p ∈ Γ.parents w, kappa Γ (insert p B) = kappa Γ B + 1 := by
  apply exists_mem_kappa_insert_gt Γ (Γ.parents w) B
  refine lt_of_lt_of_le hgt ?_
  -- Any cut separating S from parents w ∪ B also separates S from insert w B
  rcases exists_min_vertexCut Γ (Γ.parents w ∪ B) with ⟨C, hC, hcard⟩
  rw [← hcard]
  apply kappa_le_of_isVertexCut
  intro x hx L hL
  rcases Finset.mem_insert.mp hx with rfl | hxB
  · cases hL with
    | source s hs => omega
    | step hL' hpw =>
      rcases hC _ (Finset.mem_union_left _ hpw) _ hL' with ⟨c, hcC, hcL'⟩
      exact ⟨c, hcC, List.mem_append_left _ hcL'⟩
  · exact hC x (Finset.mem_union_right _ hxB) L hL

/-- Basis-selection lemma (used in Section III-A to pick 2 parents of each `u ∈ U_2` and
3 parents of each `w ∈ U_3`): if `k ≤ κ(X)`, then there exists `Y ⊆ X` with `Y.card = k`
and `κ(Y) = k`. -/
lemma exists_subset_kappa_eq {N h : ℕ} (Γ : SubtreeDAG N h) {X : Finset (Fin Γ.n)} {k : ℕ}
    (hk : k ≤ kappa Γ X) :
    ∃ Y ⊆ X, Y.card = k ∧ kappa Γ Y = k := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    have := kappa_le_card Γ ∅
    simpa using this
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨Y, hYX, hYcard, hYkap⟩
    have hgt : kappa Γ Y < kappa Γ (X ∪ Y) := by
      have : X ∪ Y = X := Finset.union_eq_left.mpr hYX
      rw [this, hYkap]
      exact hk
    rcases exists_mem_kappa_insert_gt Γ X Y hgt with ⟨a, haX, hakap⟩
    have haY : a ∉ Y := by
      intro hmem
      rw [Finset.insert_eq_of_mem hmem] at hakap
      omega
    refine ⟨insert a Y, Finset.insert_subset haX hYX, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem haY, hYcard]
    · rw [hakap, hYkap]

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
