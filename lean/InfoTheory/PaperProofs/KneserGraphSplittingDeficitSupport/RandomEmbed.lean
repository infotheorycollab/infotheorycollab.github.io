import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Explicit

/-!
# Theorem 3, deterministic part: pruning and shared padding

Given a graph `F` on `Fin m`, an edge clique cover of `F̄` by `t` cliques, and a proper
`c`-colouring of `F`, the vertices of clique-cover load at most `T` induce a subgraph `J` of `F`
that embeds in `KG(n,k)` once `T + 1 ≤ k` and `t + m + c (k-1) ≤ n`: each vertex receives its
cover labels, one private label, and `k - 1 - load` padding labels shared by its colour class.
If the cover cliques have at most `A` vertices and `t A ≤ (m/2)(T+1)`, at least `m/2` vertices
survive the pruning.  Also: probability bookkeeping for `G(m,1/2)`.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

/-! ## Probability bookkeeping -/

section Prob

variable {m : ℕ}

theorem card_graphs_pos (m : ℕ) : 0 < Fintype.card (SimpleGraph (Fin m)) :=
  Fintype.card_pos_iff.2 ⟨⊥⟩

theorem graphProb_eq (E : SimpleGraph (Fin m) → Prop) [DecidablePred E] :
    graphProb m E = ((Finset.univ.filter E).card : ℝ) / Fintype.card (SimpleGraph (Fin m)) := by
  unfold graphProb
  congr 3
  ext G; simp

theorem graphProb_and (A B : SimpleGraph (Fin m) → Prop) :
    graphProb m A + graphProb m B - 1 ≤ graphProb m (fun G => A G ∧ B G) := by
  classical
  rw [graphProb_eq, graphProb_eq, graphProb_eq]
  have hN : (0 : ℝ) < Fintype.card (SimpleGraph (Fin m)) := by exact_mod_cast card_graphs_pos m
  have h1 := Finset.card_union_add_card_inter (Finset.univ.filter A) (Finset.univ.filter B)
  have h2 : (Finset.univ.filter A ∪ Finset.univ.filter B).card ≤
      Fintype.card (SimpleGraph (Fin m)) := Finset.card_le_univ _
  have h3 : Finset.univ.filter A ∩ Finset.univ.filter B =
      Finset.univ.filter (fun G => A G ∧ B G) := by ext G; simp
  rw [h3] at h1
  have h1' : ((Finset.univ.filter A).card : ℝ) + (Finset.univ.filter B).card ≤
      (Fintype.card (SimpleGraph (Fin m)) : ℝ) +
        (Finset.univ.filter (fun G => A G ∧ B G)).card := by
    exact_mod_cast (by omega : (Finset.univ.filter A).card + (Finset.univ.filter B).card ≤
      Fintype.card (SimpleGraph (Fin m)) + (Finset.univ.filter (fun G => A G ∧ B G)).card)
  rw [← add_div, div_sub_one hN.ne', div_le_div_iff_of_pos_right hN]
  linarith

theorem graphProb_compl (E : SimpleGraph (Fin m) → Prop) :
    graphProb m (fun G => E Gᶜ) = graphProb m E := by
  classical
  rw [graphProb_eq, graphProb_eq]
  congr 2
  refine Finset.card_bij' (fun G _ => Gᶜ) (fun G _ => Gᶜ) ?_ ?_ ?_ ?_
  · intro G hG; simpa using hG
  · intro G hG; simpa using hG
  · intro G _; exact compl_compl G
  · intro G _; exact compl_compl G

theorem exists_of_graphProb_pos {E : SimpleGraph (Fin m) → Prop} (h : 0 < graphProb m E) :
    ∃ G, E G := by
  classical
  rw [graphProb_eq] at h
  have : 0 < (Finset.univ.filter E).card := by
    by_contra h0
    push Not at h0
    rw [Nat.le_zero.1 h0] at h
    simp at h
  obtain ⟨G, hG⟩ := Finset.card_pos.1 this
  exact ⟨G, (Finset.mem_filter.1 hG).2⟩

end Prob

/-! ## The deterministic embedding -/

section Embed

variable {m t c : ℕ} (F : SimpleGraph (Fin m)) (C : Fin t → Finset (Fin m))

/-- The cover labels of `v`. -/
def coverLabels (v : Fin m) : Finset (Fin t) := Finset.univ.filter fun i => v ∈ C i

/-- The surviving vertices: clique-cover load at most `T`. -/
def survivors (T : ℕ) : Finset (Fin m) := Finset.univ.filter fun v => (coverLabels C v).card ≤ T

/-- The induced subgraph `J` on the survivors. -/
def prunedGraph (T : ℕ) : SimpleGraph {v // v ∈ survivors C T} :=
  SimpleGraph.comap Subtype.val F

/-- Padding labels of `w`: `k - 1 - load` labels from the pool of its colour. -/
def padLabels {k : ℕ} (γ : Fin m → Fin c) (w : Fin m) : Finset (Fin c × Fin (k - 1)) :=
  ({γ w} : Finset (Fin c)) ×ˢ
    ((Finset.univ : Finset (Fin (k - 1 - (coverLabels C w).card))).map
      (Fin.castLEEmb (Nat.sub_le _ _)))

/-- The label set of a surviving vertex. -/
def labelSet {k T : ℕ} (γ : Fin m → Fin c) (w : {v // v ∈ survivors C T}) :
    Finset (Fin t ⊕ ({v // v ∈ survivors C T} ⊕ (Fin c × Fin (k - 1)))) :=
  (coverLabels C w.val).disjSum (({w} : Finset _).disjSum (padLabels (k := k) C γ w.val))

theorem disjoint_disjSum_iff {α β : Type*} (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) :
    Disjoint (s₁.disjSum t₁) (s₂.disjSum t₂) ↔ Disjoint s₁ s₂ ∧ Disjoint t₁ t₂ := by
  constructor
  · intro h
    refine ⟨Finset.disjoint_left.2 fun a ha hb => ?_, Finset.disjoint_left.2 fun a ha hb => ?_⟩
    · exact Finset.disjoint_left.1 h (Finset.inl_mem_disjSum.2 ha) (Finset.inl_mem_disjSum.2 hb)
    · exact Finset.disjoint_left.1 h (Finset.inr_mem_disjSum.2 ha) (Finset.inr_mem_disjSum.2 hb)
  · rintro ⟨h1, h2⟩
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    cases x with
    | inl a =>
      exact Finset.disjoint_left.1 h1 (Finset.inl_mem_disjSum.1 hx) (Finset.inl_mem_disjSum.1 hy)
    | inr b =>
      exact Finset.disjoint_left.1 h2 (Finset.inr_mem_disjSum.1 hx) (Finset.inr_mem_disjSum.1 hy)

variable {F C}

/-- **Theorem 3, embedding step.** -/
noncomputable def prunedEmbedding {n k T : ℕ} (γ : F.Coloring (Fin c))
    (hcl : ∀ i, Fᶜ.IsClique (C i : Set (Fin m)))
    (hcov : ∀ u v, Fᶜ.Adj u v → ∃ i, u ∈ C i ∧ v ∈ C i)
    (hT : T + 1 ≤ k) (hground : t + m + c * (k - 1) ≤ n) :
    InducedEmbedding (prunedGraph F C T) (kneserGraph n k) :=
  kneserEmbeddingOfRep (by omega)
    (by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
      have := Finset.card_le_univ (survivors C T)
      rw [Fintype.card_fin] at this
      have : c * (k - 1) = c * (k - 1) := rfl
      nlinarith)
    (labelSet (k := k) C γ)
    (by
      intro w
      have hw := (Finset.mem_filter.1 w.2).2
      simp only [labelSet, padLabels, Finset.card_disjSum, Finset.card_singleton,
        Finset.card_product, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega)
    (by
      intro u v h
      have hmem : Sum.inr (Sum.inl u) ∈ labelSet (k := k) C γ v := by
        rw [← h]; simp [labelSet]
      simpa [labelSet, eq_comm] using hmem)
    (by
      intro u v
      simp only [labelSet, disjoint_disjSum_iff, Finset.disjoint_singleton]
      change F.Adj u.val v.val ↔ _
      constructor
      · intro hadj
        refine ⟨Finset.disjoint_left.2 fun i hi hj => ?_, ?_, ?_⟩
        · have hu := (Finset.mem_filter.1 hi).2
          have hv := (Finset.mem_filter.1 hj).2
          have hne : u.val ≠ v.val := F.ne_of_adj hadj
          exact ((SimpleGraph.compl_adj _ _ _).1 (hcl i hu hv hne)).2 hadj
        · intro h; exact F.ne_of_adj hadj (congrArg Subtype.val h)
        · unfold padLabels
          rw [Finset.disjoint_product]
          left
          rw [Finset.disjoint_singleton]
          exact γ.valid hadj
      · rintro ⟨h1, h2, -⟩
        by_contra hn
        have hne : u.val ≠ v.val := fun h => h2 (Subtype.ext h)
        obtain ⟨i, hu, hv⟩ := hcov _ _ ((SimpleGraph.compl_adj _ _ _).2 ⟨hne, hn⟩)
        exact Finset.disjoint_left.1 h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩))

/-- Double counting the vertex–clique incidences. -/
theorem sum_coverLabels_card : ∑ v, ((coverLabels C v).card : ℝ) = ∑ i, ((C i).card : ℝ) := by
  have : ∀ v, ((coverLabels C v).card : ℝ) = ∑ i, if v ∈ C i then (1 : ℝ) else 0 := by
    intro v; unfold coverLabels; rw [Finset.sum_boole]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_boole]
  congr 2
  ext v; simp

/-- **Theorem 3, pruning step.** At least `m/2` vertices have load at most `T`. -/
theorem half_le_card_survivors {T : ℕ} {A : ℝ}
    (hsize : ∀ i, ((C i).card : ℝ) ≤ A) (hbad : t * A ≤ (m / 2 : ℝ) * (T + 1)) :
    (m / 2 : ℝ) ≤ (survivors C T).card := by
  classical
  set bad := Finset.univ.filter fun v : Fin m => ¬ (coverLabels C v).card ≤ T
  have hsplit : (survivors C T).card + bad.card = m := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun v => (coverLabels C v).card ≤ T)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hbadsum : (bad.card : ℝ) * (T + 1) ≤ t * A := by
    calc (bad.card : ℝ) * (T + 1) = ∑ _v ∈ bad, ((T : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, ((coverLabels C v).card : ℝ) := Finset.sum_le_sum fun v hv => by
          have := (Finset.mem_filter.1 hv).2
          have : T + 1 ≤ (coverLabels C v).card := by omega
          exact_mod_cast this
      _ ≤ ∑ v, ((coverLabels C v).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => Nat.cast_nonneg _
      _ = ∑ i, ((C i).card : ℝ) := sum_coverLabels_card
      _ ≤ ∑ _i : Fin t, A := Finset.sum_le_sum fun i _ => hsize i
      _ = t * A := by simp
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hb : (bad.card : ℝ) ≤ m / 2 := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h hT
    linarith
  have : ((survivors C T).card : ℝ) + bad.card = m := by exact_mod_cast hsplit
  linarith

/-- Cliques and independent sets of `J` come from `F`. -/
theorem prunedGraph_bounds {T : ℕ} {A : ℝ}
    (hα : ∀ S : Finset (Fin m), IsIndepSet F S → (S.card : ℝ) ≤ A)
    (hω : ∀ K : Finset (Fin m), F.IsClique (K : Set (Fin m)) → (K.card : ℝ) ≤ A) :
    (∀ K : Finset {v // v ∈ survivors C T}, (prunedGraph F C T).IsClique (K : Set _) →
        (K.card : ℝ) ≤ A) ∧
      ∀ S : Finset {v // v ∈ survivors C T}, (prunedGraph F C T)ᶜ.IsClique (S : Set _) →
        (S.card : ℝ) ≤ A := by
  classical
  constructor
  · intro K hK
    have h := hω (K.map (Function.Embedding.subtype _)) (by
      intro a ha b hb hab
      simp only [Finset.coe_map, Function.Embedding.subtype_apply, Set.mem_image,
        Finset.mem_coe] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hK ha' hb' (fun h => hab (congrArg Subtype.val h)))
    rwa [Finset.card_map] at h
  · intro S hS
    have h := hα (S.map (Function.Embedding.subtype _)) (by
      intro a ha b hb hab
      simp only [Finset.mem_map, Function.Embedding.subtype_apply] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hne : a' ≠ b' := fun h => F.loopless.irrefl _ (h ▸ hab)
      exact ((SimpleGraph.compl_adj _ _ _).1 (hS ha' hb' hne)).2 hab)
    rwa [Finset.card_map] at h

/-- **Theorem 3, deterministic core.** -/
theorem impRatio_kneser_ge_of_cover {n k T : ℕ} {A : ℝ} (hA : 0 < A) (γ : F.Coloring (Fin c))
    (hcl : ∀ i, Fᶜ.IsClique (C i : Set (Fin m)))
    (hcov : ∀ u v, Fᶜ.Adj u v → ∃ i, u ∈ C i ∧ v ∈ C i)
    (hα : ∀ S : Finset (Fin m), IsIndepSet F S → (S.card : ℝ) ≤ A)
    (hω : ∀ K : Finset (Fin m), F.IsClique (K : Set (Fin m)) → (K.card : ℝ) ≤ A)
    (hT : T + 1 ≤ k) (hground : t + m + c * (k - 1) ≤ n)
    (hbad : t * A ≤ (m / 2 : ℝ) * (T + 1)) :
    (m / 2 : ℝ) / (A * A) ≤ impRatio (kneserGraph n k) := by
  have hsize : ∀ i, ((C i).card : ℝ) ≤ A := fun i => hα (C i) (by
    intro a ha b hb hab
    by_cases h : a = b
    · subst h; exact F.loopless.irrefl _ hab
    · exact ((SimpleGraph.compl_adj _ _ _).1 (hcl i ha hb h)).2 hab)
  have hsurv := half_le_card_survivors hsize hbad
  obtain ⟨hK, hS⟩ := prunedGraph_bounds (T := T) (C := C) hα hω
  have h1 := card_div_le_impRatio (prunedGraph F C T) hA hA hK hS
  have h2 := impRatio_le_of_embedding (prunedEmbedding γ hcl hcov hT hground)
  rw [Fintype.card_coe] at h1
  have hAA : 0 < A * A := mul_pos hA hA
  calc (m / 2 : ℝ) / (A * A) ≤ (survivors C T).card / (A * A) :=
        div_le_div_of_nonneg_right hsurv hAA.le
    _ ≤ _ := h1.trans h2

end Embed

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
