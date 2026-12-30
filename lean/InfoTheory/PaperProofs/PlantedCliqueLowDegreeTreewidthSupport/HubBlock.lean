import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubGraphs

/-! The hub block: on each `v`-set `U`, all edge sets meeting the `w` smallest vertices of `U` in
every edge and leaving no vertex of `U` isolated (transported from a template on `[v]`). -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

/-- The template hub family on `[v]` with hubs `{0, …, w-1}`. -/
noncomputable def hubTemplate (v w : ℕ) : Finset (Finset (Edge v)) := by
  classical
  exact (univ : Finset (Finset (Edge v))).filter fun X =>
    (∀ e ∈ X, ∃ i ∈ e.1, i.val < w) ∧ incidentVertices X = univ

variable {n : ℕ}

/-- Transport of an edge along an injective vertex map. -/
def liftEdge {v : ℕ} (f : Fin v ↪ Fin n) (e : Edge v) : Edge n :=
  ⟨e.1.map f, by
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | h x y =>
      intro h
      apply hz
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h
      exact Sym2.mk_isDiag_iff.2 (f.injective h)⟩

theorem liftEdge_injective {v : ℕ} (f : Fin v ↪ Fin n) : Function.Injective (liftEdge f) :=
  fun _ _ h => Subtype.ext (Sym2.map.injective f.injective (congrArg Subtype.val h))

noncomputable def liftSet {v : ℕ} (f : Fin v ↪ Fin n) (X : Finset (Edge v)) : Finset (Edge n) :=
  X.map ⟨liftEdge f, liftEdge_injective f⟩

theorem liftSet_injective {v : ℕ} (f : Fin v ↪ Fin n) : Function.Injective (liftSet f) :=
  fun _ _ h => map_injective _ h

theorem incident_liftSet {v : ℕ} (f : Fin v ↪ Fin n) (X : Finset (Edge v)) :
    incidentVertices (liftSet f X) = (incidentVertices X).map f := by
  classical
  ext x
  rw [mem_incidentVertices, mem_map]
  simp only [liftSet, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    change x ∈ e.1.map f at hx
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hx
    exact ⟨a, mem_incidentVertices.2 ⟨e, he, ha⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨e, he, hae⟩ := mem_incidentVertices.1 ha
    exact ⟨_, ⟨e, he, rfl⟩, Sym2.mem_map.2 ⟨a, hae, rfl⟩⟩

/-- The hub set of `U`: its `w` smallest elements (empty unless `|U| = v`). -/
noncomputable def hubSetOf (v w : ℕ) (U : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact if h : U.card = v then
    ((univ : Finset (Fin v)).filter fun i => i.val < w).map (U.orderEmbOfFin h).toEmbedding
  else ∅

theorem card_hubSetOf_le (v w : ℕ) (U : Finset (Fin n)) : (hubSetOf v w U).card ≤ w := by
  classical
  unfold hubSetOf
  split_ifs
  · rw [card_map]
    calc ((univ : Finset (Fin v)).filter fun i => i.val < w).card
        ≤ ((range w).filter fun i => i < v).card := by
          refine card_le_card_of_injOn (fun i => i.val) ?_ Fin.val_injective.injOn
          intro i hi
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
          simp [hi, i.2]
      _ ≤ (range w).card := card_filter_le _ _
      _ = w := card_range w
  · simp

/-- The slice of the hub block on `U`. -/
noncomputable def hubSlice (v w : ℕ) (U : Finset (Fin n)) : Finset (Finset (Edge n)) :=
  if h : U.card = v then (hubTemplate v w).map
    ⟨liftSet (U.orderEmbOfFin h).toEmbedding, liftSet_injective _⟩ else ∅

/-- The hub block `𝓗_{v,w}`. -/
noncomputable def hubBlock (n v w : ℕ) : Finset (Finset (Edge n)) :=
  ((univ : Finset (Fin n)).powersetCard v).biUnion (hubSlice v w)

theorem mem_hubSlice {v w : ℕ} {U : Finset (Fin n)} {E : Finset (Edge n)} (hE : E ∈ hubSlice v w U) :
    incidentVertices E = U ∧ U.card = v ∧ ∀ e ∈ E, ∃ x ∈ e.1, x ∈ hubSetOf v w U := by
  classical
  unfold hubSlice at hE
  split_ifs at hE with h
  · obtain ⟨X, hX, rfl⟩ := mem_map.1 hE
    have hX' := (mem_filter.1 hX).2
    refine ⟨?_, h, ?_⟩
    · simp only [Function.Embedding.coeFn_mk]
      rw [incident_liftSet, hX'.2]
      ext x
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact U.orderEmbOfFin_mem h i
      · intro hx
        have : x ∈ Set.range (U.orderEmbOfFin h) := by rw [U.range_orderEmbOfFin h]; exact hx
        obtain ⟨i, hi⟩ := this
        exact ⟨i, hi⟩
    · intro e he
      simp only [Function.Embedding.coeFn_mk, liftSet, mem_map] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨i, hi, hiw⟩ := hX'.1 e₀ he₀
      refine ⟨U.orderEmbOfFin h i, Sym2.mem_map.2 ⟨i, hi, rfl⟩, ?_⟩
      simp only [hubSetOf, dif_pos h, mem_map, mem_filter, mem_univ, true_and]
      exact ⟨i, hiw, rfl⟩
  · simp at hE

theorem mem_hubBlock {v w : ℕ} {E : Finset (Edge n)} (hE : E ∈ hubBlock n v w) :
    (incidentVertices E).card = v ∧
      ∀ e ∈ E, ∃ x ∈ e.1, x ∈ hubSetOf v w (incidentVertices E) := by
  obtain ⟨U, -, hU⟩ := mem_biUnion.1 hE
  obtain ⟨h1, h2, h3⟩ := mem_hubSlice hU
  subst h1
  exact ⟨h2, h3⟩

theorem card_hubSlice {v w : ℕ} {U : Finset (Fin n)} (hU : U.card = v) :
    (hubSlice v w U).card = (hubTemplate v w).card := by
  simp [hubSlice, hU]

/-- Every member of the hub block has treewidth at most `w`. -/
theorem hubBlock_tw {v w : ℕ} {E : Finset (Edge n)} (hE : E ∈ hubBlock n v w) : twAtMost E w := by
  classical
  obtain ⟨-, hcov⟩ := mem_hubBlock hE
  let A := hubSetOf v w (incidentVertices E)
  let H : Finset (incidentVertices E) := univ.filter fun x => x.1 ∈ A
  have hH : H.card ≤ w := by
    have h1 : H.card ≤ A.card := card_le_card_of_injOn (fun x => x.1)
      (fun x hx => by simpa [H] using hx) Subtype.val_injective.injOn
    exact h1.trans (card_hubSetOf_le v w _)
  apply hasTreewidth_of_cover _ H hH
  intro x y hxy
  have hadj : (fullGraph E).Adj x.1 y.1 := hxy
  obtain ⟨e, he, hexy⟩ := fullGraph_adj.1 hadj
  obtain ⟨z, hz, hzA⟩ := hcov e he
  rw [hexy, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · left; simpa [H] using hzA
  · right; simpa [H] using hzA

theorem hubSlice_disjoint {v w : ℕ} {U U' : Finset (Fin n)} (h : U ≠ U') :
    Disjoint (hubSlice v w U) (hubSlice v w U') := by
  rw [disjoint_left]
  intro E hE hE'
  exact h ((mem_hubSlice hE).1.symm.trans (mem_hubSlice hE').1)

/-- `|𝓗_{v,w}| = C(n,v) B` with `B` the template count. -/
theorem card_hubBlock (v w : ℕ) :
    (hubBlock n v w).card = n.choose v * (hubTemplate v w).card := by
  rw [hubBlock, card_biUnion (fun U _ U' _ h => hubSlice_disjoint h)]
  rw [sum_congr rfl fun U hU => card_hubSlice (mem_powersetCard.1 hU).2]
  simp [card_powersetCard]

/-- The members of the hub block supported inside a `k`-set number `C(k,v) B`. -/
theorem card_hubBlock_inside (v w : ℕ) (K : Finset (Fin n)) :
    ((hubBlock n v w).filter fun E => incidentVertices E ⊆ K).card =
      K.card.choose v * (hubTemplate v w).card := by
  classical
  have : (hubBlock n v w).filter (fun E => incidentVertices E ⊆ K) =
      (K.powersetCard v).biUnion (hubSlice v w) := by
    ext E
    simp only [mem_filter, hubBlock, mem_biUnion, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨⟨U, hU, hEU⟩, hK⟩
      have := (mem_hubSlice hEU).1
      exact ⟨U, ⟨this ▸ hK, hU⟩, hEU⟩
    · rintro ⟨U, ⟨hUK, hU⟩, hEU⟩
      exact ⟨⟨U, hU, hEU⟩, (mem_hubSlice hEU).1 ▸ hUK⟩
  rw [this, card_biUnion (fun U _ U' _ h => hubSlice_disjoint h)]
  rw [sum_congr rfl fun U hU => card_hubSlice (mem_powersetCard.1 hU).2]
  simp [card_powersetCard]

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
