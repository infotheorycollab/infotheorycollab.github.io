import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeEquiv
import Mathlib.Order.Prod.Lex.Basic

/-! Contract copy vertices in topological order. A vertex with only one surviving parent
uses that parent's representative, and a vertex with two or more keeps its own label. -/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

noncomputable section

open Classical

variable {N h : ℕ} (Γ : SubtreeDAG N h)

/-- The original label of the surviving vertex that represents a raw subtree. -/
def subtreeRepresentative : Fin Γ.n → Fin Γ.n :=
  WellFounded.fix wellFounded_lt fun v rec =>
    let inputs := (Γ.parents v).attach.image fun p => rec p.1 (Γ.parents_lt v p.1 p.2)
    if hc : inputs.card = 1 then (Finset.card_eq_one.mp hc).choose else v

/-- Surviving parent labels of an original subtree. -/
def survivingParents (v : Fin Γ.n) : Finset (Fin Γ.n) :=
  (Γ.parents v).image (subtreeRepresentative Γ)

private theorem subtreeRepresentative_eq (v : Fin Γ.n) :
    subtreeRepresentative Γ v =
      if hc : (survivingParents Γ v).card = 1 then (Finset.card_eq_one.mp hc).choose else v := by
  conv_lhs => unfold subtreeRepresentative; rw [WellFounded.fix_eq]
  change (if hc : ((Γ.parents v).attach.image (fun p => subtreeRepresentative Γ p.1)).card = 1
      then (Finset.card_eq_one.mp hc).choose else v) = _
  have heq : (Γ.parents v).attach.image (fun p => subtreeRepresentative Γ p.1) = survivingParents Γ v := by
    ext p
    constructor
    · intro hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨q.1, q.2, hq⟩
    · intro hmem
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, heq⟩
  rw [heq]

theorem subtreeRepresentative_eq_of_singleton {v p : Fin Γ.n}
    (hp : survivingParents Γ v = {p}) : subtreeRepresentative Γ v = p := by
  have hc : (survivingParents Γ v).card = 1 := by simp [hp]
  rw [subtreeRepresentative_eq, dif_pos hc]
  let a := (Finset.card_eq_one.mp hc).choose
  have ha : survivingParents Γ v = {a} := (Finset.card_eq_one.mp hc).choose_spec
  have hmem : a ∈ survivingParents Γ v := by rw [ha]; exact Finset.mem_singleton_self _
  change a = p
  exact Finset.mem_singleton.mp (hp ▸ hmem)

theorem subtreeRepresentative_eq_self {v : Fin Γ.n}
    (hcard : (survivingParents Γ v).card ≠ 1) : subtreeRepresentative Γ v = v := by
  rw [subtreeRepresentative_eq, dif_neg hcard]

theorem subtreeRepresentative_source {v : Fin Γ.n} (hv : v.val < h) :
    subtreeRepresentative Γ v = v := by
  apply subtreeRepresentative_eq_self
  simp [survivingParents, Γ.parents_source v hv]

/-- A representative is no later than its original vertex and has itself as representative. -/
theorem subtreeRepresentative_survives (v : Fin Γ.n) :
    subtreeRepresentative Γ v ≤ v ∧
      subtreeRepresentative Γ (subtreeRepresentative Γ v) = subtreeRepresentative Γ v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hc : (survivingParents Γ v).card = 1
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have hmem : p ∈ survivingParents Γ v := hp ▸ Finset.mem_singleton_self p
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hmem
      have hlt := Γ.parents_lt v q hq
      rw [subtreeRepresentative_eq_of_singleton Γ hp, ← hqp]
      have hq' := ih q.val (show q.val < n by rwa [← hv]) q rfl
      exact ⟨hq'.1.trans hlt.le, hq'.2⟩
    · rw [subtreeRepresentative_eq_self Γ hc]
      exact ⟨le_rfl, subtreeRepresentative_eq_self Γ hc⟩

/-- Every surviving non-source vertex has at least two distinct surviving parent labels. -/
theorem survivingParents_card_ge_two {v : Fin Γ.n} (hv : h ≤ v.val)
    (hfix : subtreeRepresentative Γ v = v) : 2 ≤ (survivingParents Γ v).card := by
  have hnonempty : (survivingParents Γ v).Nonempty := (Γ.parents_nonempty v hv).image _
  have hpos := Finset.card_pos.mpr hnonempty
  by_contra! hsmall
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (survivingParents Γ v).card = 1 by omega)
  have hmem : p ∈ survivingParents Γ v := hp ▸ Finset.mem_singleton_self p
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hmem
  have hlt := lt_of_le_of_lt (subtreeRepresentative_survives Γ q).1 (Γ.parents_lt v q hq)
  rw [hqp, ← subtreeRepresentative_eq_of_singleton Γ hp, hfix] at hlt
  exact (lt_irrefl _ hlt)

/-- Every original path to a vertex contains that vertex's surviving representative. -/
theorem VertexPathFromS.mem_subtreeRepresentative {v : Fin Γ.n} {L : List (Fin Γ.n)}
    (hL : VertexPathFromS Γ v L) : subtreeRepresentative Γ v ∈ L := by
  induction hL with
  | source v hv => simp [subtreeRepresentative_source Γ hv]
  | @step u v L hL hp ih =>
    by_cases hc : (survivingParents Γ v).card = 1
    · obtain ⟨p, hp'⟩ := Finset.card_eq_one.mp hc
      have hmem : subtreeRepresentative Γ u ∈ survivingParents Γ v := Finset.mem_image_of_mem _ hp
      have heq : subtreeRepresentative Γ u = p := Finset.mem_singleton.mp (hp' ▸ hmem)
      rw [subtreeRepresentative_eq_of_singleton Γ hp', ← heq]
      exact List.mem_append_left _ ih
    · rw [subtreeRepresentative_eq_self Γ hc]
      simp

/-- The original labels surviving copy contraction. -/
def survivingSubtrees : Finset (Fin Γ.n) :=
  Finset.univ.filter fun v => subtreeRepresentative Γ v = v

private theorem mem_survivingSubtrees {v : Fin Γ.n} :
    v ∈ survivingSubtrees Γ ↔ subtreeRepresentative Γ v = v := by
  simp [survivingSubtrees]

private theorem sources_survive {v : Fin Γ.n} (hv : v.val < h) : v ∈ survivingSubtrees Γ :=
  (mem_survivingSubtrees Γ).mpr (subtreeRepresentative_source Γ hv)

private theorem source_count_le_surviving : h ≤ (survivingSubtrees Γ).card := by
  let src : Fin h → Fin Γ.n := fun k => ⟨k.val, k.isLt.trans_le Γ.hn⟩
  have hinj : Function.Injective src := fun _ _ he => Fin.ext (congr_arg (fun i : Fin Γ.n => i.val) he)
  have hsub : Finset.univ.image src ⊆ survivingSubtrees Γ := by
    rintro _ hmem
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    exact sources_survive Γ k.isLt
  simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub

/-- Topologically ordered enumeration of the surviving subtrees. -/
def survivingSubtreeOrder : Fin (survivingSubtrees Γ).card ≃o survivingSubtrees Γ :=
  (survivingSubtrees Γ).orderIsoOfFin rfl

/-- Reindex an original vertex by the index of its surviving representative. -/
def contractedSubtreeIndex (v : Fin Γ.n) : Fin (survivingSubtrees Γ).card :=
  (survivingSubtreeOrder Γ).symm ⟨subtreeRepresentative Γ v,
    (mem_survivingSubtrees Γ).mpr (subtreeRepresentative_survives Γ v).2⟩

@[simp] theorem survivingSubtreeOrder_index (v : Fin Γ.n) :
    ((survivingSubtreeOrder Γ) (contractedSubtreeIndex Γ v)).val = subtreeRepresentative Γ v := by
  simp [contractedSubtreeIndex]

private theorem survivingSubtreeOrder_val_le (i : Fin (survivingSubtrees Γ).card) :
    i.val ≤ ((survivingSubtreeOrder Γ) i).val.val := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases hz : n = 0
    · omega
    · let j : Fin (survivingSubtrees Γ).card := ⟨n - 1, by omega⟩
      have hj : j < i := by change n - 1 < i.val; omega
      have hmono := (survivingSubtreeOrder Γ).strictMono hj
      change ((survivingSubtreeOrder Γ) j).val.val < ((survivingSubtreeOrder Γ) i).val.val at hmono
      have hjbound := ih j.val (by change n - 1 < n; omega) j rfl
      change n - 1 ≤ _ at hjbound
      omega

private theorem survivingSubtreeOrder_source (i : Fin (survivingSubtrees Γ).card)
    (hi : i.val < h) : ((survivingSubtreeOrder Γ) i).val.val = i.val := by
  induction hi' : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hiSource : i.val < h := by omega
    let v : Fin Γ.n := ⟨i.val, hiSource.trans_le Γ.hn⟩
    let j := (survivingSubtreeOrder Γ).symm ⟨v, sources_survive Γ hiSource⟩
    have he : (survivingSubtreeOrder Γ) j = ⟨v, sources_survive Γ hiSource⟩ :=
      OrderIso.apply_symm_apply _ _
    have hj_le := survivingSubtreeOrder_val_le Γ j
    rw [he] at hj_le
    change j.val ≤ i.val at hj_le
    have hj : j = i := by
      apply Fin.ext
      by_contra hne
      have hjlt : j.val < n := by omega
      have hsmall := ih j.val hjlt j (by omega) rfl
      rw [he] at hsmall
      change i.val = j.val at hsmall
      exact hne hsmall.symm
    have hsource := he
    rw [hj] at hsource
    simpa only [← hi'] using congr_arg (fun w => w.val.val) hsource

private theorem survivingSubtreeOrder_source_iff (i : Fin (survivingSubtrees Γ).card) :
    ((survivingSubtreeOrder Γ) i).val.val < h ↔ i.val < h := by
  constructor
  · exact lt_of_le_of_lt (survivingSubtreeOrder_val_le Γ i)
  · intro hi
    rwa [survivingSubtreeOrder_source Γ i hi]

/-- The contracted subtrees in topological order, with the same sources and reindexed sinks. -/
def contractSubtrees : SubtreeDAG N h where
  n := (survivingSubtrees Γ).card
  hn := source_count_le_surviving Γ
  parents i := (survivingParents Γ ((survivingSubtreeOrder Γ) i).val).image (contractedSubtreeIndex Γ)
  parents_lt i p hp := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    apply (survivingSubtreeOrder Γ).lt_iff_lt.mp
    change ((survivingSubtreeOrder Γ) (contractedSubtreeIndex Γ (subtreeRepresentative Γ u))).val < _
    rw [survivingSubtreeOrder_index, (subtreeRepresentative_survives Γ u).2]
    exact lt_of_le_of_lt (subtreeRepresentative_survives Γ u).1 (Γ.parents_lt _ u hu)
  parents_source i hi := by
    have ho := (survivingSubtreeOrder_source_iff Γ i).mpr hi
    simp [survivingParents, Γ.parents_source _ ho]
  parents_nonempty i hi := by
    have ho : h ≤ ((survivingSubtreeOrder Γ) i).val.val := by
      exact le_trans hi (survivingSubtreeOrder_val_le Γ i)
    exact ((Γ.parents_nonempty _ ho).image _).image _
  sinks j k := contractedSubtreeIndex Γ (Γ.sinks j k)

/-- Contracting copy labels does not remove any independent path witness. Each retained
label in the contracted path is represented by a vertex of the original path. -/
theorem VertexPathFromS.lift_contracted {v : Fin Γ.n} {L : List (Fin Γ.n)}
    (hL : VertexPathFromS Γ v L) :
    ∃ K, VertexPathFromS (contractSubtrees Γ) (contractedSubtreeIndex Γ v) K ∧
      ∀ x ∈ K, ((survivingSubtreeOrder Γ) x).val ∈ L := by
  induction hL with
  | source v hv =>
    have hindex : (contractedSubtreeIndex Γ v).val < h := by
      apply (survivingSubtreeOrder_source_iff Γ _).mp
      simpa [subtreeRepresentative_source Γ hv]
    exact ⟨[contractedSubtreeIndex Γ v], .source _ hindex, by
      intro x hx
      rw [List.mem_singleton.mp hx, survivingSubtreeOrder_index, subtreeRepresentative_source Γ hv]
      exact List.mem_singleton_self _⟩
  | @step u v L _ hp ih =>
    obtain ⟨K, hK, hlabels⟩ := ih
    by_cases hc : (survivingParents Γ v).card = 1
    · obtain ⟨p, hsingleton⟩ := Finset.card_eq_one.mp hc
      have hm : subtreeRepresentative Γ u ∈ survivingParents Γ v := Finset.mem_image_of_mem _ hp
      have heq : subtreeRepresentative Γ u = subtreeRepresentative Γ v := by
        rw [subtreeRepresentative_eq_of_singleton Γ hsingleton]
        exact Finset.mem_singleton.mp (hsingleton ▸ hm)
      have hind : contractedSubtreeIndex Γ u = contractedSubtreeIndex Γ v := by
        apply (survivingSubtreeOrder Γ).injective
        apply Subtype.ext
        simpa only [survivingSubtreeOrder_index] using heq
      exact ⟨K, hind ▸ hK, fun x hx => List.mem_append_left _ (hlabels x hx)⟩
    · have hfix := subtreeRepresentative_eq_self Γ hc
      have hp' : contractedSubtreeIndex Γ u ∈ (contractSubtrees Γ).parents (contractedSubtreeIndex Γ v) := by
        change _ ∈ (survivingParents Γ _).image _
        rw [survivingSubtreeOrder_index, hfix]
        refine Finset.mem_image.mpr ⟨subtreeRepresentative Γ u, Finset.mem_image_of_mem _ hp, ?_⟩
        apply (survivingSubtreeOrder Γ).injective
        apply Subtype.ext
        simp only [survivingSubtreeOrder_index, (subtreeRepresentative_survives Γ u).2]
      let label : Fin (contractSubtrees Γ).n := contractedSubtreeIndex Γ v
      refine ⟨K ++ [label], .step hK hp', ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hlabels x hx)
      · rw [List.mem_singleton.mp hx]
        change ((survivingSubtreeOrder Γ) (contractedSubtreeIndex Γ v)).val ∈ L ++ [v]
        rw [survivingSubtreeOrder_index, hfix]
        simp

/-- The contracted sink tuples still admit every disjoint witness of the raw tuples. -/
theorem contractSubtrees_sink_paths (j : Fin N)
    (hdisj : HasVertexDisjointPaths Γ (Γ.sinkSet j) h) :
    HasVertexDisjointPaths (contractSubtrees Γ) ((contractSubtrees Γ).sinkSet j) h := by
  obtain ⟨last, paths, hlast, hpaths, hdisjoint⟩ := hdisj
  choose K hK hlabels using fun k => (hpaths k).lift_contracted Γ
  refine ⟨fun k => contractedSubtreeIndex Γ (last k), K, ?_, hK, ?_⟩
  · intro k
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (hlast k)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, congr_arg (contractedSubtreeIndex Γ) hr⟩
  · intro k l hkl x hk hl
    exact hdisjoint k l hkl (hlabels k x hk) (hlabels l x hl)

/-- Distinct surviving labels stay distinct after reindexing. -/
theorem contractedSubtreeIndex_injective_on_survivors :
    Set.InjOn (contractedSubtreeIndex Γ) (survivingSubtrees Γ : Set (Fin Γ.n)) := by
  intro u hu v hv heq
  have h := congr_arg (fun i => ((survivingSubtreeOrder Γ) i).val) heq
  simpa only [survivingSubtreeOrder_index, (mem_survivingSubtrees Γ).mp hu,
    (mem_survivingSubtrees Γ).mp hv] using h

theorem contractSubtrees_parents_card_ge_two (i : Fin (contractSubtrees Γ).n)
    (hi : h ≤ i.val) : 2 ≤ ((contractSubtrees Γ).parents i).card := by
  let v := ((survivingSubtreeOrder Γ) i).val
  have hsurv : ∀ p ∈ survivingParents Γ v, p ∈ survivingSubtrees Γ := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_survivingSubtrees Γ).mpr (subtreeRepresentative_survives Γ q).2
  change 2 ≤ ((survivingParents Γ v).image (contractedSubtreeIndex Γ)).card
  rw [Finset.card_image_of_injOn ((contractedSubtreeIndex_injective_on_survivors Γ).mono hsurv)]
  exact survivingParents_card_ge_two Γ (hi.trans (survivingSubtreeOrder_val_le Γ i))
    ((mem_survivingSubtrees Γ).mp ((survivingSubtreeOrder Γ) i).2)

/-- An uncontracted subtree model on a multicast network, with disjoint sink paths and a
local origin on the network for each assigned edge. Singleton input sets are permitted. -/
structure RawSubtreeDAGOf {N h : ℕ} (𝒩 : MulticastNetwork N h) where
  dag : SubtreeDAG N h
  edgeLabel : Fin 𝒩.graph.nE → Option (Fin dag.n)
  incoming : ∀ e, 𝒩.graph.src e ≠ 𝒩.source → ∀ w, edgeLabel e = some w →
    h ≤ w.val ∧ ∀ p ∈ dag.parents w, ∃ e',
      𝒩.graph.dst e' = 𝒩.graph.src e ∧ edgeLabel e' = some p
  sink_cover : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source → ∀ k : Fin h,
    ∃ e', 𝒩.graph.dst e' = 𝒩.sinks j ∧ edgeLabel e' = some (dag.sinks j k)
  sink_paths : ∀ j, HasVertexDisjointPaths dag (dag.sinkSet j) h

/-- Contract an uncontracted subtree realization, preserving both the sink cuts and the
ability to recover an edge assignment on the original network. -/
def RawSubtreeDAGOf.reduce {N h : ℕ} {𝒩 : MulticastNetwork N h}
    (R : RawSubtreeDAGOf 𝒩) : ReducedSubtreeDAGOf 𝒩 where
  dag := contractSubtrees R.dag
  nonSource_kappa := two_le_kappa_parents_of_two_parents _ (contractSubtrees_parents_card_ge_two R.dag)
  sink_kappa j := le_antisymm (kappa_le_h _ _)
    (le_kappa_of_hasVertexDisjointPaths (contractSubtrees_sink_paths R.dag j (R.sink_paths j)))
  edgeOfSubtree e := (R.edgeLabel e).map (contractedSubtreeIndex R.dag)
  edge_span e he i hi := by
    cases hw : R.edgeLabel e with
    | none =>
      rw [hw] at hi
      change (none : Option (Fin (contractSubtrees R.dag).n)) = some i at hi
      contradiction
    | some w =>
      have hi' : contractedSubtreeIndex R.dag w = i := by
        rw [hw] at hi
        exact Option.some.inj hi
      subst i
      obtain ⟨hnon, hinc⟩ := R.incoming e he w hw
      by_cases hc : (survivingParents R.dag w).card = 1
      · left
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
        have hmem : p ∈ survivingParents R.dag w := hp ▸ Finset.mem_singleton_self p
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hmem
        obtain ⟨e', hd, hq'⟩ := hinc q hq
        refine ⟨e', hd, ?_⟩
        rw [hq']
        apply congr_arg some
        apply (survivingSubtreeOrder R.dag).injective
        apply Subtype.ext
        rw [survivingSubtreeOrder_index, survivingSubtreeOrder_index,
          subtreeRepresentative_eq_of_singleton R.dag hp, hqp]
      · right
        have hfix := subtreeRepresentative_eq_self R.dag hc
        refine ⟨?_, ?_⟩
        · by_contra! hsmall
          have hsource := (survivingSubtreeOrder_source_iff R.dag _).mpr hsmall
          rw [survivingSubtreeOrder_index, hfix] at hsource
          omega
        · intro p hp
          change p ∈ (survivingParents R.dag _).image _ at hp
          rw [survivingSubtreeOrder_index, hfix] at hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
          obtain ⟨e', hd, hvl⟩ := hinc v hv
          refine ⟨e', hd, ?_⟩
          rw [hvl]
          apply congr_arg some
          apply (survivingSubtreeOrder R.dag).injective
          apply Subtype.ext
          simp only [survivingSubtreeOrder_index, (subtreeRepresentative_survives R.dag v).2]
  sink_cover j hj k := by
    obtain ⟨e, he, hl⟩ := R.sink_cover j hj k
    exact ⟨e, he, by simp [hl, contractSubtrees]⟩

/-! ### The raw DAG on the edges of the chosen sink paths -/

private def edgeOrderKey (G : AcyclicMultigraph) : Fin G.nE ↪ Lex (Fin G.nV × Fin G.nE) where
  toFun e := toLex (G.src e, e)
  inj' _ _ he := congr_arg (fun k => (ofLex k).2) he

variable {G : AcyclicMultigraph}

private def activeEdgeKeys (E : Finset (Fin G.nE)) := E.map (edgeOrderKey G)

private def rawEdgeOrder (E : Finset (Fin G.nE)) :
    Fin (activeEdgeKeys E).card ≃o activeEdgeKeys E := (activeEdgeKeys E).orderIsoOfFin rfl

private def rawEdgeRank (E : Finset (Fin G.nE)) (e : Fin G.nE) (he : e ∈ E) :
    Fin (activeEdgeKeys E).card :=
  (rawEdgeOrder E).symm ⟨edgeOrderKey G e, Finset.mem_map_of_mem _ he⟩

private def rawEdgeLabel (h : ℕ) (E : Finset (Fin G.nE)) (e : Fin G.nE) (he : e ∈ E) :
    Fin (h + (activeEdgeKeys E).card) := Fin.natAdd h (rawEdgeRank E e he)

private def rawSourceLabel (E : Finset (Fin G.nE)) (k : Fin h) :
    Fin (h + (activeEdgeKeys E).card) := k.castAdd _

private theorem rawEdgeLabel_inj (E : Finset (Fin G.nE)) {e p : Fin G.nE} {he : e ∈ E} {hp : p ∈ E}
    (hl : rawEdgeLabel h E e he = rawEdgeLabel h E p hp) : e = p := by
  have hr : rawEdgeRank E e he = rawEdgeRank E p hp := Fin.ext (by
    have hv := congr_arg Fin.val hl
    change h + (rawEdgeRank E e he).val = h + (rawEdgeRank E p hp).val at hv
    omega)
  have hk := congr_arg (fun i => ((rawEdgeOrder E) i).val) hr
  exact (edgeOrderKey G).injective (by simpa [rawEdgeRank] using hk)

private theorem rawEdgeLabel_lt (E : Finset (Fin G.nE)) {p e : Fin G.nE} (hp : p ∈ E) (he : e ∈ E)
    (hsrc : G.src p < G.src e) : rawEdgeLabel h E p hp < rawEdgeLabel h E e he := by
  have hkey : edgeOrderKey G p < edgeOrderKey G e := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hsrc)
  have hr : rawEdgeRank E p hp < rawEdgeRank E e he := (rawEdgeOrder E).symm.strictMono hkey
  exact Nat.add_lt_add_left hr h

private def rawEdgeAt (E : Finset (Fin G.nE)) (i : Fin (activeEdgeKeys E).card) : Fin G.nE :=
  (ofLex ((rawEdgeOrder E) i).val).2

private theorem rawEdgeAt_mem (E : Finset (Fin G.nE)) (i : Fin (activeEdgeKeys E).card) :
    rawEdgeAt E i ∈ E := by
  obtain ⟨e, he, hkey⟩ := Finset.mem_map.mp ((rawEdgeOrder E) i).2
  have heq : e = rawEdgeAt E i := congr_arg (fun k => (ofLex k).2) hkey
  exact heq ▸ he

private theorem rawEdgeAt_rank (E : Finset (Fin G.nE)) (e : Fin G.nE) (he : e ∈ E) :
    rawEdgeAt E (rawEdgeRank E e he) = e := by
  simp [rawEdgeAt, rawEdgeRank, edgeOrderKey]
  rfl

private theorem rawEdgeRank_at (E : Finset (Fin G.nE)) (i : Fin (activeEdgeKeys E).card) :
    rawEdgeRank E (rawEdgeAt E i) (rawEdgeAt_mem E i) = i := by
  obtain ⟨e, he, hkey⟩ := Finset.mem_map.mp ((rawEdgeOrder E) i).2
  have heq : e = rawEdgeAt E i := congr_arg (fun k => (ofLex k).2) hkey
  apply (rawEdgeOrder E).injective
  apply Subtype.ext
  simp only [rawEdgeRank, OrderIso.apply_symm_apply]
  rwa [← heq]

private def rawParents (h : ℕ) (E : Finset (Fin G.nE)) (source : Fin G.nV)
    (i : Fin (h + (activeEdgeKeys E).card)) : Finset (Fin (h + (activeEdgeKeys E).card)) :=
  if hi : i.val < h then ∅ else
    let e := rawEdgeAt E ⟨i.val - h, by omega⟩
    if G.src e = source then Finset.univ.image (rawSourceLabel E)
    else (E.attach.filter fun p => G.dst p.1 = G.src e).image fun p => rawEdgeLabel h E p.1 p.2

private theorem rawParents_edgeLabel (E : Finset (Fin G.nE)) (source : Fin G.nV)
    (e : Fin G.nE) (he : e ∈ E) :
    rawParents h E source (rawEdgeLabel h E e he) =
      if G.src e = source then Finset.univ.image (rawSourceLabel E)
      else (E.attach.filter fun p => G.dst p.1 = G.src e).image fun p => rawEdgeLabel h E p.1 p.2 := by
  have hn : ¬ (rawEdgeLabel h E e he).val < h := by
    change ¬ h + (rawEdgeRank E e he).val < h
    omega
  unfold rawParents
  rw [dif_neg hn]
  have hidx : (⟨(rawEdgeLabel h E e he).val - h, by
    have := (rawEdgeLabel h E e he).isLt
    omega⟩ : Fin (activeEdgeKeys E).card) = rawEdgeRank E e he := Fin.ext (by
      change h + (rawEdgeRank E e he).val - h = _
      omega)
  rw [hidx, rawEdgeAt_rank]

private theorem rawParents_sourceLabel (E : Finset (Fin G.nE)) (source : Fin G.nV) (k : Fin h) :
    rawParents h E source (rawSourceLabel E k) = ∅ := dif_pos k.isLt

private theorem rawLabel_cases (E : Finset (Fin G.nE)) (i : Fin (h + (activeEdgeKeys E).card)) :
    (∃ k : Fin h, i = rawSourceLabel E k) ∨ ∃ (e : Fin G.nE) (he : e ∈ E), i = rawEdgeLabel h E e he := by
  by_cases hsmall : i.val < h
  · exact Or.inl ⟨⟨i.val, hsmall⟩, Fin.ext rfl⟩
  · let r : Fin (activeEdgeKeys E).card := ⟨i.val - h, by omega⟩
    refine Or.inr ⟨rawEdgeAt E r, rawEdgeAt_mem E r, Fin.ext ?_⟩
    change i.val = h + (rawEdgeRank E (rawEdgeAt E r) _).val
    rw [rawEdgeRank_at]
    dsimp [r]
    omega

private theorem path_predecessor {s t : Fin G.nV} {P : List (Fin G.nE)} {e : Fin G.nE}
    (hP : IsEdgePath G s t P) (he : e ∈ P) (hne : G.src e ≠ s) :
    ∃ p ∈ P, G.dst p = G.src e := by
  induction P generalizing s with
  | nil => simp at he
  | cons p P ih =>
    rcases hP with ⟨hps, hP⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact (hne hps).elim
    · by_cases hprev : G.dst p = G.src e
      · exact ⟨p, List.mem_cons_self, hprev⟩
      · obtain ⟨q, hq, heq⟩ := ih hP he (Ne.symm hprev)
        exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩

private theorem path_snoc {s t : Fin G.nV} (P : List (Fin G.nE)) (e : Fin G.nE)
    (hp : IsEdgePath G s t (P ++ [e])) : IsEdgePath G s (G.src e) P ∧ G.dst e = t := by
  induction P generalizing s with
  | nil => exact ⟨hp.1.symm, hp.2⟩
  | cons p P ih =>
    obtain ⟨hps, hp'⟩ := hp
    obtain ⟨ht, hd⟩ := ih hp'
    exact ⟨⟨hps, ht⟩, hd⟩

private theorem path_start_le {s t : Fin G.nV} {P : List (Fin G.nE)}
    (hP : IsEdgePath G s t P) : s ≤ t := by
  induction P generalizing s with
  | nil => exact (le_of_eq hP)
  | cons e P ih => exact (hP.1.symm.trans_le (G.acyclic e).le).trans (ih hP.2)

private theorem path_start_lt {s t : Fin G.nV} {P : List (Fin G.nE)}
    (hP : IsEdgePath G s t P) (hne : P ≠ []) : s < t := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons e P => exact lt_of_lt_of_le (hP.1 ▸ G.acyclic e) (path_start_le hP.2)

private def rawDAG (h : ℕ) (hh : 0 < h) (E : Finset (Fin G.nE)) (source : Fin G.nV)
    (incoming : ∀ e ∈ E, G.src e ≠ source → ∃ p ∈ E, G.dst p = G.src e)
    (sinkLabels : Fin N → Fin h → Fin (h + (activeEdgeKeys E).card)) : SubtreeDAG N h where
  n := h + (activeEdgeKeys E).card
  hn := Nat.le_add_right _ _
  parents := rawParents h E source
  parents_lt i p hp := by
    rcases rawLabel_cases (h := h) E i with ⟨k, rfl⟩ | ⟨e, he, rfl⟩
    · rw [rawParents_sourceLabel] at hp
      exact (Finset.notMem_empty _ hp).elim
    · rw [rawParents_edgeLabel] at hp
      split_ifs at hp with hsrc
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
        change k.val < h + (rawEdgeRank E e he).val
        omega
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have hdst := (Finset.mem_filter.mp hq).2
        exact rawEdgeLabel_lt E q.2 he (hdst ▸ G.acyclic q.1)
  parents_source i hi := dif_pos hi
  parents_nonempty i hi := by
    rcases rawLabel_cases (h := h) E i with ⟨k, rfl⟩ | ⟨e, he, rfl⟩
    · have := k.isLt
      change h ≤ k.val at hi
      omega
    · rw [rawParents_edgeLabel]
      split_ifs with hsrc
      · exact ⟨rawSourceLabel E ⟨0, hh⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · obtain ⟨p, hp, hdst⟩ := incoming e he hsrc
        exact ⟨rawEdgeLabel h E p hp, Finset.mem_image.mpr
          ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdst⟩, rfl⟩⟩
  sinks := sinkLabels

private theorem rawPath_lift {h : ℕ} (hh : 0 < h) (E : Finset (Fin G.nE)) (source : Fin G.nV)
    (incoming : ∀ e ∈ E, G.src e ≠ source → ∃ p ∈ E, G.dst p = G.src e)
    (sinkLabels : Fin N → Fin h → Fin (h + (activeEdgeKeys E).card)) (k : Fin h)
    {t : Fin G.nV} {P : List (Fin G.nE)} (hP : IsEdgePath G source t P)
    (hE : ∀ e ∈ P, e ∈ E) :
    ∃ v K, VertexPathFromS (rawDAG h hh E source incoming sinkLabels) v K ∧
      (∀ x ∈ K, x = rawSourceLabel E k ∨ ∃ (e : Fin G.nE) (he : e ∈ E),
        e ∈ P ∧ x = rawEdgeLabel h E e he) ∧
      (P = [] → v = rawSourceLabel E k) ∧
      (∀ e, P.getLast? = some e → ∃ he : e ∈ E, v = rawEdgeLabel h E e he ∧ G.dst e = t) := by
  induction P using List.reverseRecOn generalizing t with
  | nil =>
    refine ⟨rawSourceLabel E k, [rawSourceLabel E k], .source _ k.isLt, ?_, fun _ => rfl, ?_⟩
    · intro x hx
      exact Or.inl (List.mem_singleton.mp hx)
    · simp
  | append_singleton P e ih =>
    obtain ⟨hprefix, hd⟩ := path_snoc P e hP
    obtain ⟨v, K, hK, hlabels, hnil, hlast⟩ := ih hprefix
      (fun p hp => hE p (List.mem_append_left _ hp))
    have he : e ∈ E := hE e (by simp)
    have hpar : v ∈ (rawDAG h hh E source incoming sinkLabels).parents (rawEdgeLabel h E e he) := by
      change v ∈ rawParents h E source (rawEdgeLabel h E e he)
      rw [rawParents_edgeLabel]
      by_cases hp : P = []
      · have hs : source = G.src e := by
          rw [hp] at hprefix
          exact hprefix
        rw [if_pos hs.symm, hnil hp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · have hne : G.src e ≠ source := (path_start_lt hprefix hp).ne'
        rw [if_neg hne]
        cases hlast' : P.getLast? with
        | none => exact (hp (List.getLast?_eq_none_iff.mp hlast')).elim
        | some p =>
          obtain ⟨hpE, hpv, hpd⟩ := hlast p (by simp [hlast'])
          rw [hpv]
          exact Finset.mem_image.mpr ⟨⟨p, hpE⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hpd⟩, rfl⟩
    let label : Fin (rawDAG h hh E source incoming sinkLabels).n := rawEdgeLabel h E e he
    refine ⟨label, K ++ [label], .step hK hpar, ?_, by simp, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hlabels x hx with hx | ⟨p, hp, hpP, hl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨p, hp, List.mem_append_left _ hpP, hl⟩
      · exact Or.inr ⟨e, he, by simp, List.mem_singleton.mp hx⟩
    · intro p hp
      have hp' : p = e := by simpa using hp.symm
      subst p
      exact ⟨he, rfl, hd⟩

/-- One set of `h` edge-disjoint source-to-sink paths for each sink. -/
structure MulticastPathSelection {N h : ℕ} (𝒩 : MulticastNetwork N h) where
  paths : Fin N → Fin h → List (Fin 𝒩.graph.nE)
  directed : ∀ j k, IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) (paths j k)
  disjoint : ∀ j k l, k ≠ l → List.Disjoint (paths j k) (paths j l)

theorem exists_multicastPathSelection {N h : ℕ} (𝒩 : MulticastNetwork N h)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) : Nonempty (MulticastPathSelection 𝒩) := by
  have hp (j : Fin N) := (𝒩.minCut j).resolve_left (hsink j)
  choose paths hp hd using hp
  exact ⟨⟨paths, hp, hd⟩⟩

/-- Keep precisely the union of the chosen paths and attach the virtual sources. The
chosen paths give disjoint witnesses in the raw DAG. -/
def rawSubtreeDAGOfPaths {N h : ℕ} (hh : 0 < h) (𝒩 : MulticastNetwork N h)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) (P : MulticastPathSelection 𝒩) : RawSubtreeDAGOf 𝒩 := by
  let paths := P.paths
  have hp := P.directed
  have hd := P.disjoint
  let E : Finset (Fin 𝒩.graph.nE) := Finset.univ.biUnion fun jk : Fin N × Fin h =>
    (paths jk.1 jk.2).toFinset
  have hE (j : Fin N) (k : Fin h) (e : Fin 𝒩.graph.nE) (he : e ∈ paths j k) : e ∈ E :=
    Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_univ _, List.mem_toFinset.mpr he⟩
  have hinc (e : Fin 𝒩.graph.nE) (he : e ∈ E) (hne : 𝒩.graph.src e ≠ 𝒩.source) :
      ∃ p ∈ E, 𝒩.graph.dst p = 𝒩.graph.src e := by
    obtain ⟨⟨j, k⟩, _, he'⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp', hdst⟩ := path_predecessor (hp j k) (List.mem_toFinset.mp he') hne
    exact ⟨p, hE j k p hp', hdst⟩
  have hl (j : Fin N) (k : Fin h) : ∃ e, (paths j k).getLast? = some e := by
    cases hlast : (paths j k).getLast? with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have hnil := List.getLast?_eq_none_iff.mp hlast
      have hst : 𝒩.source = 𝒩.sinks j := by
        have hpath : IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) (paths j k) := hp j k
        rw [hnil] at hpath
        exact hpath
      exact (hsink j hst.symm).elim
  choose last hlast using hl
  let sinkLabels (j : Fin N) (k : Fin h) := rawEdgeLabel h E (last j k)
    (hE j k _ (List.mem_of_getLast? (hlast j k)))
  let Δ := rawDAG h hh E 𝒩.source hinc sinkLabels
  let labels (e : Fin 𝒩.graph.nE) : Option (Fin Δ.n) :=
    if he : e ∈ E then some (rawEdgeLabel h E e he) else none
  have hlift (j : Fin N) (k : Fin h) := rawPath_lift hh E 𝒩.source hinc sinkLabels k (hp j k) (hE j k)
  have hexact (j : Fin N) (k : Fin h) : ∃ K, VertexPathFromS Δ (sinkLabels j k) K ∧
      (∀ x ∈ K, x = rawSourceLabel E k ∨ ∃ (e : Fin 𝒩.graph.nE) (he : e ∈ E),
        e ∈ paths j k ∧ x = rawEdgeLabel h E e he) ∧ 𝒩.graph.dst (last j k) = 𝒩.sinks j := by
    obtain ⟨v, K, hK, hm, _, hvl⟩ := hlift j k
    obtain ⟨_, hv, hdst⟩ := hvl (last j k) (hlast j k)
    change v = sinkLabels j k at hv
    exact ⟨K, hv ▸ hK, hm, hdst⟩
  refine { dag := Δ, edgeLabel := labels, incoming := ?_, sink_cover := ?_, sink_paths := ?_ }
  · intro e hsrc w hw
    by_cases he : e ∈ E
    · have hw' : (rawEdgeLabel h E e he : Fin Δ.n) = w := by
        change (if hmem : e ∈ E then some (rawEdgeLabel h E e hmem) else none) = some w at hw
        rw [dif_pos he] at hw
        exact Option.some.inj hw
      subst w
      refine ⟨Nat.le_add_right _ _, ?_⟩
      intro p hp'
      change p ∈ rawParents h E 𝒩.source (rawEdgeLabel h E e he) at hp'
      rw [rawParents_edgeLabel, if_neg hsrc] at hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
      exact ⟨q.1, (Finset.mem_filter.mp hq).2, by simp [labels, q.2]⟩
    · simp [labels, he] at hw
  · intro j _ k
    refine ⟨last j k, (hexact j k).choose_spec.2.2, ?_⟩
    have hmem := hE j k _ (List.mem_of_getLast? (hlast j k))
    simp [labels, hmem, Δ, rawDAG, sinkLabels]
  · intro j
    choose K hK hm _ using hexact j
    refine ⟨sinkLabels j, K, fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k), hK, ?_⟩
    intro k l hkl x hx hy
    rcases hm k x hx with hx | ⟨e, he, heK, hlK⟩ <;>
      rcases hm l x hy with hy | ⟨p, hp, hpL, hlL⟩
    · have hval := congr_arg (fun i : Fin Δ.n => i.val) (hx.symm.trans hy)
      exact hkl (Fin.ext hval)
    · have heq := congr_arg Fin.val (hx.symm.trans hlL)
      change k.val = h + (rawEdgeRank E p hp).val at heq
      have := k.isLt
      omega
    · have heq := congr_arg Fin.val (hlK.symm.trans hy)
      change h + (rawEdgeRank E e he).val = l.val at heq
      have := l.isLt
      omega
    · have heq := rawEdgeLabel_inj E (hlK.symm.trans hlL)
      exact hd j k l hkl heK (heq.symm ▸ hpL)

/-- Every positive-rate network with non-source sinks admits a reduced subtree DAG. -/
theorem exists_reduced_subtree_dag {N h : ℕ} (hh : 0 < h) (𝒩 : MulticastNetwork N h)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) : Nonempty (ReducedSubtreeDAGOf 𝒩) := by
  obtain ⟨P⟩ := exists_multicastPathSelection 𝒩 hsink
  exact ⟨(rawSubtreeDAGOfPaths hh 𝒩 hsink P).reduce⟩

/-- The paper's `k₂(𝒩)`, minimizing over the reduced DAGs produced by path selection. -/
def k2NetOfPaths {N : ℕ} (𝒩 : MulticastNetwork N 3)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) : ℕ :=
  sInf {k : ℕ | ∃ P : MulticastPathSelection 𝒩,
    (rawSubtreeDAGOfPaths (by decide) 𝒩 hsink P).reduce.dag.k2 = k}

theorem exists_path_subtree_minimizer {N : ℕ} (𝒩 : MulticastNetwork N 3)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) :
    ∃ P : MulticastPathSelection 𝒩,
      (rawSubtreeDAGOfPaths (by decide) 𝒩 hsink P).reduce.dag.k2 = k2NetOfPaths 𝒩 hsink := by
  obtain ⟨P⟩ := exists_multicastPathSelection 𝒩 hsink
  exact Nat.sInf_mem (show {k : ℕ | ∃ P : MulticastPathSelection 𝒩,
      (rawSubtreeDAGOfPaths (by decide) 𝒩 hsink P).reduce.dag.k2 = k}.Nonempty from
    ⟨_, P, rfl⟩)

end

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
