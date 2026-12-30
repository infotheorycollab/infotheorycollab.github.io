import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkFlow
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkCode

/-!
# Theorem 4 (`thm:single-sink`): Single-Sink Source-Tap and Linkable Upstream-Cut Capacity

Formalizes Section VI.A of the manuscript:
- Ancestor-closed upstream region `S₀` (`s ∈ S₀`, `t ∉ S₀`, `δ⁻(S₀) = ∅`) and linkable boundary cut
  `D = δ⁺(S₀)` (via `|D|` edge-disjoint directed paths in `G[S₀] ∪ D` from `s` ending at each `d ∈ D`).
- Contraction `contractDAG G S₀ t` collapsing `S₀` to a super-source `s'`, preserving acyclicity,
  `F' = F`, `U(G') = U(G)`, and lifting the `G'` scalar linear code over `GaloisField 2 m` to `G`.
- **Theorem 4 (`theorem4_single_sink_capacity`)**:
  1. `C_s^w(G, {t}, Z) = C_s^p(G, {t}, Z) = U`.
  2. For every `m ≥ 1` with `2^m > |Z| (F L_path + F - U)`, a blocklength-`m` scalar linear code
     over `GaloisField 2 m` achieves exact rate `U` with zero decoding error and exact perfect secrecy.
  3. `U` is obtained from `|Z|` unit-capacity maximum-flow computations (each terminating in at most
     `|E|` augmentations).
-/

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge Finset BigOperators

private lemma ss_mutualInfo_map_prod_snd_equiv {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (e : β ≃ γ) :
    mutualInfo (P.map (Equiv.prodCongr (Equiv.refl α) e)) = mutualInfo P := by
  classical
  let eY := Equiv.prodCongr (Equiv.refl α) e
  unfold mutualInfo
  have hfst : (P.map eY).fst = P.fst := by
    ext a; simp only [ProbDist.fst, ProbDist.map]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (a, b)]
    · simp [eY]
    · intro x _ hx
      have hne : eY x ≠ (a, e b) := fun h => hx (eY.injective h)
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsnd : (P.map eY).snd = P.snd.map e := by
    ext c; simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    have h1 : ∀ x : α × β, (∑ a : α, if eY x = (a, c) then P.pmf x else 0) =
        if e x.2 = c then P.pmf x else 0 := by
      intro ⟨a0, b0⟩
      rw [Finset.sum_eq_single a0]
      · simp [eY]
      · intro a1 _ ha1; rw [if_neg (fun h => ha1 (congrArg Prod.fst h).symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ x : α × β, if e x.2 = c then P.pmf x else 0)
    · exact Finset.sum_congr rfl fun x _ => by convert h1 x
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : e b = c <;> simp [hb]
  rw [hfst, hsnd, shannonEntropy_map_equiv e, shannonEntropy_map_equiv eY]

private lemma ss_wiretapLeakage_eq {G G' : WiretapDAG} {m K : ℕ}
    (c : WiretapCode G m K) (c' : WiretapCode G' m K)
    (eR : Fin c.numRand ≃ Fin c'.numRand)
    (hdist : ∀ (msg : Fin K) (r : Fin c.numRand), c.inputDist.pmf (msg, r) = c'.inputDist.pmf (msg, eR r))
    (Z : Finset (Fin G.numE)) (Z' : Finset (Fin G'.numE)) (eZ : Z ≃ Z')
    (heval : ∀ (msg : Fin K) (r : Fin c.numRand) (e : Z),
      c.evalEdge msg r e.1 = c'.evalEdge msg (eR r) (eZ e).1) :
    c.wiretapLeakage Z = c'.wiretapLeakage Z' := by
  let eY : (Fin K × (Z' → (Fin m → Bool))) ≃ (Fin K × (Z → (Fin m → Bool))) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr eZ.symm (Equiv.refl _))
  have hdist_eq : c.tapJointDist Z = (c'.tapJointDist Z').map eY := by
    classical
    apply probDist_ext; rintro ⟨msg, y⟩
    simp only [WiretapCode.tapJointDist, ProbDist.map]
    symm
    trans (∑ x : Fin K × (Z' → (Fin m → Bool)), ∑ p : Fin K × Fin c'.numRand,
        if eY x = (msg, y) ∧ (p.1, fun e' : Z' => c'.evalEdge p.1 p.2 e'.1) = x then c'.inputDist.pmf p else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : eY x = (msg, y)
      · simp only [hx, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun p _ => by
          by_cases hp : (p.1, fun e' : Z' => c'.evalEdge p.1 p.2 e'.1) = x <;> simp [hp]
      · simp only [hx, ↓reduceIte, false_and, Finset.sum_const_zero]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (Fin K)) eR)]
    refine Finset.sum_congr rfl fun ⟨m0, r0⟩ _ => ?_
    rw [Finset.sum_eq_single (m0, fun e' : Z' => c'.evalEdge m0 (eR r0) e'.1)]
    · have hfun : eY (m0, fun e' : Z' => c'.evalEdge m0 (eR r0) e'.1) = (m0, fun e : Z => c.evalEdge m0 r0 e.1) := by
        simp only [eY, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq, true_and]
        funext e
        simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
        exact (heval m0 r0 e).symm
      simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, and_true, hfun, ← hdist m0 r0]
      by_cases hcond : (m0, fun e : Z => c.evalEdge m0 r0 e.1) = (msg, y) <;> simp [hcond]
    · intro x _ hx; rw [if_neg (fun h => hx h.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold WiretapCode.wiretapLeakage
  rw [hdist_eq]
  exact ss_mutualInfo_map_prod_snd_equiv (c'.tapJointDist Z') (Equiv.arrowCongr eZ.symm (Equiv.refl _))

/-! ## 1. Ancestor-Closed Upstream Region and Linkable Cut -/

/-- `S₀ ⊆ V` is an ancestor-closed upstream region with respect to sink `t` if
`G.source ∈ S₀`, `t ∉ S₀`, and no edge enters `S₀` from outside `S₀` (`δ⁻(S₀) = ∅`). -/
def IsAncestorClosed (G : WiretapDAG) (S₀ : Finset (Fin G.numV)) (t : Fin G.numV) : Prop :=
  G.source ∈ S₀ ∧ t ∉ S₀ ∧ ∀ e : Fin G.numE, G.head e ∈ S₀ → G.tail e ∈ S₀

/-- The boundary cut `D = δ⁺(S₀)` is linkable from `G.source` if there exist `|D|` edge-disjoint
directed paths in `G[S₀] ∪ D` starting at `G.source` whose final edges are the distinct elements
of `D`, with every non-final edge lying inside `G[S₀]` (both endpoints in `S₀`). -/
structure IsLinkableCut (G : WiretapDAG) (S₀ : Finset (Fin G.numV)) where
  /-- For each `d ∈ δ⁺(S₀)`, the prefix path in `G[S₀]` from `G.source` to `G.tail d`. -/
  prefixPath : { d : Fin G.numE // d ∈ G.cutEdges S₀ } → List (Fin G.numE)
  prefix_valid : ∀ d, G.IsDirPath G.source (G.tail d.1) (prefixPath d)
  prefix_in_S0 : ∀ d, ∀ e ∈ prefixPath d, G.tail e ∈ S₀ ∧ G.head e ∈ S₀
  /-- The full paths `prefixPath d ++ [d.1]` are pairwise edge-disjoint. -/
  paths_disjoint : ∀ d₁ d₂, d₁ ≠ d₂ →
    ∀ e, e ∈ prefixPath d₁ ++ [d₁.1] → e ∉ prefixPath d₂ ++ [d₂.1]

/-- When `S₀ = {G.source}` and `inEdges G.source = ∅`, `D = outEdges G.source` is trivially linkable
via empty prefixes (`prefixPath d = []`). -/
def isLinkableCut_singleton (G : WiretapDAG) (t : Fin G.numV) (hst : G.source ≠ t)
    (hs_in : G.inEdges G.source = ∅) :
    IsAncestorClosed G {G.source} t ∧ Nonempty (IsLinkableCut G {G.source}) := by
  refine ⟨⟨Finset.mem_singleton_self _, fun h => hst (Finset.mem_singleton.mp h).symm, fun e he => ?_⟩, ?_⟩
  · exfalso
    have hmem : e ∈ G.inEdges G.source := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp he⟩
    rw [hs_in] at hmem; exact Finset.notMem_empty e hmem
  · refine ⟨{
      prefixPath := fun _ => []
      prefix_valid := fun d => (Finset.mem_singleton.mp (Finset.mem_filter.mp d.2).2.1).symm
      prefix_in_S0 := fun _ _ he => by cases he
      paths_disjoint := fun d₁ d₂ hne e he₁ he₂ => by
        simp only [List.nil_append, List.mem_singleton] at he₁ he₂
        exact hne (Subtype.ext (he₁.symm.trans he₂)) }⟩

/-! ## 2. Contracting `S₀` to a Super-Source `s'` -/

section Contraction

variable (G : WiretapDAG) (S₀ : Finset (Fin G.numV)) (t : Fin G.numV) (hAC : IsAncestorClosed G S₀ t)

/-- Vertices of the contracted DAG: `none` is the super-source `s'`, `some v` for `v ∉ S₀`. -/
abbrev ContractV := Option { v : Fin G.numV // v ∉ S₀ }

/-- Edges of the contracted DAG: all edges `e` with `G.head e ∉ S₀` (i.e., `D ∪ E(G \ S₀)`). -/
abbrev ContractE := { e : Fin G.numE // G.head e ∉ S₀ }

/-- Vertex map `V(G) → ContractV`: collapses `S₀` to `none`. -/
def contractVMap (v : Fin G.numV) : ContractV G S₀ :=
  if hv : v ∈ S₀ then none else some ⟨v, hv⟩

noncomputable def equivContractV : ContractV G S₀ ≃ Fin (Fintype.card (ContractV G S₀)) :=
  Fintype.equivFin (ContractV G S₀)

noncomputable def equivContractE : ContractE G S₀ ≃ Fin (Fintype.card (ContractE G S₀)) :=
  Fintype.equivFin (ContractE G S₀)

/-- Contract a wiretap set `Z ⊆ D = cutEdges S₀` into edges of the contracted DAG. -/
noncomputable def contractTap (Z : Finset (Fin G.numE)) (hZ : Z ⊆ G.cutEdges S₀) :
    Finset (Fin (Fintype.card (ContractE G S₀))) :=
  Z.attach.image fun e => equivContractE G S₀ ⟨e.1, (Finset.mem_filter.mp (hZ e.2)).2.2⟩

/-- The contracted DAG `G'` obtained by collapsing `S₀` to super-source `s'`. -/
noncomputable def contractDAG (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.cutEdges S₀) : WiretapDAG where
  numV := Fintype.card (ContractV G S₀)
  numE := Fintype.card (ContractE G S₀)
  source := equivContractV G S₀ none
  sinks := {equivContractV G S₀ (some ⟨t, hAC.2.1⟩)}
  wiretaps := G.wiretaps.attach.image fun Z => contractTap G S₀ Z.1 (hZ_sub Z.1 Z.2)
  tail := fun e => equivContractV G S₀ (contractVMap G S₀ (G.tail ((equivContractE G S₀).symm e).1))
  head := fun e => equivContractV G S₀ (some ⟨G.head ((equivContractE G S₀).symm e).1, ((equivContractE G S₀).symm e).2⟩)
  topoOrd := fun v =>
    match (equivContractV G S₀).symm v with
    | none => 0
    | some u => G.topoOrd u.1 + 1
  acyclic := fun e => by
    simp only [Equiv.symm_apply_apply]
    set e0 := (equivContractE G S₀).symm e
    unfold contractVMap
    split_ifs with ht0
    · exact Nat.succ_pos _
    · exact Nat.add_lt_add_right (G.acyclic e0.1) 1
  sinks_nonempty := ⟨equivContractV G S₀ (some ⟨t, hAC.2.1⟩), Finset.mem_singleton_self _⟩
  source_not_sink := by
    simp only [Finset.mem_singleton]
    intro h
    have := (equivContractV G S₀).injective h
    cases this
  wiretaps_nonempty := by
    obtain ⟨Z₀, hZ₀⟩ := G.wiretaps_nonempty
    exact ⟨contractTap G S₀ Z₀ (hZ_sub Z₀ hZ₀), Finset.mem_image.mpr ⟨⟨Z₀, hZ₀⟩, Finset.mem_attach _ _, rfl⟩⟩

lemma contractDAG_inEdges_source_empty (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.cutEdges S₀) :
    (contractDAG G S₀ t hAC hZ_sub).inEdges (contractDAG G S₀ t hAC hZ_sub).source = ∅ := by
  ext e
  simp only [WiretapDAG.inEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  have := (equivContractV G S₀).injective h
  cases this

lemma contractDAG_wiretaps_sub_outEdges (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.cutEdges S₀) :
    ∀ Z' ∈ (contractDAG G S₀ t hAC hZ_sub).wiretaps,
      Z' ⊆ (contractDAG G S₀ t hAC hZ_sub).outEdges (contractDAG G S₀ t hAC hZ_sub).source := by
  intro Z' hZ' e' he'
  rcases Finset.mem_image.mp hZ' with ⟨⟨Z, hZ⟩, _, rfl⟩
  rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
  have htS : G.tail e ∈ S₀ := (Finset.mem_filter.mp (hZ_sub Z hZ he)).2.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [contractDAG, contractVMap, htS]⟩

/-- Cut equality: for every `Z ⊆ D = cutEdges S₀`, when `D` is linkable from `G.source`,
`minCutWithout G' Z' s' t' = minCutWithout G Z s t`. -/
lemma contractDAG_minCutWithout_eq (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.cutEdges S₀)
    (hLink : IsLinkableCut G S₀) (Z : Finset (Fin G.numE)) (hZ : Z ⊆ G.cutEdges S₀) :
    let G' := contractDAG G S₀ t hAC hZ_sub
    let t' := equivContractV G S₀ (some ⟨t, hAC.2.1⟩)
    let hst' : G'.source ≠ t' := fun h => nomatch (equivContractV G S₀).injective h
    let hst : G.source ≠ t := fun h => hAC.2.1 (h ▸ hAC.1)
    G'.minCutWithout (contractTap G S₀ Z hZ) G'.source t' hst' = G.minCutWithout Z G.source t hst := by
  classical
  intro G' t' hst' hst
  apply le_antisymm
  · -- G'.minCutWithout Z' ≤ G.minCutWithout Z:
    -- By Menger in G' - Z', there are k = minCutWithout G' Z' edge-disjoint s'-t' paths in G' - Z'.
    -- Prepending the edge-disjoint linking prefixes in G[S₀] yields k edge-disjoint s-t paths in G - Z,
    -- which gives k ≤ |cutEdges A \ Z| for every s-t cut A in G!
    obtain ⟨paths', hpaths', hnotZ', hdisj'⟩ := menger_dag G' (contractTap G S₀ Z hZ) hst'
      (contractDAG_inEdges_source_empty G S₀ t hAC hZ_sub)
    obtain ⟨A, hsA, htA, hA_eq⟩ := G.exists_minCutWithout Z hst
    rw [← hA_eq]
    -- Build k edge-disjoint s-t paths in G - Z
    have hne' : ∀ i, paths' i ≠ [] := fun i h => hst' (by have := hpaths' i; rw [h] at this; exact this)
    -- Map each edge e' of G' back to G
    let unE (e' : Fin G'.numE) : Fin G.numE := ((equivContractE G S₀).symm e').1
    -- For each path i, its first edge e₀' has tail in S₀ and head ∉ S₀, so unE e₀' ∈ cutEdges S₀!
    have hfirst_cut : ∀ i, unE ((paths' i).head (hne' i)) ∈ G.cutEdges S₀ := by
      intro i
      obtain ⟨e₀, es, hp⟩ := List.exists_cons_of_ne_nil (hne' i)
      have h1 := hpaths' i; rw [hp] at h1
      have htail_eq := (equivContractV G S₀).injective h1.1
      have htS : G.tail (unE e₀) ∈ S₀ := by
        unfold contractVMap at htail_eq
        by_contra hnot; simp [hnot] at htail_eq; exact hnot htail_eq
      have hhead_eq : (paths' i).head (hne' i) = e₀ := by simp [hp]
      rw [hhead_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, ((equivContractE G S₀).symm e₀).2⟩
    -- Full path in G for index i: prefixPath (firstEdge i) ++ (paths' i).map unE
    let gPath (i : Fin (G'.minCutWithout (contractTap G S₀ Z hZ) G'.source t' hst')) : List (Fin G.numE) :=
      hLink.prefixPath ⟨unE ((paths' i).head (hne' i)), hfirst_cut i⟩ ++ (paths' i).map unE
    have hgPath_valid : ∀ i, G.IsDirPath G.source t (gPath i) := by
      intro i
      refine G.isDirPath_append (hLink.prefix_valid ⟨unE ((paths' i).head (hne' i)), hfirst_cut i⟩) ?_
      -- Show (paths' i).map unE is a directed path from tail(unE (head)) to t!
      obtain ⟨e₀, es, hp⟩ := List.exists_cons_of_ne_nil (hne' i)
      have h1 := hpaths' i; rw [hp] at h1
      have hhead_eq : (paths' i).head (hne' i) = e₀ := by simp [hp]
      have hmap_eq : (paths' i).map unE = unE e₀ :: es.map unE := by rw [hp, List.map_cons]
      rw [hmap_eq]
      refine ⟨by simp [hhead_eq], ?_⟩
      -- Induct on es from head(e₀) ∉ S₀ to t
      have hrest : ∀ (u : { v : Fin G.numV // v ∉ S₀ }) (q : List (Fin G'.numE)),
          G'.IsDirPath (equivContractV G S₀ (some u)) t' q → G.IsDirPath u.1 t (q.map unE) := by
        intro u q hq
        induction q generalizing u with
        | nil =>
          have hu := Option.some.inj ((equivContractV G S₀).injective hq)
          exact congrArg Subtype.val hu
        | cons e' rs ih =>
          rcases hq with ⟨ht', hr'⟩
          have hte' := (equivContractV G S₀).injective ht'
          have htail_eq : G.tail (unE e') = u.1 := by
            unfold contractVMap at hte'
            split_ifs at hte' with hS
            · cases hte'; rfl
          exact ⟨htail_eq, ih ⟨G.head (unE e'), ((equivContractE G S₀).symm e').2⟩ hr'⟩
      exact hrest ⟨G.head (unE e₀), ((equivContractE G S₀).symm e₀).2⟩ es h1.2
    have hgPath_notZ : ∀ i, ∀ e ∈ gPath i, e ∉ Z := by
      intro i e he
      rw [List.mem_append] at he
      rcases he with hpre | hsuf
      · intro heZ
        have hh_not : G.head e ∉ S₀ := (Finset.mem_filter.mp (hZ heZ)).2.2
        exact hh_not (hLink.prefix_in_S0 _ e hpre).2
      · rcases List.mem_map.mp hsuf with ⟨e', he', rfl⟩
        intro heZ
        apply hnotZ' i e' he'
        refine Finset.mem_image.mpr ⟨⟨unE e', heZ⟩, Finset.mem_attach _ _, ?_⟩
        exact (equivContractE G S₀).apply_symm_apply e'
    have hgPath_disj : ∀ i j, i ≠ j → ∀ e, e ∈ gPath i → e ∉ gPath j := by
      intro i j hij e hei hej
      rw [List.mem_append] at hei hej
      -- Distinct paths i ≠ j have distinct first edges (since paths' are edge-disjoint!)
      have hfirst_ne : (⟨unE ((paths' i).head (hne' i)), hfirst_cut i⟩ : { d // d ∈ G.cutEdges S₀ }) ≠
          ⟨unE ((paths' j).head (hne' j)), hfirst_cut j⟩ := by
        intro hEq
        have he1 : (paths' i).head (hne' i) = (paths' j).head (hne' j) :=
          (equivContractE G S₀).symm.injective (Subtype.ext (congrArg (Subtype.val : { d // d ∈ G.cutEdges S₀ } → Fin G.numE) hEq))
        exact hdisj' i j hij ((paths' i).head (hne' i)) (List.head_mem (hne' i)) (he1 ▸ List.head_mem (hne' j))
      rcases hei with hi1 | hi2 <;> rcases hej with hj1 | hj2
      · exact hLink.paths_disjoint _ _ hfirst_ne e (List.mem_append_left _ hi1) (List.mem_append_left _ hj1)
      · rcases List.mem_map.mp hj2 with ⟨e', _, rfl⟩
        exact ((equivContractE G S₀).symm e').2 (hLink.prefix_in_S0 _ _ hi1).2
      · rcases List.mem_map.mp hi2 with ⟨e', _, rfl⟩
        exact ((equivContractE G S₀).symm e').2 (hLink.prefix_in_S0 _ _ hj1).2
      · rcases List.mem_map.mp hi2 with ⟨e₁', he₁', rfl⟩
        rcases List.mem_map.mp hj2 with ⟨e₂', he₂', hEq⟩
        have heq' : e₁' = e₂' := (equivContractE G S₀).symm.injective (Subtype.ext hEq.symm)
        exact hdisj' i j hij e₁' he₁' (heq' ▸ he₂')
    -- Every directed s-t path in G - Z must cross cutEdges A \ Z at least once!
    have hcross : ∀ i, ∃ e ∈ gPath i, e ∈ G.cutEdges A \ Z := by
      intro i
      have hwalk_cross : ∀ {u : Fin G.numV} {q : List (Fin G.numE)},
          G.IsDirPath u t q → u ∈ A → (∀ e ∈ q, e ∉ Z) → ∃ e ∈ q, e ∈ G.cutEdges A \ Z := by
        intro u q hq huA hqZ
        induction q generalizing u with
        | nil => cases hq; exact absurd huA htA
        | cons e es ih =>
          rcases hq with ⟨ht_e, hrest⟩
          by_cases hhA : G.head e ∈ A
          · obtain ⟨e', he', hcut⟩ := ih hrest hhA (fun x hx => hqZ x (List.mem_cons_of_mem e hx))
            exact ⟨e', List.mem_cons_of_mem e he', hcut⟩
          · exact ⟨e, List.mem_cons_self, Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_e.symm ▸ huA, hhA⟩, hqZ e List.mem_cons_self⟩⟩
      exact hwalk_cross (hgPath_valid i) hsA (hgPath_notZ i)
    -- Inject Fin k into cutEdges A \ Z by choosing one crossing edge per path!
    let crossEdge (i : Fin (G'.minCutWithout (contractTap G S₀ Z hZ) G'.source t' hst')) :
        { e // e ∈ G.cutEdges A \ Z } := ⟨(hcross i).choose, (hcross i).choose_spec.2⟩
    have hcross_inj : Function.Injective crossEdge := by
      intro i j hEq
      by_contra hij
      exact hgPath_disj i j hij (crossEdge i).1 (hcross i).choose_spec.1
        (congrArg Subtype.val hEq ▸ (hcross j).choose_spec.1)
    have hle := Fintype.card_le_of_injective crossEdge hcross_inj
    rw [Fintype.card_fin, Fintype.card_coe] at hle
    exact hle
  · -- G.minCutWithout Z ≤ G'.minCutWithout Z':
    -- Expand any s'-t' cut A' of G' back to A = S₀ ∪ { v ∉ S₀ | some v ∈ A' } in G!
    obtain ⟨A', hsA', htA', hA'_eq⟩ := G'.exists_minCutWithout (contractTap G S₀ Z hZ) hst'
    rw [← hA'_eq]
    let A : Finset (Fin G.numV) := Finset.univ.filter (fun v => equivContractV G S₀ (contractVMap G S₀ v) ∈ A')
    have hsA : G.source ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [contractVMap, hAC.1, ↓reduceDIte]
      exact hsA'
    have htA : t ∉ A := by
      intro hmem
      have h1 := (Finset.mem_filter.mp hmem).2
      simp only [contractVMap, hAC.2.1, ↓reduceDIte] at h1
      exact htA' h1
    refine le_trans (G.minCutWithout_le_cut Z hst hsA htA) ?_
    -- Map cutEdges A \ Z injectively into G'.cutEdges A' \ Z'
    have hmap_mem : ∀ e ∈ G.cutEdges A \ Z, G.head e ∉ S₀ := by
      intro e he hhS
      have hcut := (Finset.mem_sdiff.mp he).1
      have hhA := (Finset.mem_filter.mp hcut).2.2
      apply hhA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [contractVMap, hhS, ↓reduceDIte]
      exact hsA'
    let mapEdge : { e // e ∈ G.cutEdges A \ Z } → { e' // e' ∈ G'.cutEdges A' \ contractTap G S₀ Z hZ } :=
      fun ⟨e, he⟩ =>
        ⟨equivContractE G S₀ ⟨e, hmap_mem e he⟩, by
          have hcut := (Finset.mem_sdiff.mp he).1
          have heZ := (Finset.mem_sdiff.mp he).2
          have htA' := (Finset.mem_filter.mp (Finset.mem_filter.mp hcut).2.1).2
          have hhA' : equivContractV G S₀ (contractVMap G S₀ (G.head e)) ∉ A' := fun h =>
            (Finset.mem_filter.mp hcut).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · simpa [G', contractDAG] using htA'
          · simpa [G', contractDAG, contractVMap, hmap_mem e he] using hhA'
          · intro hmem
            rcases Finset.mem_image.mp hmem with ⟨⟨e₁, he₁Z⟩, _, hEq⟩
            have heq : e₁ = e := congrArg (Subtype.val : ContractE G S₀ → Fin G.numE) ((equivContractE G S₀).injective hEq)
            exact heZ (heq ▸ he₁Z)⟩
    have hmap_inj : Function.Injective mapEdge := by
      intro ⟨e₁, _⟩ ⟨e₂, _⟩ hEq
      have h1 := (equivContractE G S₀).injective (congrArg Subtype.val hEq)
      exact Subtype.ext (congrArg (Subtype.val : ContractE G S₀ → Fin G.numE) h1)
    have hle := Fintype.card_le_of_injective mapEdge hmap_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact hle

end Contraction

/-! ## 3. Assembled Theorem 4 (`thm:single-sink`) -/

set_option maxHeartbeats 600000 in
/-- **Theorem 4 (`thm:single-sink`, Single-Sink Source-Tap and Linkable-Cut Capacity):**
Let `G` be a unit-capacity wiretap DAG with single sink `G.sinks = {t}`, ancestor-closed
upstream region `S₀` (`s ∈ S₀, t ∉ S₀, δ⁻(S₀) = ∅`), linkable boundary cut `D = δ⁺(S₀)`,
and wiretaps `Z ⊆ D` for all `Z ∈ G.wiretaps`. Set `F = mincut_G(s, t)` and
`U = min_{Z ∈ Zs} mincut_{G - Z}(s, t)`, and let `L_path` be the maximum number of non-source
edges on any `s'`–`t` path in the contracted DAG `G'`. Then:
1. `C_s^w(G) = C_s^p(G) = U`.
2. For every `m ≥ 1` with `2^m > |Zs| * (F * L_path + F - U)`, there exists a blocklength-`m`
   scalar linear wiretap code over `GaloisField 2 m` achieving exact rate `U` with zero decoding
   error and exact perfect secrecy (`I(M; Y_Z) = 0`).
3. For every `Z ∈ G.wiretaps`, `mincut_{G - Z}(s, t)` is realized by a unit-capacity maximum flow
   (computing `U` via `|Zs|` max-flow computations). -/
theorem theorem4_single_sink_capacity (G : WiretapDAG) (t : Fin G.numV)
    (ht : t ∈ G.sinks) (hsingle : G.sinks = {t})
    (S₀ : Finset (Fin G.numV)) (hAC : IsAncestorClosed G S₀ t)
    (hLink : IsLinkableCut G S₀)
    (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.cutEdges S₀) :
    let hst : G.source ≠ t := fun h => G.source_not_sink (h ▸ ht)
    let F := G.minCut G.source t hst
    let U := G.edgeRemovalBound t hst
    let G' := contractDAG G S₀ t hAC hZ_sub
    let t' := equivContractV G S₀ (some ⟨t, hAC.2.1⟩)
    let Lpath := maxNonSourcePathLen G' t'
    (weakSecrecyCap G = (U : ℝ) ∧ perfectSecrecyCap G = (U : ℝ)) ∧
    (∀ (m : ℕ) (hm : 0 < m), G.wiretaps.card * (F * Lpath + F - U) < 2 ^ m →
      ∃ c : WiretapCode G m (2 ^ (m * U)),
        c.IsScalarLinearOverGF2 hm ∧
        (∀ s (hs : s ∈ G.sinks), c.sinkErrorProb s hs = 0) ∧
        (∀ Z ∈ G.wiretaps, c.wiretapLeakage Z = 0)) ∧
    ((computeEdgeRemovalBound G t hst).val = U ∧
      (computeEdgeRemovalBound G t hst).steps ≤
        G.wiretaps.card * ((G.numE + 1) * (G.numV + 1) * (G.numE + 1)) ∧
      ∀ Z ∈ G.wiretaps, ∃ f : UnitFlow G Z G.source t, f.val = G.minCutWithout Z G.source t hst) := by
  classical
  intro hst F U G' t' Lpath
  have ht' : t' ∈ G'.sinks := Finset.mem_singleton_self t'
  have hsingle' : G'.sinks = {t'} := rfl
  have hs_in' : G'.inEdges G'.source = ∅ := contractDAG_inEdges_source_empty G S₀ t hAC hZ_sub
  have hZ_sub' : ∀ Z' ∈ G'.wiretaps, Z' ⊆ G'.outEdges G'.source :=
    contractDAG_wiretaps_sub_outEdges G S₀ t hAC hZ_sub
  have hst' : G'.source ≠ t' := fun h => nomatch (equivContractV G S₀).injective h
  -- F' = F and U' = U
  have hF_eq : G'.minCut G'.source t' hst' = F := by
    have h0 := contractDAG_minCutWithout_eq G S₀ t hAC hZ_sub hLink ∅ (Finset.empty_subset _)
    have hemp : contractTap G S₀ ∅ (Finset.empty_subset _) = ∅ := by simp [contractTap]
    rw [hemp] at h0; exact h0
  have hU_eq : G'.edgeRemovalBound t' hst' = U := by
    unfold WiretapDAG.edgeRemovalBound
    apply le_antisymm
    · obtain ⟨Z, hZ, hmin⟩ := Finset.exists_mem_eq_inf' G.wiretaps_nonempty
        (fun Z => G.minCutWithout Z G.source t hst)
      change (G'.wiretaps.inf' _ _) ≤ G.wiretaps.inf' _ _
      rw [hmin]
      have hmem' : contractTap G S₀ Z (hZ_sub Z hZ) ∈ G'.wiretaps :=
        Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
      have hle := Finset.inf'_le (f := fun Z' => G'.minCutWithout Z' G'.source t' hst') hmem'
      rwa [contractDAG_minCutWithout_eq G S₀ t hAC hZ_sub hLink Z (hZ_sub Z hZ)] at hle
    · obtain ⟨Z', hZ', hmin'⟩ := Finset.exists_mem_eq_inf' G'.wiretaps_nonempty
        (fun Z' => G'.minCutWithout Z' G'.source t' hst')
      change G.wiretaps.inf' _ _ ≤ G'.wiretaps.inf' _ _
      rw [hmin']
      rcases Finset.mem_image.mp hZ' with ⟨⟨Z, hZ⟩, _, rfl⟩
      rw [contractDAG_minCutWithout_eq G S₀ t hAC hZ_sub hLink Z (hZ_sub Z hZ)]
      exact Finset.inf'_le _ hZ
  have hcard_le : G'.wiretaps.card ≤ G.wiretaps.card := by
    calc G'.wiretaps.card ≤ G.wiretaps.attach.card := Finset.card_image_le
      _ = G.wiretaps.card := Finset.card_attach
  -- Lift any code on G' to G by routing along hLink.prefixPath inside S₀!
  have hcode : ∀ (m : ℕ) (hm : 0 < m), G.wiretaps.card * (F * Lpath + F - U) < 2 ^ m →
      ∃ c : WiretapCode G m (2 ^ (m * U)),
        c.IsScalarLinearOverGF2 hm ∧
        (∀ s (hs : s ∈ G.sinks), c.sinkErrorProb s hs = 0) ∧
        (∀ Z ∈ G.wiretaps, c.wiretapLeakage Z = 0) := by
    intro m hm hfield
    have hfield' : G'.wiretaps.card * (G'.minCut G'.source t' hst' * maxNonSourcePathLen G' t' +
        G'.minCut G'.source t' hst' - G'.edgeRemovalBound t' hst') < 2 ^ m := by
      rw [hF_eq, hU_eq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hcard_le) hfield
    obtain ⟨c'0, hlin'0, herr'0, hleak'0⟩ := singleSink_sourceTap_achievability G' t' ht' hsingle' hs_in' hZ_sub' m hm hfield'
    have hcast : ∀ {a b : ℕ} (_ : a = b) (c0 : WiretapCode G' m (2 ^ (m * a))),
        c0.IsScalarLinearOverGF2 hm →
        (∀ s (hs : s ∈ G'.sinks), c0.sinkErrorProb s hs = 0) →
        (∀ Z ∈ G'.wiretaps, c0.wiretapLeakage Z = 0) →
        ∃ c1 : WiretapCode G' m (2 ^ (m * b)),
          c1.IsScalarLinearOverGF2 hm ∧
          (∀ s (hs : s ∈ G'.sinks), c1.sinkErrorProb s hs = 0) ∧
          (∀ Z ∈ G'.wiretaps, c1.wiretapLeakage Z = 0) := by
      rintro a _ rfl c0 h0 h1 h2; exact ⟨c0, h0, h1, h2⟩
    obtain ⟨c', hlin', herr', hleak'⟩ := hcast hU_eq c'0 hlin'0 herr'0 hleak'0
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : NeZero m := ⟨hm.ne'⟩
    let K := GaloisField 2 m
    obtain ⟨dK, eBits, eMsg, eKey, Lsrc', Lrel', Ldec', hLsrc', hLrel', hLdec'⟩ := hlin'
    -- Route c' on G: for each edge e in S₀ ∪ D, if e ∈ prefixPath d ++ [d.1] for a unique d ∈ D,
    -- forward the symbol c'.sourceEnc m r d'; else send 0. Outside S₀, run c'.relay!
    let onPath (d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }) (e : Fin G.numE) : Prop :=
      e ∈ hLink.prefixPath d ++ [d.1]
    -- Construct lifted code c on G
    let eToD (d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }) : Fin G'.numE :=
      equivContractE G S₀ ⟨d.1, (Finset.mem_filter.mp d.2).2.2⟩
    have heToD_src : ∀ d, G'.tail (eToD d) = G'.source := fun d => by
      simp [G', contractDAG, eToD, contractVMap, (Finset.mem_filter.mp d.2).2.1]
    -- Helper: for any edge e with tail e ∈ S₀ and e on path d, its predecessor on path d (if tail e ≠ source)
    let c : WiretapCode G m (2 ^ (m * U)) :=
      { K_pos := c'.K_pos
        numRand := c'.numRand
        numRand_pos := c'.numRand_pos
        randDist := c'.randDist
        sourceEnc := fun msg r e hs =>
          if h : ∃ d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }, onPath d e then
            c'.sourceEnc msg r (eToD h.choose) (heToD_src h.choose)
          else eBits 0
        relay := fun e hs y =>
          if hS : G.tail e ∈ S₀ then
            -- Forward along linking path if e is on some path d (unique predecessor e_prev with head e_prev = tail e)
            if h : ∃ d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }, onPath d e then
              if hprev : ∃ e_prev : Fin G.numE, G.head e_prev = G.tail e ∧ onPath h.choose e_prev then
                y hprev.choose hprev.choose_spec.1
              else eBits 0
            else eBits 0
          else
            -- Outside S₀: G.head e ∉ S₀ (since S₀ is ancestor-closed), so e corresponds to e' in G'!
            have hh_not : G.head e ∉ S₀ := fun hhS => hS (hAC.2.2 e hhS)
            let e' : Fin G'.numE := equivContractE G S₀ ⟨e, hh_not⟩
            have hs' : G'.tail e' ≠ G'.source := by
              simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte]
              intro hEq; exact nomatch (equivContractV G S₀).injective hEq
            c'.relay e' hs' fun e_in' he_in' =>
              have hhead_eq : G.head ((equivContractE G S₀).symm e_in').1 = G.tail e := by
                simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte] at he_in'
                exact congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))
              y ((equivContractE G S₀).symm e_in').1 hhead_eq
        dec := fun s hs y =>
          if hst_eq : s = t then
            c'.dec t' ht' fun e_in' he_in' =>
              have hhead_eq : G.head ((equivContractE G S₀).symm e_in').1 = s := by
                simp only [G', contractDAG, t'] at he_in'
                exact (congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))).trans hst_eq.symm
              y ((equivContractE G S₀).symm e_in').1 hhead_eq
          else eMsg.symm 0 }
    -- Prove invariant 1: for every d ∈ D and every e ∈ prefixPath d ++ [d.1],
    -- c.evalEdge msg r e = c'.sourceEnc msg r (eToD d) (heToD_src d)!
    have heval_link : ∀ msg r (d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }) (e : Fin G.numE),
        onPath d e → c.evalEdge msg r e = c'.sourceEnc msg r (eToD d) (heToD_src d) := by
      intro msg r d e he
      induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
      | ind k ih =>
        have hd_uniq : ∀ d' : { d : Fin G.numE // d ∈ G.cutEdges S₀ }, onPath d' e → d' = d := fun d' hd' => by
          by_contra hne; exact hLink.paths_disjoint d' d hne e hd' he
        have hex : ∃ d', onPath d' e := ⟨d, he⟩
        have hch : hex.choose = d := hd_uniq hex.choose hex.choose_spec
        by_cases hs : G.tail e = G.source
        · rw [c.evalEdge_source msg r e hs]
          simp only [c, hex, ↓reduceDIte]
          generalize_proofs hp1; revert hp1; rw [hch]; intro _; rfl
        · have htS : G.tail e ∈ S₀ := by
            dsimp only [onPath] at he
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with hpre | rfl
            · exact (hLink.prefix_in_S0 d e hpre).1
            · exact (Finset.mem_filter.mp d.2).2.1
          rw [c.evalEdge_relay msg r e hs]
          simp only [c, htS, hex, ↓reduceDIte]
          -- Find predecessor of e on full path `hLink.prefixPath d ++ [d.1]`
          have hfull_dir : G.IsDirPath G.source (G.head d.1) (hLink.prefixPath d ++ [d.1]) :=
            G.isDirPath_append (hLink.prefix_valid d) ⟨rfl, rfl⟩
          have hprev_ex : ∃ e_prev : Fin G.numE, G.head e_prev = G.tail e ∧ onPath hex.choose e_prev := by
            rw [hch]
            -- Since tail e ≠ source and full path starts at source, e is not the first edge of full path
            have hfind : ∀ (u : Fin G.numV) (q : List (Fin G.numE)),
                G.IsDirPath u (G.head d.1) q → e ∈ q → G.tail e ≠ u →
                ∃ e_prev, G.head e_prev = G.tail e ∧ e_prev ∈ q := by
              intro u q hq heq hne_u
              induction q generalizing u with
              | nil => cases heq
              | cons x xs ihq =>
                rcases List.mem_cons.mp heq with rfl | hxs
                · exact absurd hq.1 hne_u
                · by_cases h1 : G.tail e = G.head x
                  · exact ⟨x, h1.symm, List.mem_cons_self⟩
                  · obtain ⟨ep, hh, hm⟩ := ihq (G.head x) hq.2 hxs h1
                    exact ⟨ep, hh, List.mem_cons_of_mem x hm⟩
            exact hfind G.source (hLink.prefixPath d ++ [d.1]) hfull_dir he hs
          simp only [hprev_ex, ↓reduceDIte]
          have hlt : G.topoOrd (G.tail hprev_ex.choose) < k :=
            calc G.topoOrd (G.tail hprev_ex.choose)
                < G.topoOrd (G.head hprev_ex.choose) := G.acyclic hprev_ex.choose
              _ = G.topoOrd (G.tail e) := congrArg G.topoOrd hprev_ex.choose_spec.1
              _ = k := hord
          have hon_d : onPath d hprev_ex.choose := hch ▸ hprev_ex.choose_spec.2
          exact ih (G.topoOrd (G.tail hprev_ex.choose)) hlt hprev_ex.choose hon_d rfl
    -- Prove invariant 2: for every edge e' of G', c.evalEdge msg r (unE e') = c'.evalEdge msg r e'!
    have heval_contract : ∀ msg r (e' : Fin G'.numE),
        c.evalEdge msg r ((equivContractE G S₀).symm e').1 = c'.evalEdge msg r e' := by
      intro msg r e'
      induction hord : G'.topoOrd (G'.tail e') using Nat.strong_induction_on generalizing e' with
      | ind k ih =>
        set e0 := (equivContractE G S₀).symm e'
        by_cases htS : G.tail e0.1 ∈ S₀
        · -- e0.1 ∈ cutEdges S₀!
          have hd_mem : e0.1 ∈ G.cutEdges S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, e0.2⟩
          have hs' : G'.tail e' = G'.source := by
            simp only [G', contractDAG, e0, contractVMap, htS, ↓reduceDIte]
          rw [c'.evalEdge_source msg r e' hs']
          have he_eq : eToD ⟨e0.1, hd_mem⟩ = e' := (equivContractE G S₀).apply_symm_apply e'
          have h1 := heval_link msg r ⟨e0.1, hd_mem⟩ e0.1 (by simp [onPath])
          rw [h1]; generalize_proofs hp1; revert hp1; rw [he_eq]; intro _; rfl
        · -- G.tail e0.1 ∉ S₀: both c and c' use relay!
          have hs : G.tail e0.1 ≠ G.source := fun h => htS (h ▸ hAC.1)
          have hs' : G'.tail e' ≠ G'.source := by
            simp only [G', contractDAG, e0, contractVMap, htS, ↓reduceDIte]
            intro hEq; exact nomatch (equivContractV G S₀).injective hEq
          rw [c.evalEdge_relay msg r e0.1 hs, c'.evalEdge_relay msg r e' hs']
          simp only [c, htS, ↓reduceDIte]
          have he'_eq : equivContractE G S₀ ⟨e0.1, fun hhS => htS (hAC.2.2 e0.1 hhS)⟩ = e' :=
            (equivContractE G S₀).apply_symm_apply e'
          revert hs'
          generalize_proofs _ hs''
          revert hs''
          rw [he'_eq]
          intro hs'' hs'
          congr 1; funext e_in' he_in'
          exact ih (G'.topoOrd (G'.tail e_in')) (by rw [← hord, ← he_in']; exact G'.acyclic e_in') e_in' rfl
    refine ⟨c, ?_, ?_, ?_⟩
    · -- Lift scalar linearity over GaloisField 2 m from c' to c
      refine ⟨dK, eBits, eMsg, eKey,
        fun e _ =>
          if h : ∃ d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }, onPath d e then
            Lsrc' (eToD h.choose) (heToD_src h.choose)
          else 0,
        fun e _ =>
          if hS : G.tail e ∈ S₀ then
            if h : ∃ d : { d : Fin G.numE // d ∈ G.cutEdges S₀ }, onPath d e then
              if hprev : ∃ e_prev : Fin G.numE, G.head e_prev = G.tail e ∧ onPath h.choose e_prev then
                LinearMap.proj ⟨hprev.choose, hprev.choose_spec.1⟩
              else 0
            else 0
          else
            have hh_not : G.head e ∉ S₀ := fun hhS => hS (hAC.2.2 e hhS)
            let e' : Fin G'.numE := equivContractE G S₀ ⟨e, hh_not⟩
            have hs' : G'.tail e' ≠ G'.source := by
              simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte]
              intro hEq; exact nomatch (equivContractV G S₀).injective hEq
            { toFun := fun yK => Lrel' e' hs' fun e_in' =>
                have hhead_eq : G.head ((equivContractE G S₀).symm e_in'.1).1 = G.tail e := by
                  have he_in' := e_in'.2
                  simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte] at he_in'
                  exact congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))
                yK ⟨((equivContractE G S₀).symm e_in'.1).1, hhead_eq⟩
              map_add' := fun y₁ y₂ => by
                have : (fun e_in' : { e_in' : Fin G'.numE // G'.head e_in' = G'.tail e' } =>
                    (y₁ + y₂) ⟨((equivContractE G S₀).symm e_in'.1).1, by
                      have he_in' := e_in'.2
                      simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte] at he_in'
                      exact congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))⟩) =
                    (fun e_in' => y₁ ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) +
                    (fun e_in' => y₂ ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) := rfl
                rw [this, map_add]
              map_smul' := fun a yK => by
                have : (fun e_in' : { e_in' : Fin G'.numE // G'.head e_in' = G'.tail e' } =>
                    (a • yK) ⟨((equivContractE G S₀).symm e_in'.1).1, by
                      have he_in' := e_in'.2
                      simp only [G', contractDAG, e', Equiv.symm_apply_apply, contractVMap, hS, ↓reduceDIte] at he_in'
                      exact congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))⟩) =
                    a • (fun e_in' => yK ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) := rfl
                rw [this, map_smul]; rfl },
        fun s _ =>
          if hst_eq : s = t then
            { toFun := fun yK => Ldec' t' ht' fun e_in' =>
                have hhead_eq : G.head ((equivContractE G S₀).symm e_in'.1).1 = s := by
                  have he_in' := e_in'.2
                  simp only [G', contractDAG, t'] at he_in'
                  exact (congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))).trans hst_eq.symm
                yK ⟨((equivContractE G S₀).symm e_in'.1).1, hhead_eq⟩
              map_add' := fun y₁ y₂ => by
                have : (fun e_in' : { e_in' : Fin G'.numE // G'.head e_in' = t' } =>
                    (y₁ + y₂) ⟨((equivContractE G S₀).symm e_in'.1).1, by
                      have he_in' := e_in'.2
                      simp only [G', contractDAG, t'] at he_in'
                      exact (congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))).trans hst_eq.symm⟩) =
                    (fun e_in' => y₁ ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) +
                    (fun e_in' => y₂ ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) := rfl
                rw [this, map_add]
              map_smul' := fun a yK => by
                have : (fun e_in' : { e_in' : Fin G'.numE // G'.head e_in' = t' } =>
                    (a • yK) ⟨((equivContractE G S₀).symm e_in'.1).1, by
                      have he_in' := e_in'.2
                      simp only [G', contractDAG, t'] at he_in'
                      exact (congrArg Subtype.val (Option.some.inj ((equivContractV G S₀).injective he_in'))).trans hst_eq.symm⟩) =
                    a • (fun e_in' => yK ⟨((equivContractE G S₀).symm e_in'.1).1, _⟩) := rfl
                rw [this, map_smul]; rfl }
          else 0,
        fun msg r e _ => by
          simp only [c]; split_ifs with h
          · exact hLsrc' msg r (eToD h.choose) (heToD_src h.choose)
          · rfl,
        fun e hs y => by
          simp only [c]
          by_cases hS : G.tail e ∈ S₀
          · simp only [hS, ↓reduceDIte]
            by_cases h : ∃ d, onPath d e
            · simp only [h, ↓reduceDIte]
              by_cases hprev : ∃ e_prev, G.head e_prev = G.tail e ∧ onPath h.choose e_prev
              · simp [hprev]
              · simp [hprev]
            · simp [h]
          · simp only [hS, ↓reduceDIte]
            exact hLrel' _ _ _,
        fun s _ y => by
          simp only [c]; split_ifs with hst_eq
          · exact hLdec' t' ht' _
          · rfl⟩
    · intro s hs
      have hst_eq : s = t := by rw [hsingle] at hs; exact Finset.mem_singleton.mp hs
      subst s
      have hdec_eq : ∀ msg r, c.decodeAt t ht msg r = c'.decodeAt t' ht' msg r := by
        intro msg r
        unfold WiretapCode.decodeAt
        simp only [c, ↓reduceDIte]
        congr 1; funext e_in' he_in'
        exact heval_contract msg r e_in'
      unfold WiretapCode.sinkErrorProb at herr' ⊢
      have h := herr' t' ht'
      trans (∑ p : Fin (2 ^ (m * U)) × Fin c'.numRand,
          if c'.decodeAt t' ht' p.1 p.2 ≠ p.1 then c'.inputDist.pmf p else 0)
      · exact Finset.sum_congr rfl fun p _ => by rw [hdec_eq p.1 p.2]; rfl
      · exact h
    · intro Z hZ
      let Z' : Finset (Fin G'.numE) := contractTap G S₀ Z (hZ_sub Z hZ)
      have hZ'_mem : Z' ∈ G'.wiretaps :=
        Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩
      have hleak0 := hleak' Z' hZ'_mem
      let eZ : Z ≃ Z' :=
        { toFun := fun e => ⟨equivContractE G S₀ ⟨e.1, (Finset.mem_filter.mp (hZ_sub Z hZ e.2)).2.2⟩,
            Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun e' => ⟨((equivContractE G S₀).symm e'.1).1, by
            rcases Finset.mem_image.mp e'.2 with ⟨⟨e, he⟩, _, hEq⟩
            have heq : ((equivContractE G S₀).symm e'.1).1 = e := by
              rw [← hEq, Equiv.symm_apply_apply]
            exact heq.symm ▸ he⟩
          left_inv := fun ⟨e, he⟩ => by apply Subtype.ext; simp
          right_inv := fun ⟨e', he'⟩ => by
            apply Subtype.ext
            exact (equivContractE G S₀).apply_symm_apply e' }
      rw [ss_wiretapLeakage_eq c c' (Equiv.refl _) (fun _ _ => rfl) Z Z' eZ (fun msg r e => by
        have := heval_contract msg r (eZ e).1
        simpa [eZ] using this)]
      exact hleak0
  -- Assemble all three parts!
  refine ⟨?_, hcode, (computeEdgeRemovalBound_spec G t hst).1,
    (computeEdgeRemovalBound_spec G t hst).2, fun Z _ => maxFlow_eq_minCutWithout G Z hst⟩
  -- Part 1: C_s^w(G) = C_s^p(G) = U
  have hw_le : weakSecrecyCap G ≤ (U : ℝ) := singleSink_weakSecrecyCap_le G t ht
  have hp_le_w : perfectSecrecyCap G ≤ weakSecrecyCap G :=
    le_trans (perfectSecrecyCap_le_zeroErrorStrong G) (zeroErrorStrongSecrecyCap_le_weak G)
  have hp_ge : (U : ℝ) ≤ perfectSecrecyCap G := by
    -- Pick m ≥ 1 large enough that 2^m > |Zs| * (F * Lpath + F - U)
    set B := G.wiretaps.card * (F * Lpath + F - U)
    let m := B + 1
    have hm : 0 < m := Nat.succ_pos B
    have hfield : B < 2 ^ m := lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.lt_two_pow_self.le)
    obtain ⟨c, _, herr, hleak⟩ := hcode m hm hfield
    have hge := perfectSecrecyCap_ge_of_single_code hm c herr hleak
    have hlog : log2 ((2 ^ (m * U) : ℕ) : ℝ) / (m : ℝ) = (U : ℝ) := by
      unfold log2; push_cast; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      push_cast; field_simp
    rwa [hlog] at hge
  exact ⟨le_antisymm hw_le (le_trans hp_ge hp_le_w), le_antisymm (le_trans hp_le_w hw_le) hp_ge⟩

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
