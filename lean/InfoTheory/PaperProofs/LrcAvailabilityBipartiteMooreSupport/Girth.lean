import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Achieve

/-! Regular graphs without short cycles: the vertex stars of an `(r+1)`-regular graph with no
cycle of length at most `j`, `j ≥ 4`, satisfy the Hall conditions of Lemma 1 at
`k = 1 + j (r - 1)`, `t = 2`. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

section Graph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Edges with both ends in `U`. -/
noncomputable def innerEdges (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => e.toFinset ⊆ U)

/-- Edges with an end in `U`. -/
noncomputable def touching (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ v ∈ U, v ∈ e)

theorem card_ends {e : Sym2 V} (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (by simpa using he))

/-- Each edge has at most two ends in `U`: degree sum equals touching plus inner edges. -/
theorem sum_degree_eq (U : Finset V) :
    ∑ v ∈ U, G.degree v = (touching G U).card + (innerEdges G U).card := by
  have h1 : ∀ v, G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
    intro v
    rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, touching, innerEdges, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have h2 := card_ends G he
  rw [← Finset.card_filter]
  have h3 : U.filter (fun v => v ∈ e) = e.toFinset ∩ U := by
    ext v; simp [and_comm]
  rw [h3]
  have h4 := Finset.card_le_card (Finset.inter_subset_left (s₁ := e.toFinset) (s₂ := U))
  have h5 : (∃ v ∈ U, v ∈ e) ↔ 0 < (e.toFinset ∩ U).card := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨v, hv, hve⟩; exact ⟨v, by simp [hv, hve]⟩
    · rintro ⟨v, hv⟩
      rw [Finset.mem_inter, Sym2.mem_toFinset] at hv; exact ⟨v, hv.2, hv.1⟩
  have h6 : e.toFinset ⊆ U ↔ (e.toFinset ∩ U).card = 2 := by
    rw [← Finset.inter_eq_left]
    constructor
    · intro h; rw [h, h2]
    · intro h; exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  simp only [h5, h6]
  split_ifs <;> omega

variable {G} {j : ℕ} (hg : ((j + 1 : ℕ) : ℕ∞) ≤ G.egirth)

include hg in
/-- At most `j` edges form a forest. -/
theorem forest_card {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hne : S.Nonempty)
    (hc : S.card ≤ j) : S.card + 1 ≤ (S.biUnion Sym2.toFinset).card := by
  let X : Finset V := S.biUnion Sym2.toFinset
  let H : SimpleGraph X := (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).comap Subtype.val
  have hadj : ∀ a b : X, H.Adj a b → s(a.1, b.1) ∈ S := fun a b h => by
    have h' : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a.1 b.1 := h
    rw [SimpleGraph.fromEdgeSet_adj] at h'; exact h'.1
  let φ : H →g G := ⟨Subtype.val, fun {a b} h => by
    have := hS (hadj a b h); simpa using this⟩
  have hφ : Function.Injective φ := Subtype.val_injective
  have hac : H.IsAcyclic := by
    intro a w hw
    have h1 := (SimpleGraph.le_egirth.mp hg) _ _ (hw.map hφ)
    rw [SimpleGraph.Walk.length_map] at h1
    have h1' : j + 1 ≤ w.length := by exact_mod_cast h1
    have h2 : (w.edges.map (Sym2.map Subtype.val)).Nodup :=
      hw.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    have h3 : (w.edges.map (Sym2.map Subtype.val)).toFinset ⊆ S := by
      intro e he
      rw [List.mem_toFinset, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      have h4 := w.edges_subset_edgeSet he'
      induction e' with
      | _ a b => exact hadj a b h4
    have h4 := Finset.card_le_card h3
    rw [List.toFinset_card_of_nodup h2, List.length_map, SimpleGraph.Walk.length_edges] at h4
    omega
  obtain ⟨e₀, he₀⟩ := hne
  have hXne : Nonempty X := by
    have := card_ends G (hS he₀)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e₀.toFinset.card by omega)
    exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨e₀, he₀, hv⟩⟩⟩
  have h1 := hac.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have h2 : (S : Set (Sym2 V)) ⊆ Sym2.map Subtype.val '' H.edgeSet := by
    intro e he
    have he' : e ∈ S := he
    have hd := G.not_isDiag_of_mem_edgeSet (show e ∈ G.edgeSet by simpa using hS he')
    induction e with
    | _ a b =>
      have ha : a ∈ X := Finset.mem_biUnion.mpr ⟨_, he', by simp⟩
      have hb : b ∈ X := Finset.mem_biUnion.mpr ⟨_, he', by simp⟩
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeSet]
      show (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Adj a b
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨he, by simpa using hd⟩
  have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  rw [Set.ncard_coe_finset] at h3
  show S.card + 1 ≤ X.card
  omega

include hg in
/-- Moore count: if every vertex of `U` has at least three neighbours in `U`, then `|U| > 2j`. -/
theorem card_gt_of_three {U : Finset V} (hj : 4 ≤ j) (hU : U.Nonempty)
    (h3 : ∀ v ∈ U, 3 ≤ ((innerEdges G U).filter (fun e => v ∈ e)).card) : 2 * j < U.card := by
  let L := {e // e ∈ innerEdges G U}
  let A : L → Finset V := fun e => e.1.toFinset
  have hin : ∀ e : L, e.1 ∈ G.edgeFinset ∧ e.1.toFinset ⊆ U := fun e =>
    Finset.mem_filter.mp e.2
  have hA : ∀ c, (A c).card = 1 + 1 := fun e => card_ends G (hin e).1
  have hS : Sparse A 1 j := by
    intro Y hY hYj
    have h1 := forest_card hg (S := Y.map (Function.Embedding.subtype _)) (fun e he => by
      obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
      exact (hin e').1) hY.map (by simpa using hYj)
    have h2 : (Y.map (Function.Embedding.subtype _)).biUnion Sym2.toFinset = nbhd A Y := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_map, mem_nbhd]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩; exact ⟨e, he, hv⟩
      · rintro ⟨e, he, hv⟩; exact ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [h2, Finset.card_map] at h1
    omega
  have hdeg : ∀ v ∈ U, 3 ≤ deg A v := by
    intro v hv
    refine (h3 v hv).trans (le_of_eq ?_)
    rw [deg, ← Finset.card_map (Function.Embedding.subtype (fun e => e ∈ innerEdges G U))]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, A, Sym2.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩
    · rintro ⟨e', h2, rfl⟩; exact ⟨e'.2, h2⟩
  have hτ : ∀ v, 0 < deg A v → 3 ≤ deg A v := by
    intro v hv
    obtain ⟨e, he⟩ := Finset.card_pos.mp hv
    exact hdeg v ((hin e).2 (by simpa [A] using he))
  obtain ⟨v, hv⟩ := hU
  have hsubW : ∀ {B : Finset L} {N₀ : Finset V} (s : ℕ), N₀ ⊆ U → Nb A B N₀ s ⊆ U := by
    intro B N₀ s hN x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨e, _, he⟩ := (mem_nbhd A).mp h
      exact (hin e).2 he
    · exact hN h
  have hpow : ∀ s : ℕ, ∑ i ∈ range s, 2 ^ i + 1 = 2 ^ s := by
    intro s; induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hgrow : ∀ s : ℕ, 2 ≤ s → 2 * s + 1 ≤ 2 ^ (s + 1) - 3 ∧ 3 ≤ 2 ^ (s + 1) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s _ ih => rw [pow_succ]; omega
  have hgrow₂ : ∀ s : ℕ, 2 ≤ s → 4 * s + 3 ≤ 3 * 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ s _ ih => rw [pow_succ]; omega
  rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩
  · have := coords_total (B := ∅) (N₀ := {v}) hA (by simp [nbhd]) (by simp) hS hτ
      (by intro u hu; rw [Finset.mem_singleton] at hu; subst hu
          exact lt_of_lt_of_le (by omega) (hdeg _ hv)) s (by simp)
    have h1 := this.trans (Finset.card_le_card (hsubW s (by simpa using hv)))
    have h2 : ∑ i ∈ range s, 1 * ((3 - (∅ : Finset L).card) * ({v} : Finset V).card *
        (1 * (3 - 1)) ^ i) = 3 * ∑ i ∈ range s, 2 ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp
    rw [h2, Finset.card_singleton] at h1
    have h4 := hpow s
    have h5 := hgrow₂ s (by omega)
    omega
  · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 3) (hdeg v hv))
    have := coords_total (B := {e₀}) (N₀ := A e₀) hA (by simp [nbhd]) (by rw [hA]; simp) hS hτ
      (by intro u hu; exact Finset.card_pos.mpr ⟨e₀, by simpa using hu⟩) s (by simp; omega)
    have h1 := this.trans (Finset.card_le_card (hsubW s (hin e₀).2))
    have h2 : ∑ i ∈ range s, 1 * ((3 - ({e₀} : Finset L).card) * (A e₀).card *
        (1 * (3 - 1)) ^ i) = 4 * ∑ i ∈ range s, 2 ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA, Finset.card_singleton]; norm_num
    rw [h2, hA] at h1
    have h4 := hpow s
    have h5 := hgrow s (by omega)
    rw [pow_succ] at h5
    omega

include hg in
/-- A set of `u` vertices, `j ≤ u ≤ 2j`, contains at most `2u - j - 1` edges. -/
theorem inner_le (hj : 4 ≤ j) : ∀ (u : ℕ) (U : Finset V), U.card = u → j ≤ u → u ≤ 2 * j →
    (innerEdges G U).card + j + 1 ≤ 2 * u := by
  intro u
  induction u with
  | zero => intro U _ h; omega
  | succ u ih =>
    intro U hU h1 h2
    rcases Nat.lt_or_ge u j with h | h
    · -- `|U| = j`: a forest
      by_contra hlt
      obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq
        (show j ≤ (innerEdges G U).card by omega)
      have h3 := forest_card hg (hS.trans (Finset.filter_subset _ _))
        (Finset.card_pos.mp (by omega)) hSc.le
      have h4 : S.biUnion Sym2.toFinset ⊆ U := Finset.biUnion_subset.mpr fun e he =>
        (Finset.mem_filter.mp (hS he)).2
      have := Finset.card_le_card h4
      omega
    · by_cases h3 : ∀ v ∈ U, 3 ≤ ((innerEdges G U).filter (fun e => v ∈ e)).card
      · have := card_gt_of_three hg hj (Finset.card_pos.mp (by omega)) h3
        omega
      · push Not at h3
        obtain ⟨v, hv, h3⟩ := h3
        have h4 := ih (U.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) h (by omega)
        have h5 : innerEdges G U ⊆ innerEdges G (U.erase v) ∪
            (innerEdges G U).filter (fun e => v ∈ e) := by
          intro e he
          by_cases hve : v ∈ e
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hve⟩)
          · refine Finset.mem_union_left _ ?_
            rw [innerEdges, Finset.mem_filter] at he ⊢
            refine ⟨he.1, fun x hx => Finset.mem_erase.mpr ⟨?_, he.2 hx⟩⟩
            rintro rfl; exact hve (by simpa using hx)
        have := (Finset.card_le_card h5).trans (Finset.card_union_le _ _)
        omega

include hg in
/-- The Hall inequality for the vertex stars. -/
theorem touching_ge {r : ℕ} (hr : 2 ≤ r) (hj : 4 ≤ j) (hreg : G.IsRegularOfDegree (r + 1))
    (U : Finset V) (hU : j ≤ U.card) : U.card + (1 + j * (r - 1)) ≤ (touching G U).card := by
  have h1 := sum_degree_eq G U
  rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul] at h1
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge (2 * j) U.card with h | h
  · have h2 : (innerEdges G U).card ≤ (touching G U).card := by
      refine Finset.card_le_card fun e he => ?_
      rw [innerEdges, Finset.mem_filter] at he
      rw [touching, Finset.mem_filter]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.toFinset.card by
        rw [card_ends G he.1]; omega)
      exact ⟨he.1, v, he.2 hv, by simpa using hv⟩
    have hs : 1 ≤ s := by omega
    nlinarith [Nat.mul_le_mul_right s (show 2 * j + 1 ≤ U.card from h)]
  · have h2 := inner_le hg hj _ U rfl hU h
    have hs : 1 ≤ s := by omega
    obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
    nlinarith [Nat.mul_le_mul_right p hU]

end Graph

/-- Regular graphs without short cycles attain `D`. If `G` is a finite nonempty `(r+1)`-regular
graph with `n` edges and no cycle of length at most `j`, where `j ≥ 4`, then
`d_max(n, 1 + j(r-1), r, 2) = D`, and `D = d_TBF` exactly when `j < 2r`. -/
theorem girth_attains {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {n r j : ℕ}
    (hr : 2 ≤ r) (hj : 4 ≤ j) (hreg : G.IsRegularOfDegree (r + 1))
    (hg : ((j + 1 : ℕ) : ℕ∞) ≤ G.egirth) (hn : G.edgeFinset.card = n) :
    IsGreatest (distSet n (1 + j * (r - 1)) r 2) (dMax n (1 + j * (r - 1)) r 2) ∧
    (dMax n (1 + j * (r - 1)) r 2 : ℤ) = boundD n (1 + j * (r - 1)) r ∧
    ((dMax n (1 + j * (r - 1)) r 2 : ℤ) = boundTBF n (1 + j * (r - 1)) r 2 ↔ j < 2 * r) := by
  have hp : 1 ≤ j * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have hjp := jPar_crit (r := r) (j := j) hr
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let eE : Fin n ≃ {e // e ∈ G.edgeFinset} := (finCongr hn.symm).trans G.edgeFinset.equivFin.symm
  let A : Fin (Fintype.card V) → Finset (Fin n) := fun c =>
    univ.filter (fun i => eV c ∈ (eE i).1)
  have hnb : ∀ U : Finset (Fin (Fintype.card V)),
      (nbhd A U).card = (touching G (U.map eV.toEmbedding)).card := by
    intro U
    rw [← Finset.card_map (eE.toEmbedding.trans (Function.Embedding.subtype _))]
    congr 1
    ext e
    simp only [Finset.mem_map, mem_nbhd, touching, Finset.mem_filter, A, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, ⟨c, hc, hi⟩, rfl⟩
      exact ⟨(eE i).2, eV c, ⟨c, hc, rfl⟩, hi⟩
    · rintro ⟨he, _, ⟨c, hc, rfl⟩, hv⟩
      exact ⟨eE.symm ⟨e, he⟩, ⟨c, hc, by simpa using hv⟩, by simp⟩
  have hbig : j ≤ Fintype.card V := by
    have h1 : ∀ v ∈ (univ : Finset V),
        3 ≤ ((innerEdges G univ).filter (fun e => v ∈ e)).card := by
      intro v _
      have h2 : (innerEdges G univ).filter (fun e => v ∈ e) = G.incidenceFinset v := by
        rw [G.incidenceFinset_eq_filter v]; simp [innerEdges]
      rw [h2, G.card_incidenceFinset_eq_degree, hreg v]; omega
    have := card_gt_of_three hg hj Finset.univ_nonempty h1
    rw [Finset.card_univ] at this; omega
  have hmain := dMax_of_system (n := n) (k := 1 + j * (r - 1)) (t := 2) A hr le_rfl (by omega)
    (by
      have h1 := touching_ge hg hr hj hreg univ (by simpa using hbig)
      have h2 : (touching G univ).card ≤ n := hn ▸ Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ] at h1; omega)
    (fun c => by
      have h1 := hnb {c}
      have h2 := sum_degree_eq G ({eV c} : Finset V)
      rw [Finset.sum_singleton, hreg] at h2
      have h3 : nbhd A {c} = A c := by simp [nbhd]
      rw [h3, Finset.map_singleton] at h1
      simp only [Equiv.coe_toEmbedding] at h1
      omega)
    (fun v => by
      have h1 := card_ends G (eE v).2
      have h2 : ((eE v).1.toFinset.map eV.symm.toEmbedding) ⊆ univ.filter (fun c => v ∈ A c) := by
        intro c hc
        rw [Finset.mem_map_equiv, Sym2.mem_toFinset] at hc
        simpa [A] using hc
      have := Finset.card_le_card h2
      rw [Finset.card_map, h1] at this
      unfold deg; convert this)
    (fun c c' hcc => by
      refine Finset.card_le_one.mpr fun i hi i' hi' => ?_
      simp only [Finset.mem_inter, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have hne : eV c ≠ eV c' := fun h => hcc (eV.injective h)
      have h1 := (Sym2.mem_and_mem_iff hne).mp hi
      have h2 := (Sym2.mem_and_mem_iff hne).mp hi'
      exact eE.injective (Subtype.ext (h1.trans h2.symm)))
    (fun U _ _ => by
      rw [hnb]
      have h1 := sum_degree_eq G (U.map eV.toEmbedding)
      rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul,
        Finset.card_map] at h1
      have h2 : (innerEdges G (U.map eV.toEmbedding)).card ≤
          (touching G (U.map eV.toEmbedding)).card := by
        refine Finset.card_le_card fun e he => ?_
        rw [innerEdges, Finset.mem_filter] at he
        rw [touching, Finset.mem_filter]
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.toFinset.card by
          rw [card_ends G he.1]; omega)
        exact ⟨he.1, v, he.2 hv, by simpa using hv⟩
      nlinarith)
    (fun U _ hU => by
      rw [hjp] at hU
      rw [hnb]
      have := touching_ge hg hr hj hreg (U.map eV.toEmbedding) (by simpa using hU)
      rwa [Finset.card_map] at this)
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [hmain.2, boundD_eq_TBF_iff _ 2 hr (by omega), hjp]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  constructor <;> intro h <;> nlinarith

/-- The number of edges of an `(r+1)`-regular graph with `2(1 + r + ⋯ + r^s)` vertices is
`B*(r, 2, 2s+1)`. -/
theorem moore_edges {V : Type*} [Fintype V] (G : SimpleGraph V) {r s : ℕ}
    (hreg : G.IsRegularOfDegree (r + 1))
    (hV : Fintype.card V = 2 * ∑ i ∈ range (s + 1), r ^ i) :
    G.edgeFinset.card = Bstar r 2 (2 * s + 1) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, smul_eq_mul, Finset.card_univ,
    hV] at h1
  have h2 : Bstar r 2 (2 * s + 1) = (r + 1) * ∑ i ∈ range (s + 1), r ^ i := by
    unfold Bstar
    rw [ite_eq_right (by omega), show (2 * s + 1) / 2 = s by omega]; simp
  rw [h2]
  have h3 : 2 * G.edgeFinset.card = 2 * ((r + 1) * ∑ i ∈ range (s + 1), r ^ i) := by
    rw [← h1]; ring
  omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
