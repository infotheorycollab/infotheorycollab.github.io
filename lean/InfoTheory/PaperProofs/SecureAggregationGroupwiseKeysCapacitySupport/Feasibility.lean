import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorMachinery
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.LinearScheme

/-!
# Vertex-Connectivity Feasibility and Optimal-Corner Rigidity (Theorem 4)

Formalizes **Theorem 4** (`thm:feasibility-corner`) of
`paper/secure-aggregation-groupwise-keys-capacity/main.tex`:
- **Part 1 (`thm_feasibility_iff`)**: Exact vertex-connectivity characterization of when
  finite rates exist for `(H, U, T)`:
  `(AchievableJoint H U T).Nonempty ↔ ∀ C, C.card = T → H.VertexConnectivityGe C (min (K - U + 1) (K - T - 1))`.
- **Part 2 (`thm_optimal_corner_rigidity`)**: General hypergraph upper-size obstruction
  (`max |e| ≤ K - U ⇒ (1, R2) ∉ R*(H, U, T)`; `max |e| ≤ K - U + 1 ∧ (1, 1/(U-T)) ∈ R*(H, U, T) ⇒ |{e ∈ E_{i,C} : |e| = K - U + 1}| ≥ U - T`)
  and exact graph necessity `(1, 1/(U-T)) ∈ R*(G, U, T) ⇒ U = K - 1 ∧ G ≅ K_K`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Primal Graph Connectivity Definitions -/

namespace Hypergraph

/-- Induced primal graph `G_C[S]` is connected: every nontrivial bipartition `P ⊔ Q = S`
    is crossed by at least one honest hyperedge `e ∈ E_C`. -/
def IsConnectedOn {K : ℕ} (H : Hypergraph K) (C S : Finset (Fin K)) : Prop :=
  ∀ P Q : Finset (Fin K), P.Nonempty → Q.Nonempty → Disjoint P Q → P ∪ Q = S →
    ∃ e ∈ H.edges, Disjoint e C ∧ ¬ Disjoint e P ∧ ¬ Disjoint e Q

/-- Vertex connectivity `κ(G_C) ≥ r`: deleting any subset `D ⊆ H_C` of size `< r`
    leaves `G_C[H_C \ D]` connected. -/
def VertexConnectivityGe {K : ℕ} (H : Hypergraph K) (C : Finset (Fin K)) (r : ℕ) : Prop :=
  ∀ D : Finset (Fin K), D ⊆ honestUsers C → D.card < r →
    H.IsConnectedOn C (honestUsers C \ D)

/-- Equivalence between `κ(G_C) ≥ min(K - U + 1, K - T - 1)` and connectivity of
    `G_C[A \ C]` for all `|A| ≥ U` (when `|C| = T`, `T < U < K`). -/
lemma vertexConnectivityGe_iff_active_connected {K U T : ℕ} (H : Hypergraph K)
    (hTU : T < U) (hUK : U < K) (C : Finset (Fin K)) (hC : C.card = T) :
    H.VertexConnectivityGe C (min (K - U + 1) (K - T - 1)) ↔
    ∀ A : Finset (Fin K), U ≤ A.card → H.IsConnectedOn C (A \ C) := by
  have hHC_card : (honestUsers C).card = K - T := by
    simp [honestUsers, Finset.card_sdiff, hC]
  constructor
  · intro hκ A hA
    by_cases h1 : (A \ C).card ≤ 1
    · intro P Q hP hQ hdisj hPQ
      have hcard : (A \ C).card = P.card + Q.card := by
        rw [← hPQ, Finset.card_union_of_disjoint hdisj]
      have hP1 := Finset.card_pos.mpr hP
      have hQ1 := Finset.card_pos.mpr hQ
      omega
    · let D := honestUsers C \ (A \ C)
      have hsub : A \ C ⊆ honestUsers C := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      have hD_sub : D ⊆ honestUsers C := Finset.sdiff_subset
      have hD_eq : honestUsers C \ D = A \ C := by
        ext x; simp only [D, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ => by by_contra hx; exact h2 ⟨h1, hx⟩,
          fun hx => ⟨hsub (Finset.mem_sdiff.mpr hx), fun h => h.2 hx⟩⟩
      have hAC_ge : U - T ≤ (A \ C).card := by
        have h1 := Finset.card_sdiff_add_card_inter A C
        have h2 : (A ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hD_card : D.card < min (K - U + 1) (K - T - 1) := by
        rw [Finset.card_sdiff_of_subset hsub, hHC_card]
        omega
      rw [← hD_eq]
      exact hκ D hD_sub hD_card
  · intro hconn D hD_sub hD_card
    let S := honestUsers C \ D
    have hS_card : S.card = (K - T) - D.card := by
      rw [Finset.card_sdiff_of_subset hD_sub, hHC_card]
    have hS_disj : Disjoint S C :=
      Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_left
    -- Take `A = C ∪ S`: we have `A \ C = S` and `|A| = T + |S| ≥ U`!
    have hA_card : U ≤ (C ∪ S).card := by
      rw [Finset.card_union_of_disjoint hS_disj.symm, hC, hS_card]
      omega
    have hA_sdiff : (C ∪ S) \ C = S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hC'⟩
        · exact absurd h1 hC'
        · exact h2
      · intro hx; exact ⟨Or.inr hx, Finset.disjoint_left.mp hS_disj hx⟩
    change H.IsConnectedOn C S
    rw [← hA_sdiff]
    exact hconn (C ∪ S) hA_card

/-- If `G_C[A \ C]` is connected for all maximal coalitions `|C| = T` and `|A| ≥ U`,
    then `G_{C'}[A \ C']` is connected for all smaller coalitions `|C'| ≤ T` and `|A| ≥ U`. -/
lemma isConnectedOn_of_maximal {K U T : ℕ} (H : Hypergraph K) (hTU : T < U) (hUK : U < K)
    (hmax : ∀ C : Finset (Fin K), C.card = T → ∀ A : Finset (Fin K), U ≤ A.card →
      H.IsConnectedOn C (A \ C))
    (C' : Finset (Fin K)) (hC' : C'.card ≤ T) (A : Finset (Fin K)) (hA : U ≤ A.card) :
    H.IsConnectedOn C' (A \ C') := by
  intro P Q hP hQ hdisj hPQ
  obtain ⟨u, huP⟩ := hP
  obtain ⟨v, hvQ⟩ := hQ
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hdisj huP (h ▸ hvQ)
  have huC' : u ∉ C' := (Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_union_left Q huP)).2
  have hvC' : v ∉ C' := (Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_union_right P hvQ)).2
  -- Extend `C'` to a size-`T` coalition `C ⊇ C'` avoiding `{u, v}` (possible since `K - T ≥ 2`)
  let avail := (Finset.univ \ C') \ {u, v}
  have havail : T - C'.card ≤ avail.card := by
    have hsub1 : ({u, v} : Finset (Fin K)) ⊆ Finset.univ \ C' := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC'⟩
      · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC'⟩
    rw [Finset.card_sdiff_of_subset hsub1, Finset.card_sdiff_of_subset (Finset.subset_univ C'),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq havail
  let C := C' ∪ E
  have hdisj_CE : Disjoint C' E :=
    Disjoint.mono_right (hE_sub.trans Finset.sdiff_subset) disjoint_sdiff_self_right
  have hC_card : C.card = T := by rw [Finset.card_union_of_disjoint hdisj_CE, hE_card]; omega
  have huC : u ∉ C := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact huC' h1
    · exact (Finset.mem_sdiff.mp (hE_sub h2)).2 (Finset.mem_insert_self u {v})
  have hvC : v ∉ C := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact hvC' h1
    · exact (Finset.mem_sdiff.mp (hE_sub h2)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  let P' := P \ C
  let Q' := Q \ C
  have hP'_ne : P'.Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨huP, huC⟩⟩
  have hQ'_ne : Q'.Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvQ, hvC⟩⟩
  have hPQ'_disj : Disjoint P' Q' := Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
  have hPQ'_eq : P' ∪ Q' = A \ C := by
    ext x; simp only [P', Q', Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxP, hxC⟩ | ⟨hxQ, hxC⟩)
      · exact ⟨(Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_union_left Q hxP)).1, hxC⟩
      · exact ⟨(Finset.mem_sdiff.mp (hPQ ▸ Finset.mem_union_right P hxQ)).1, hxC⟩
    · rintro ⟨hxA, hxC⟩
      have hxC' : x ∉ C' := fun h => hxC (Finset.mem_union_left E h)
      have hxPQ : x ∈ P ∪ Q := hPQ.symm ▸ Finset.mem_sdiff.mpr ⟨hxA, hxC'⟩
      rcases Finset.mem_union.mp hxPQ with hxP | hxQ
      · exact Or.inl ⟨hxP, hxC⟩
      · exact Or.inr ⟨hxQ, hxC⟩
  obtain ⟨e, he, hdC, hndP', hndQ'⟩ := hmax C hC_card A hA P' Q' hP'_ne hQ'_ne hPQ'_disj hPQ'_eq
  refine ⟨e, he, hdC.mono_right Finset.subset_union_left, ?_, ?_⟩
  · intro h; exact hndP' (h.mono_right Finset.sdiff_subset)
  · intro h; exact hndQ' (h.mono_right Finset.sdiff_subset)

end Hypergraph

/-! ### 2. Connected-Graph Zero-Sum Flow Lemma (for Sufficiency Security) -/

/-- On any finite set `S` connected by `H.edges` avoiding `C`, any zero-sum function `m : Fin K → F`
    supported on `S` (`∑_{k ∈ S} m k = 0`) is the divergence of a flow `f` on pairs `(e, u, v)`
    with `e ∈ H.edges`, `Disjoint e C`, `u ∈ S ∩ e`, `v ∈ S ∩ e`, `u < v`. -/
lemma connected_zero_sum_flow {F : Type} [Field F] {K : ℕ} (H : Hypergraph K)
    (C S : Finset (Fin K)) (hconn : H.IsConnectedOn C S)
    (m : Fin K → F) (hsum : ∑ k ∈ S, m k = 0) :
    ∃ f : ↥H.edges → Fin K → Fin K → F,
      (∀ e u v, ¬ Disjoint e.1 C → f e u v = 0) ∧
      (∀ e u v, ¬ (u ∈ S ∧ v ∈ S ∧ u ∈ e.1 ∧ v ∈ e.1 ∧ u < v) → f e u v = 0) ∧
      (∀ k ∈ S,
        ∑ e : ↥H.edges,
          ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), f e k v) -
           (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), f e u k)) = m k) := by
  classical
  -- Prove by induction on the number of vertices `k ∈ S` with `m k ≠ 0`!
  -- Actually, even simpler: prove that for any two vertices `a, b ∈ S`, there is a unit flow
  -- sending `+1` at `a`, `-1` at `b`, and `0` elsewhere (via BFS / reachable set from `a`),
  -- then sum `m k • (unit flow from k to anchor a0)` over all `k ∈ S`!
  by_cases hS : S.Nonempty
  · obtain ⟨a0, ha0⟩ := hS
    -- Helper: reachable set `R` from `a0` via honest edges in `S` must equal `S`!
    -- Even cleaner: let `Good` be the set of `b ∈ S` that admit a unit flow from `b` to `a0`.
    let hasFlow (b : Fin K) : Prop :=
      ∃ f : ↥H.edges → Fin K → Fin K → F,
        (∀ e u v, ¬ Disjoint e.1 C → f e u v = 0) ∧
        (∀ e u v, ¬ (u ∈ S ∧ v ∈ S ∧ u ∈ e.1 ∧ v ∈ e.1 ∧ u < v) → f e u v = 0) ∧
        (∀ k ∈ S,
          ∑ e : ↥H.edges,
            ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), f e k v) -
             (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), f e u k)) =
            (if k = b then (1 : F) else 0) - (if k = a0 then (1 : F) else 0))
    have hGood_all : ∀ b ∈ S, hasFlow b := by
      let P := S.filter hasFlow
      let Q := S \ P
      have ha0P : a0 ∈ P := by
        refine Finset.mem_filter.mpr ⟨ha0, 0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k _ => ?_⟩
        simp
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨b0, hb0S, hb0_not⟩
      have hQ_ne : Q.Nonempty := ⟨b0, Finset.mem_sdiff.mpr ⟨hb0S, fun h => hb0_not (Finset.mem_filter.mp h).2⟩⟩
      have hdisj : Disjoint P Q := disjoint_sdiff_self_right
      have hPQ : P ∪ Q = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
      obtain ⟨e, he, hdC, hndP, hndQ⟩ := hconn P Q ⟨a0, ha0P⟩ hQ_ne hdisj hPQ
      rcases Finset.not_disjoint_iff.mp hndP with ⟨x, hxe, hxP⟩
      rcases Finset.not_disjoint_iff.mp hndQ with ⟨y, hye, hyQ⟩
      have hxS : x ∈ S := (Finset.mem_filter.mp hxP).1
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyQ).1
      have hxy : x ≠ y := fun h => (Finset.mem_sdiff.mp hyQ).2 (h ▸ hxP)
      -- Add a unit edge flow from `y` to `x` along `e` to the existing flow `fx` from `x` to `a0`!
      rcases (Finset.mem_filter.mp hxP).2 with ⟨fx, hfxC, hfxS, hfxDiv⟩
      let e0 : ↥H.edges := ⟨e, he⟩
      let step : ↥H.edges → Fin K → Fin K → F := fun e' u v =>
        if e' = e0 then
          if y < x then (if u = y ∧ v = x then 1 else 0)
          else (if u = x ∧ v = y then -1 else 0)
        else 0
      have hstepDiv : ∀ k ∈ S,
          ∑ e' : ↥H.edges,
            ((∑ v ∈ S.filter (fun v => v ∈ e'.1 ∧ k < v), step e' k v) -
             (∑ u ∈ S.filter (fun u => u ∈ e'.1 ∧ u < k), step e' u k)) =
            (if k = y then (1 : F) else 0) - (if k = x then (1 : F) else 0) := by
        intro k hkS
        rw [Finset.sum_eq_single e0]
        · rcases lt_or_gt_of_ne hxy with hlt | hgt
          · -- `x < y`, so `¬ (y < x)`
            have hnotyx : ¬ (y < x) := not_lt.mpr (le_of_lt hlt)
            simp only [step, ↓reduceIte, hnotyx]
            have h1 : (∑ v ∈ S.filter (fun v => v ∈ e0.1 ∧ k < v), if k = x ∧ v = y then (-1 : F) else 0) =
                if k = x then -1 else 0 := by
              by_cases hkx : k = x
              · subst hkx
                rw [Finset.sum_eq_single y]
                · simp
                · intro v _ hvy; simp [hvy]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hyS, hye, hlt⟩) h
              · simp [hkx]
            have h2 : (∑ u ∈ S.filter (fun u => u ∈ e0.1 ∧ u < k), if u = x ∧ k = y then (-1 : F) else 0) =
                if k = y then -1 else 0 := by
              by_cases hky : k = y
              · subst hky
                rw [Finset.sum_eq_single x]
                · simp
                · intro u _ hux; simp [hux]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hxS, hxe, hlt⟩) h
              · simp [hky]
            rw [h1, h2]
            by_cases hkx : k = x
            · subst hkx; simp [hxy]
            · by_cases hky : k = y
              · subst hky; simp [hxy.symm]
              · simp [hkx, hky]
          · -- `y < x`
            simp only [step, ↓reduceIte, hgt]
            have h1 : (∑ v ∈ S.filter (fun v => v ∈ e0.1 ∧ k < v), if k = y ∧ v = x then (1 : F) else 0) =
                if k = y then 1 else 0 := by
              by_cases hky : k = y
              · subst hky
                rw [Finset.sum_eq_single x]
                · simp
                · intro v _ hvx; simp [hvx]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hxS, hxe, hgt⟩) h
              · simp [hky]
            have h2 : (∑ u ∈ S.filter (fun u => u ∈ e0.1 ∧ u < k), if u = y ∧ k = x then (1 : F) else 0) =
                if k = x then 1 else 0 := by
              by_cases hkx : k = x
              · subst hkx
                rw [Finset.sum_eq_single y]
                · simp
                · intro u _ huy; simp [huy]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hyS, hye, hgt⟩) h
              · simp [hkx]
            rw [h1, h2]
        · intro e' _ hne; simp [step, hne]
        · intro h; exact absurd (Finset.mem_univ e0) h
      have hy_flow : hasFlow y := by
        refine ⟨fun e' u v => fx e' u v + step e' u v, ?_, ?_, ?_⟩
        · intro e' u v hnd
          dsimp only; rw [hfxC e' u v hnd, zero_add]
          dsimp [step]; by_cases he' : e' = e0
          · subst he'; exact absurd hdC hnd
          · simp [he']
        · intro e' u v hnot
          dsimp only; rw [hfxS e' u v hnot, zero_add]
          dsimp [step]
          by_cases he' : e' = e0
          · subst he'; simp only [↓reduceIte]
            by_cases hlt : y < x
            · simp only [hlt, ↓reduceIte]
              split_ifs with h1
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨hyS, hxS, hye, hxe, hlt⟩ hnot
              · rfl
            · simp only [hlt, ↓reduceIte]
              split_ifs with h2
              · rcases h2 with ⟨rfl, rfl⟩
                exact absurd ⟨hxS, hyS, hxe, hye, lt_of_le_of_ne (not_lt.mp hlt) hxy⟩ hnot
              · rfl
          · simp [he']
        · intro k hkS
          have hadd : (∑ e' : ↥H.edges,
              ((∑ v ∈ S.filter (fun v => v ∈ e'.1 ∧ k < v), (fx e' k v + step e' k v)) -
               (∑ u ∈ S.filter (fun u => u ∈ e'.1 ∧ u < k), (fx e' u k + step e' u k)))) =
              (∑ e' : ↥H.edges,
                ((∑ v ∈ S.filter (fun v => v ∈ e'.1 ∧ k < v), fx e' k v) -
                 (∑ u ∈ S.filter (fun u => u ∈ e'.1 ∧ u < k), fx e' u k))) +
              (∑ e' : ↥H.edges,
                ((∑ v ∈ S.filter (fun v => v ∈ e'.1 ∧ k < v), step e' k v) -
                 (∑ u ∈ S.filter (fun u => u ∈ e'.1 ∧ u < k), step e' u k))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
          rw [hadd, hfxDiv k hkS, hstepDiv k hkS]; ring
      exact (Finset.mem_sdiff.mp hyQ).2 (Finset.mem_filter.mpr ⟨hyS, hy_flow⟩)
    -- Now combine `m b • flow(b)` over all `b ∈ S`!
    choose fb hfbC hfbS hfbDiv using fun (b : ↥S) => hGood_all b.1 b.2
    refine ⟨fun e u v => ∑ b : ↥S, m b.1 * fb b e u v, ?_, ?_, ?_⟩
    · intro e u v hnd
      exact Finset.sum_eq_zero fun b _ => by rw [hfbC b e u v hnd, mul_zero]
    · intro e u v hnot
      exact Finset.sum_eq_zero fun b _ => by rw [hfbS b e u v hnot, mul_zero]
    · intro k hkS
      have hcomm : (∑ e : ↥H.edges,
          ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), ∑ b : ↥S, m b.1 * fb b e k v) -
           (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), ∑ b : ↥S, m b.1 * fb b e u k))) =
          ∑ b : ↥S, m b.1 *
            (∑ e : ↥H.edges,
              ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), fb b e k v) -
               (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), fb b e u k))) := by
        have h1 : ∀ e : ↥H.edges,
            ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), ∑ b : ↥S, m b.1 * fb b e k v) -
             (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), ∑ b : ↥S, m b.1 * fb b e u k)) =
            ∑ b : ↥S, m b.1 *
              ((∑ v ∈ S.filter (fun v => v ∈ e.1 ∧ k < v), fb b e k v) -
               (∑ u ∈ S.filter (fun u => u ∈ e.1 ∧ u < k), fb b e u k)) := by
          intro e
          rw [Finset.sum_comm (s := S.filter (fun v => v ∈ e.1 ∧ k < v)),
              Finset.sum_comm (s := S.filter (fun u => u ∈ e.1 ∧ u < k)),
              ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      rw [hcomm]
      have hsub : (∑ b : ↥S, m b.1 * ((if k = b.1 then (1 : F) else 0) - (if k = a0 then (1 : F) else 0))) = m k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ b : ↥S, m b.1 * if k = b.1 then (1 : F) else 0) = m k := by
          rw [Finset.sum_eq_single ⟨k, hkS⟩]
          · simp
          · intro b _ hne; have : k ≠ b.1 := fun h => hne (Subtype.ext h.symm); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ b : ↥S, m b.1 * if k = a0 then (1 : F) else 0) = 0 := by
          rw [← Finset.sum_mul]
          have hSsum : (∑ b : ↥S, m b.1) = ∑ b ∈ S, m b := Finset.sum_coe_sort S m
          rw [hSsum, hsum, zero_mul]
        rw [h1, h2, sub_zero]
      calc _ = ∑ b : ↥S, m b.1 * ((if k = b.1 then (1 : F) else 0) - (if k = a0 then (1 : F) else 0)) :=
            Finset.sum_congr rfl fun b _ => by rw [hfbDiv b k hkS]
        _ = m k := hsub
  · refine ⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun k hk => absurd ⟨k, hk⟩ hS⟩

/-! ### 3. Theorem 4 Part 1: Necessity & Sufficiency of Vertex Connectivity -/

set_option maxHeartbeats 800000 in
/-- Necessity in Theorem 4 Part 1: every valid scheme requires `G_C[A \ C]` to be connected
    for all `|C| ≤ T` and `|A| ≥ U`. -/
lemma thm_feasibility_necessity {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    (C : Finset (Fin K)) (hCT : C.card ≤ T) (A : Finset (Fin K)) (hA : U ≤ A.card) :
    H.IsConnectedOn C (A \ C) := by
  intro P Q hP hQ hdisj hPQ
  by_contra hno
  push Not at hno
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hPsub : P ⊆ A \ C := by rw [← hPQ]; exact Finset.subset_union_left
  have hQsub : Q ⊆ A \ C := by rw [← hPQ]; exact Finset.subset_union_right
  have hPC : Disjoint P C := Disjoint.mono_left hPsub disjoint_sdiff_self_left
  have hQC : Disjoint Q C := Disjoint.mono_left hQsub disjoint_sdiff_self_left
  have hPA : P ⊆ A := hPsub.trans Finset.sdiff_subset
  have hQA : Q ⊆ A := hQsub.trans Finset.sdiff_subset
  -- No edge in `E_C` meets both `P` and `Q`!
  -- Partition primitive indices into `pIdx` (users in `P` + honest edges meeting `P`),
  -- `qIdx` (users in `Q` + honest edges not meeting `P`), and `cIdx = DIdx H C`.
  let eP := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ ¬ Disjoint e.1 P)
  let eNotP := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ Disjoint e.1 P)
  let pIdx : Finset (PrimIdx H) := P.image Sum.inl ∪ eP.image Sum.inr
  let qIdx : Finset (PrimIdx H) := Q.image Sum.inl ∪ eNotP.image Sum.inr
  let cIdx : Finset (PrimIdx H) := SecAggScheme.DIdx H C
  have hsep : pIdx ∩ qIdx ⊆ cIdx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · rcases Finset.mem_image.mp h1' with ⟨k1, hk1, rfl⟩
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨k2, hk2, heq⟩
        exact absurd (Sum.inl.inj heq ▸ hk2) (Finset.disjoint_left.mp hdisj hk1)
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
    · rcases Finset.mem_image.mp h1' with ⟨e1, he1, rfl⟩
      rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp h2' with ⟨e2, he2, heq⟩
        have he12 : e2 = e1 := Sum.inr.inj heq
        subst he12
        exact absurd (Finset.mem_filter.mp he2).2.2 (Finset.mem_filter.mp he1).2.2
  -- Every `k ∈ P` has `(W_k, X_k, Y_k^A)` determined by `(pIdx, cIdx)`, and every `k ∈ Q`
  -- has `(W_k, X_k, Y_k^A)` determined by `(qIdx, cIdx)`!
  let VP (ω : sch.Omega) := (sch.XSet P ω, sch.YSet A P hA hPA ω)
  let VQ (ω : sch.Omega) := (sch.XSet Q ω, sch.YSet A Q hA hQA ω)
  -- `I2Cond (Σ_P, VP) (Σ_Q, VQ) (D C) = 0` via `I2Cond_piDist_eq_zero`!
  let pFull := pIdx ∪ cIdx
  let qFull := qIdx ∪ cIdx
  have hsep_full : pFull ∩ qFull ⊆ cIdx := by
    intro idx hidx
    rcases Finset.mem_inter.mp hidx with ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with h1' | h1'
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hsep (Finset.mem_inter.mpr ⟨h1', h2'⟩)
      · exact h2'
    · exact h1'
  let getZP (p : ∀ idx : ↥pFull, sch.PrimCoord idx.1) (k : ↥P) (e : {e : ↥H.edges // k.1 ∈ e.1}) :
      sch.KeyType e.1 :=
    if hdC : Disjoint e.1.1 C then
      p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, k.2⟩⟩)))⟩
    else
      p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩)))⟩
  let getZQ (q : ∀ idx : ↥qFull, sch.PrimCoord idx.1) (k : ↥Q) (e : {e : ↥H.edges // k.1 ∈ e.1}) :
      sch.KeyType e.1 :=
    if hdC : Disjoint e.1.1 C then
      have hdP : Disjoint e.1.1 P := by
        by_contra hndP
        exact Finset.disjoint_left.mp (hno e.1.1 e.1.2 hdC hndP) e.2 k.2
      q ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC, hdP⟩)))⟩
    else
      q ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdC⟩)))⟩
  let fP : (∀ idx : ↥pFull, sch.PrimCoord idx.1) →
      (Fin sch.L → sch.F) × ((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) := fun p =>
    (fun l => ∑ k ∈ P.attach, p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩ l,
     (fun k => sch.enc1 k.1 (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩) (getZP p k),
      fun k => sch.enc2 A hA k.1 (hPA k.2) (p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩) (getZP p k)))
  let fQ : (∀ idx : ↥qFull, sch.PrimCoord idx.1) →
      (Fin sch.L → sch.F) × ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) := fun q =>
    (fun l => ∑ k ∈ Q.attach, q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩ l,
     (fun k => sch.enc1 k.1 (q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩) (getZQ q k),
      fun k => sch.enc2 A hA k.1 (hQA k.2) (q ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2))⟩) (getZQ q k)))
  have hind := I2Cond_piDist_eq_zero sch.primDist pFull qFull cIdx hsep_full fP fQ
  rw [← sch.dist_eq_piDist] at hind
  -- Identify `fP ∘ restrictTuple = (Σ_P, VP)`, `fQ ∘ restrictTuple = (Σ_Q, VQ)`, and `restrictTuple cIdx ↔ D C`
  have hfP_eq : (fun ω => fP (restrictTuple (fun idx (ω : sch.Omega) => ω idx) pFull ω)) =
      fun ω => (sch.Sigma P ω, VP ω) := by
    funext ω
    refine Prod.ext (funext fun l => ?_) (Prod.ext ?_ ?_)
    · dsimp [fP, restrictTuple, SecAggScheme.Sigma, SecAggScheme.W]
      exact Finset.sum_attach P (fun k => ω (Sum.inl k) l)
    · funext k; dsimp [fP, VP, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.W, SecAggScheme.ZUser]
      congr 1; funext e; dsimp [getZP, restrictTuple]; by_cases hd : Disjoint e.1.1 C <;> simp [hd] <;> rfl
    · funext k; dsimp [fP, VP, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.W, SecAggScheme.ZUser]
      congr 1; funext e; dsimp [getZP, restrictTuple]; by_cases hd : Disjoint e.1.1 C <;> simp [hd] <;> rfl
  have hfQ_eq : (fun ω => fQ (restrictTuple (fun idx (ω : sch.Omega) => ω idx) qFull ω)) =
      fun ω => (sch.Sigma Q ω, VQ ω) := by
    funext ω
    refine Prod.ext (funext fun l => ?_) (Prod.ext ?_ ?_)
    · dsimp [fQ, restrictTuple, SecAggScheme.Sigma, SecAggScheme.W]
      exact Finset.sum_attach Q (fun k => ω (Sum.inl k) l)
    · funext k; dsimp [fQ, VQ, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.W, SecAggScheme.ZUser]
      congr 1; funext e; dsimp [getZQ, restrictTuple]; by_cases hd : Disjoint e.1.1 C <;> simp [hd] <;> rfl
    · funext k; dsimp [fQ, VQ, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.W, SecAggScheme.ZUser]
      congr 1; funext e; dsimp [getZQ, restrictTuple]; by_cases hd : Disjoint e.1.1 C <;> simp [hd] <;> rfl
  rw [hfP_eq, hfQ_eq] at hind
  -- Transfer conditioning from `restrictTuple cIdx` to `sch.D C`
  have hind_D : I2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω)) (fun ω => (sch.Sigma Q ω, VQ ω)) (sch.D C) = 0 := by
    let toD : (∀ idx : ↥cIdx, sch.PrimCoord idx.1) →
        ((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) := fun p =>
      (fun k => p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ k.2)⟩,
       fun e => p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩))⟩)
    let fromD : ((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) →
        (∀ idx : ↥cIdx, sch.PrimCoord idx.1) := fun d idx => by
      cases h : idx.1 with
      | inl k =>
        have hkC : k ∈ C := by
          have hm := idx.2; rw [h] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨k', hk', heq⟩; cases heq; exact hk'
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
        exact d.1 ⟨k, hkC⟩
      | inr e =>
        have hnd : ¬ Disjoint e.1 C := by
          have hm := idx.2; rw [h] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; cases heq; exact (Finset.mem_filter.mp he').2
        exact d.2 ⟨e, Finset.mem_filter.mpr ⟨e.2, hnd⟩⟩
    have h1 : sch.D C = toD ∘ restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx := rfl
    have h2 : restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx = fromD ∘ sch.D C := by
      funext ω idx; cases idx with | mk v hv => cases v with
      | inl k => dsimp [fromD, restrictTuple]; rfl
      | inr e => dsimp [fromD, restrictTuple]; rfl
    have hEqC : ∀ {β : Type} [Fintype β] (f : sch.Omega → β),
        H2Cond sch.dist f (sch.D C) = H2Cond sch.dist f (restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx) := by
      intro β _ f
      apply le_antisymm
      · rw [h2]; exact H2Cond_comp_right_le sch.dist f (sch.D C) fromD
      · rw [h1]; exact H2Cond_comp_right_le sch.dist f (restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx) toD
    have hEqC2 : H2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω))
        (fun ω => ((sch.Sigma Q ω, VQ ω), sch.D C ω)) =
        H2Cond sch.dist (fun ω => (sch.Sigma P ω, VP ω))
        (fun ω => ((sch.Sigma Q ω, VQ ω), restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx ω)) := by
      apply le_antisymm
      · have hc : (fun ω => ((sch.Sigma Q ω, VQ ω), restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx ω)) =
            (fun p => (p.1, fromD p.2)) ∘ (fun ω => ((sch.Sigma Q ω, VQ ω), sch.D C ω)) := by
          funext ω; simp [h2]
        rw [hc]; exact H2Cond_comp_right_le sch.dist _ _ _
      · have hc : (fun ω => ((sch.Sigma Q ω, VQ ω), sch.D C ω)) =
            (fun p => (p.1, toD p.2)) ∘ (fun ω => ((sch.Sigma Q ω, VQ ω), restrictTuple (fun idx (ω : sch.Omega) => ω idx) cIdx ω)) := by
          funext ω; simp [h1]
        rw [hc]; exact H2Cond_comp_right_le sch.dist _ _ _
    rw [I2Cond_eq_sub] at hind ⊢
    rw [hEqC, hEqC2]; exact hind
  -- From `(Σ_P, VP) ⊥ (Σ_Q, VQ) | D_C`, we get `I(Σ_P; Σ_Q | VP, VQ, D_C) = 0`!
  have hPQ_ind : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, sch.D C ω)) = 0 := by
    -- `H(Σ_P | VP, VQ, D_C) ≥ H(Σ_P | VP, Σ_Q, VQ, D_C) = H(Σ_P | VP, D_C)`? Yes, since `(Σ_P, VP) ⊥ (Σ_Q, VQ) | D_C`!
    have hge := I2Cond_nonneg sch.dist (sch.Sigma P) (sch.Sigma Q) (fun ω => (VP ω, VQ ω, sch.D C ω))
    -- Use `I(Σ_P; (Σ_Q, VQ) | VP, D_C) = 0` (chain rule from `hind_D`)
    have h1 : I2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (VP ω, sch.D C ω)) = 0 := by
      have hnn1 := I2Cond_nonneg sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, VQ ω)) (fun ω => (VP ω, sch.D C ω))
      have hnn2 := I2Cond_nonneg sch.dist VP (fun ω => (sch.Sigma Q ω, VQ ω)) (sch.D C)
      rw [I2Cond_eq_sub] at hind_D hnn1 hnn2 ⊢
      have hc1 := H2Cond_pair_left sch.dist (sch.Sigma P) VP (sch.D C)
      have hc2 := H2Cond_pair_left sch.dist (sch.Sigma P) VP (fun ω => ((sch.Sigma Q ω, VQ ω), sch.D C ω))
      have hrb := H2Cond_reord_3b sch.dist (sch.Sigma P) VP (fun ω => (sch.Sigma Q ω, VQ ω)) (sch.D C)
      linarith
    -- Now `H(Σ_P | VP, VQ, D_C) ≤ H(Σ_P | VP, D_C)` and `H(Σ_P | Σ_Q, VP, VQ, D_C) = H(Σ_P | (Σ_Q, VQ), VP, D_C)`!
    rw [I2Cond_eq_sub] at h1 hge ⊢
    have hle1 : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) ≤
        H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, sch.D C ω)) :=
      H2Cond_comp_right_le sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) (fun t => (t.1, t.2.2))
    have heq2 : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, sch.D C ω))) =
        H2Cond sch.dist (sch.Sigma P) (fun ω => ((sch.Sigma Q ω, VQ ω), (VP ω, sch.D C ω))) := by
      apply le_antisymm
      · exact H2Cond_comp_right_le sch.dist (sch.Sigma P)
          (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, sch.D C ω))) (fun t => ((t.1, t.2.2.1), (t.2.1, t.2.2.2)))
      · exact H2Cond_comp_right_le sch.dist (sch.Sigma P)
          (fun ω => ((sch.Sigma Q ω, VQ ω), (VP ω, sch.D C ω))) (fun t => (t.1.1, (t.2.1, t.1.2, t.2.2)))
    rw [heq2] at hge ⊢; linarith
  -- Decodability gives `H(Σ_{A \ C} | VP, VQ, D_C) = 0`, where `Σ_{A \ C} = Σ_P + Σ_Q`!
  have hdec0 := hvalid.1 A A hA Finset.Subset.rfl hA
  unfold HqCond at hdec0
  have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) = 0 :=
    (div_eq_zero_iff.mp hdec0).resolve_right (ne_of_gt hqpos)
  -- `(XSet A, YSet A A)` is determined by `(VP, VQ, D C)`!
  let toA : (((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
      ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
      ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) →
      ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥A, sch.YType A hA k.1)) := fun p =>
    (fun k =>
      if hkC : k.1 ∈ C then
        sch.enc1 k.1 (p.2.2.1 ⟨k.1, hkC⟩)
          (fun e => p.2.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, hkC⟩⟩⟩)
      else if hkP : k.1 ∈ P then p.1.1 ⟨k.1, hkP⟩
      else p.2.1.1 ⟨k.1, (Finset.mem_union.mp (hPQ.symm ▸ Finset.mem_sdiff.mpr ⟨k.2, hkC⟩)).resolve_left hkP⟩,
     fun k =>
      if hkC : k.1 ∈ C then
        sch.enc2 A hA k.1 k.2 (p.2.2.1 ⟨k.1, hkC⟩)
          (fun e => p.2.2.2 ⟨e.1, Finset.mem_filter.mpr ⟨e.1.2, by rw [Finset.not_disjoint_iff]; exact ⟨k.1, e.2, hkC⟩⟩⟩)
      else if hkP : k.1 ∈ P then p.1.2 ⟨k.1, hkP⟩
      else p.2.1.2 ⟨k.1, (Finset.mem_union.mp (hPQ.symm ▸ Finset.mem_sdiff.mpr ⟨k.2, hkC⟩)).resolve_left hkP⟩)
  have htoA : (fun ω => (sch.XSet A ω, sch.YSet A A hA Finset.Subset.rfl ω)) =
      toA ∘ (fun ω => (VP ω, VQ ω, sch.D C ω)) := by
    funext ω; refine Prod.ext ?_ ?_
    · funext k; dsimp [toA, VP, VQ, SecAggScheme.XSet, SecAggScheme.X, SecAggScheme.D, SecAggScheme.WSet, SecAggScheme.ZEdges, SecAggScheme.ZUser]
      split_ifs <;> rfl
    · funext k; dsimp [toA, VP, VQ, SecAggScheme.YSet, SecAggScheme.Y, SecAggScheme.D, SecAggScheme.WSet, SecAggScheme.ZEdges, SecAggScheme.ZUser]
      split_ifs <;> rfl
  have hSigAC0 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (VP ω, VQ ω, sch.D C ω)) = 0 := by
    have hSigA0 : H2Cond sch.dist (sch.Sigma A) (fun ω => (VP ω, VQ ω, sch.D C ω)) = 0 := by
      have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (VP ω, VQ ω, sch.D C ω)) toA
      have hge := H2Cond_nonneg sch.dist (sch.Sigma A) (fun ω => (VP ω, VQ ω, sch.D C ω))
      rw [← htoA] at hle; linarith
    let obs (ω : sch.Omega) := (VP ω, VQ ω, sch.D C ω)
    let subC : (Fin sch.L → sch.F) × (((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
        ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
        ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) →
        (Fin sch.L → sch.F) :=
      fun p l => p.1 l - ∑ k ∈ (A ∩ C).attach, p.2.2.2.1 ⟨k.1, (Finset.mem_inter.mp k.2).2⟩ l
    have hcomp : sch.Sigma (A \ C) = subC ∘ (fun ω => (sch.Sigma A ω, obs ω)) := by
      funext ω l; dsimp [subC, obs, SecAggScheme.Sigma, SecAggScheme.D, SecAggScheme.WSet]
      have h1 : (∑ k ∈ (A ∩ C).attach, sch.W k.1 ω l) = ∑ k ∈ A ∩ C, sch.W k ω l :=
        Finset.sum_attach (A ∩ C) (fun k => sch.W k ω l)
      have h2 : (∑ k ∈ A \ C, sch.W k ω l) + (∑ k ∈ A ∩ C, sch.W k ω l) = ∑ k ∈ A, sch.W k ω l := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
            Finset.sdiff_union_inter]
      rw [h1, ← h2]; ring
    have hle := H2Cond_comp_left_le sch.dist (fun ω => (sch.Sigma A ω, obs ω)) subC obs
    rw [← hcomp] at hle
    have hpair : H2Cond sch.dist (fun ω => (sch.Sigma A ω, obs ω)) obs = 0 := by
      have hc := H2Cond_pair_left sch.dist (sch.Sigma A) obs obs
      have hself : H2Cond sch.dist obs obs = 0 := by
        unfold H2Cond
        have : H2 sch.dist (fun ω => (obs ω, obs ω)) = H2 sch.dist obs :=
          le_antisymm (H2_comp_le sch.dist obs (fun p => (p, p))) (H2_comp_le sch.dist (fun ω => (obs ω, obs ω)) Prod.fst)
        linarith
      have hle2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (obs ω, obs ω)) ≤
          H2Cond sch.dist (sch.Sigma A) obs :=
        H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (obs ω, obs ω)) Prod.fst
      have hge2 := H2Cond_nonneg sch.dist (sch.Sigma A) (fun ω => (obs ω, obs ω))
      linarith [hSigA0]
    have hge := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) obs
    linarith
  -- Since `Σ_P + Σ_Q = Σ_{A \ C}` is deterministic given `obs`, `H(Σ_P | Σ_Q, obs) = 0`!
  have hSP_given_SQ : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, (VP ω, VQ ω, sch.D C ω))) = 0 := by
    let obs (ω : sch.Omega) := (VP ω, VQ ω, sch.D C ω)
    let recP : (Fin sch.L → sch.F) × ((Fin sch.L → sch.F) × (((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
        ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
        ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) →
        (Fin sch.L → sch.F) := fun p l => p.1 l - p.2.1 l
    have hcomp : sch.Sigma P = recP ∘ (fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Q ω, obs ω))) := by
      funext ω l; dsimp [recP, SecAggScheme.Sigma]
      rw [← hPQ, Finset.sum_union hdisj]; ring
    have hle := H2Cond_comp_left_le sch.dist (fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Q ω, obs ω)))
      recP (fun ω => (sch.Sigma Q ω, obs ω))
    rw [← hcomp] at hle
    have hpair : H2Cond sch.dist (fun ω => (sch.Sigma (A \ C) ω, (sch.Sigma Q ω, obs ω)))
        (fun ω => (sch.Sigma Q ω, obs ω)) = 0 := by
      let Y (ω : sch.Omega) := (sch.Sigma Q ω, obs ω)
      have hc := H2Cond_pair_left sch.dist (sch.Sigma (A \ C)) Y Y
      have hself : H2Cond sch.dist Y Y = 0 := by
        unfold H2Cond
        have : H2 sch.dist (fun ω => (Y ω, Y ω)) = H2 sch.dist Y :=
          le_antisymm (H2_comp_le sch.dist Y (fun p => (p, p))) (H2_comp_le sch.dist (fun ω => (Y ω, Y ω)) Prod.fst)
        linarith
      have hle2 : H2Cond sch.dist (sch.Sigma (A \ C)) (fun ω => (Y ω, Y ω)) ≤
          H2Cond sch.dist (sch.Sigma (A \ C)) obs :=
        H2Cond_comp_right_le sch.dist (sch.Sigma (A \ C)) (fun ω => (Y ω, Y ω)) (fun t => t.1.2)
      have hge2 := H2Cond_nonneg sch.dist (sch.Sigma (A \ C)) (fun ω => (Y ω, Y ω))
      linarith
    have hge := H2Cond_nonneg sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, obs ω))
    linarith
  -- Combining `hPQ_ind` and `hSP_given_SQ` yields `H(Σ_P | VP, VQ, D_C) = 0`!
  rw [I2Cond_eq_sub] at hPQ_ind
  have hSP_0 : H2Cond sch.dist (sch.Sigma P) (fun ω => (VP ω, VQ ω, sch.D C ω)) = 0 := by linarith
  -- Contradiction with security: `H(Σ_P | VP, VQ, D_C) ≥ H(Σ_P | XAll, YSet A A, Σ_{A\C}, D_C) = H(Σ_P | Σ_{A\C}, D_C) = L log2 q > 0`!
  have hsec := hvalid.2 A C hA hCT
  unfold IqCond at hsec
  have hsec2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
      (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
      (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) = 0 :=
    (div_eq_zero_iff.mp hsec).resolve_right (ne_of_gt hqpos)
  have hSP_sec : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) =
      H2Cond sch.dist (sch.Sigma P)
        (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) := by
    have hge := I2Cond_nonneg sch.dist (sch.Sigma P)
      (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
      (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω))
    have hle : I2Cond sch.dist (sch.Sigma P)
        (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
        (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) ≤
        I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
          (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) := by
      rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
      let projP : ((∀ _ : ↥(Hypergraph.honestUsers C), Fin sch.L → sch.F) ×
          ((Fin sch.L → sch.F) × ((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) →
          ((Fin sch.L → sch.F) × ((Fin sch.L → sch.F) × ((∀ _ : ↥C, Fin sch.L → sch.F) ×
            (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) := fun p =>
        (fun l => ∑ k ∈ P.attach, p.1 ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hPC k.2⟩⟩ l, p.2)
      have hcomp : (fun ω => (sch.Sigma P ω, (sch.Sigma (A \ C) ω, sch.D C ω))) =
          projP ∘ (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) := by
        funext ω; refine Prod.ext (funext fun l => ?_) rfl
        dsimp [projP, SecAggScheme.Sigma, SecAggScheme.WSet]
        exact (Finset.sum_attach P (fun k => sch.W k ω l)).symm
      have hsub := H2Cond_comp_right_le sch.dist (fun ω => (sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω))
        (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, (sch.Sigma (A \ C) ω, sch.D C ω))) projP
      rw [← hcomp] at hsub; linarith
    rw [I2Cond_eq_sub] at hge hle; linarith
  have hSP_le0 : H2Cond sch.dist (sch.Sigma P)
      (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) ≤ 0 := by
    let projObs : (((∀ k : Fin K, sch.XType k) × (∀ k : ↥A, sch.YType A hA k.1)) ×
        ((Fin sch.L → sch.F) × ((∀ _ : ↥C, Fin sch.L → sch.F) ×
          (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)))) →
        (((∀ k : ↥P, sch.XType k.1) × (∀ k : ↥P, sch.YType A hA k.1)) ×
         ((∀ k : ↥Q, sch.XType k.1) × (∀ k : ↥Q, sch.YType A hA k.1)) ×
         ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) :=
      fun p => ((fun k => p.1.1 k.1, fun k => p.1.2 ⟨k.1, hPA k.2⟩),
                (fun k => p.1.1 k.1, fun k => p.1.2 ⟨k.1, hQA k.2⟩), p.2.2)
    have hcomp : (fun ω => (VP ω, VQ ω, sch.D C ω)) =
        projObs ∘ (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) := rfl
    have hle := H2Cond_comp_right_le sch.dist (sch.Sigma P)
      (fun ω => ((sch.XAll ω, sch.YSet A A hA Finset.Subset.rfl ω), (sch.Sigma (A \ C) ω, sch.D C ω))) projObs
    rw [← hcomp] at hle; linarith
  -- Finally, `H(Σ_P | Σ_{A \ C}, D_C) = L log2 q > 0` because `P` and `Q` are nonempty disjoint!
  have hSP_pos : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma (A \ C) ω, sch.D C ω)) =
      (sch.L : ℝ) * log2 sch.q := by
    have hP1 := sch.HqCond_Sigma_D C P hP hPC
    have hQ1 := sch.HqCond_Sigma_D C Q hQ hQC
    have h1 := sch.HqCond_Sigma_D C (A \ C) (by rcases hP with ⟨u, hu⟩; exact ⟨u, hPsub hu⟩) disjoint_sdiff_self_left
    unfold HqCond at hP1 hQ1 h1
    have hP2 : H2Cond sch.dist (sch.Sigma P) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp hP1
    have hQ2 : H2Cond sch.dist (sch.Sigma Q) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp hQ1
    have h1_2 : H2Cond sch.dist (sch.Sigma (A \ C)) (sch.D C) = (sch.L : ℝ) * log2 sch.q :=
      (div_eq_iff (ne_of_gt hqpos)).mp h1
    have hPQ_ind : I2Cond sch.dist (sch.Sigma P) (sch.Sigma Q) (sch.D C) = 0 := by
      let fP' : ((idx : ↥(P.image Sum.inl)) → sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
        fun p l => ∑ k ∈ P.attach, p ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l
      let fQ' : ((idx : ↥(Q.image Sum.inl)) → sch.PrimCoord idx.1) → (Fin sch.L → sch.F) :=
        fun q l => ∑ k ∈ Q.attach, q ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩ l
      have hsep' : P.image Sum.inl ∩ Q.image Sum.inl ⊆ SecAggScheme.DIdx H C := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
        rcases Finset.mem_image.mp hx1 with ⟨u, huP, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨v, hvQ, hv⟩
        injection hv with huv; subst huv
        exact absurd hvQ (Finset.disjoint_left.mp hdisj huP)
      have hind0 := I2Cond_piDist_eq_zero sch.primDist (P.image Sum.inl) (Q.image Sum.inl)
        (SecAggScheme.DIdx H C) hsep' fP' fQ'
      have hfP' : (fun ω => fP' (restrictTuple (fun idx ω => ω idx) (P.image Sum.inl) ω)) = sch.Sigma P := by
        funext ω l; exact Finset.sum_attach P (fun k => sch.W k ω l)
      have hfQ' : (fun ω => fQ' (restrictTuple (fun idx ω => ω idx) (Q.image Sum.inl) ω)) = sch.Sigma Q := by
        funext ω l; exact Finset.sum_attach Q (fun k => sch.W k ω l)
      rw [hfP', hfQ'] at hind0
      -- `I(Σ_P; Σ_Q | D_C) = I(Σ_P; Σ_Q | restrictTuple DIdx)` since `D_C` and `restrictTuple DIdx` determine each other
      let toD' : ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) →
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) :=
        fun d => (fun k => d ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩)⟩,
                  fun e => d ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩)⟩)
      let fromD' : ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) →
          ((idx : ↥(SecAggScheme.DIdx H C)) → sch.PrimCoord idx.1) := fun d idx =>
        match idx with
        | ⟨Sum.inl k, hk⟩ => d.1 ⟨k, by
            rcases Finset.mem_union.mp hk with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'
            · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq⟩
        | ⟨Sum.inr e, he⟩ => d.2 ⟨e, by
            rcases Finset.mem_union.mp he with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩; cases heq
            · rcases Finset.mem_image.mp h2 with ⟨e', he', heq⟩; injection heq with hee; subst hee
              exact Finset.mem_filter.mpr ⟨e'.2, (Finset.mem_filter.mp he').2⟩⟩
      have hd1 : sch.D C = toD' ∘ restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) := by
        funext ω; refine Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
      have hd2 : restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) = fromD' ∘ sch.D C := by
        funext ω idx; cases idx with | mk v hv => cases v <;> rfl
      have hEq1 : H2Cond sch.dist (sch.Sigma P) (sch.D C) =
          H2Cond sch.dist (sch.Sigma P) (restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C)) :=
        le_antisymm (hd2 ▸ H2Cond_comp_right_le sch.dist _ _ fromD') (hd1 ▸ H2Cond_comp_right_le sch.dist _ _ toD')
      have hEq2 : H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, sch.D C ω)) =
          H2Cond sch.dist (sch.Sigma P) (fun ω => (sch.Sigma Q ω, restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) ω)) := by
        apply le_antisymm
        · have hc : (fun ω => (sch.Sigma Q ω, restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) ω)) =
              (fun p => (p.1, fromD' p.2)) ∘ (fun ω => (sch.Sigma Q ω, sch.D C ω)) := by funext ω; simp [hd2]
          rw [hc]; exact H2Cond_comp_right_le sch.dist _ _ _
        · have hc : (fun ω => (sch.Sigma Q ω, sch.D C ω)) =
              (fun p => (p.1, toD' p.2)) ∘ (fun ω => (sch.Sigma Q ω, restrictTuple (fun idx (ω : sch.Omega) => ω idx) (SecAggScheme.DIdx H C) ω)) := by funext ω; simp [hd1]
          rw [hc]; exact H2Cond_comp_right_le sch.dist _ _ _
      rw [I2Cond_eq_sub] at hind0 ⊢; rw [hEq1, hEq2]; exact hind0
    have hpair2 : H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) (sch.D C) =
        2 * (sch.L : ℝ) * log2 sch.q := by
      rw [I2Cond_eq_sub] at hPQ_ind
      have hc := H2Cond_pair_left sch.dist (sch.Sigma P) (sch.Sigma Q) (sch.D C)
      linarith
    have hbij : H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma (A \ C) ω)) (sch.D C) =
        H2Cond sch.dist (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) (sch.D C) := by
      apply le_antisymm
      · let f1 : ((Fin sch.L → sch.F) × (Fin sch.L → sch.F)) → ((Fin sch.L → sch.F) × (Fin sch.L → sch.F)) :=
          fun p => (p.1, fun l => p.1 l + p.2 l)
        have hc : (fun ω => (sch.Sigma P ω, sch.Sigma (A \ C) ω)) =
            f1 ∘ (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) := by
          funext ω; refine Prod.ext rfl (funext fun l => ?_)
          dsimp [f1, SecAggScheme.Sigma]; rw [← hPQ, Finset.sum_union hdisj]
        rw [hc]; exact H2Cond_comp_left_le sch.dist _ f1 (sch.D C)
      · let f2 : ((Fin sch.L → sch.F) × (Fin sch.L → sch.F)) → ((Fin sch.L → sch.F) × (Fin sch.L → sch.F)) :=
          fun p => (p.1, fun l => p.2 l - p.1 l)
        have hc : (fun ω => (sch.Sigma P ω, sch.Sigma Q ω)) =
            f2 ∘ (fun ω => (sch.Sigma P ω, sch.Sigma (A \ C) ω)) := by
          funext ω; refine Prod.ext rfl (funext fun l => ?_)
          dsimp [f2, SecAggScheme.Sigma]; rw [← hPQ, Finset.sum_union hdisj]; ring
        rw [hc]; exact H2Cond_comp_left_le sch.dist _ f2 (sch.D C)
    have hcr := H2Cond_pair_left sch.dist (sch.Sigma P) (sch.Sigma (A \ C)) (sch.D C)
    linarith
  have hLq_pos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  linarith

/-- Sufficiency in Theorem 4 Part 1: if `κ(G_C) ≥ min(K - U + 1, K - T - 1)` for all `|C| = T`,
    then for EVERY finite field `F`, there exists a valid `L = 1` linear scheme over `F`
    (hence `(AchievableJoint H U T).Nonempty`). -/
theorem thm_feasibility_sufficiency (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {K U T : ℕ} {H : Hypergraph K} (hTU : T < U) (hUK : U < K)
    (hκ : ∀ C : Finset (Fin K), C.card = T → H.VertexConnectivityGe C (min (K - U + 1) (K - T - 1))) :
    (AchievableJoint H U T).Nonempty := by
  classical
  have hmax : ∀ C : Finset (Fin K), C.card = T → ∀ A : Finset (Fin K), U ≤ A.card →
      H.IsConnectedOn C (A \ C) := fun C hC =>
    (H.vertexConnectivityGe_iff_active_connected hTU hUK C hC).mp (hκ C hC)
  have hall : ∀ C : Finset (Fin K), C.card ≤ T → ∀ A : Finset (Fin K), U ≤ A.card →
      H.IsConnectedOn C (A \ C) := fun C hC A hA =>
    H.isConnectedOn_of_maximal hTU hUK hmax C hC A hA
  -- Index types for Round-1 keys `(i, B)` and Round-2 pairwise keys `(B, u, v)` on each edge `e`
  let Bs := (Finset.univ : Finset (Fin K)).powersetCard U
  let KIdx (e : ↥H.edges) := (Fin K × ↥Bs) ⊕ (↥Bs × Fin K × Fin K)
  let eqK (e : ↥H.edges) : Fin (Fintype.card (KIdx e)) ≃ KIdx e := (Fintype.equivFin (KIdx e)).symm
  let eqX : Fin (Fintype.card ↥Bs) ≃ ↥Bs := (Fintype.equivFin ↥Bs).symm
  -- Deterministic assignment of each `(e, i, B)` with `e ∩ B ≠ ∅` to `min (e ∩ B)`
  let assign (e : Finset (Fin K)) (B : Finset (Fin K)) : Option (Fin K) :=
    if h : (e ∩ B).Nonempty then some ((e ∩ B).min' h) else none
  let S : LinearSecAgg F H U T :=
    { L := 1
      hL := Nat.one_pos
      keyDim := fun e => Fintype.card (KIdx e)
      xDim := fun _ => Fintype.card ↥Bs
      yDim := fun _ _ _ => Fintype.card ↥Bs
      enc1 := fun i w z idx =>
        let B := eqX idx
        w 0 + ∑ e : {e : ↥H.edges // i ∈ e.1},
          if ¬ Disjoint e.1.1 B.1 then z e ((eqK e.1).symm (Sum.inl (i, B))) else 0
      enc2 := fun A _ k _ _ z idx =>
        let B := eqX idx
        if hkB : k ∈ B.1 ∧ B.1 ⊆ A then
          (∑ e : {e : ↥H.edges // k ∈ e.1},
            ∑ i ∈ A,
              if i ∈ e.1.1 ∧ assign e.1.1 B.1 = some k then
                z e ((eqK e.1).symm (Sum.inl (i, B)))
              else 0) +
          (∑ e : {e : ↥H.edges // k ∈ e.1},
            ((∑ v ∈ B.1.filter (fun v => v ∈ e.1.1 ∧ k < v), z e ((eqK e.1).symm (Sum.inr (B, k, v)))) -
             (∑ u ∈ B.1.filter (fun u => u ∈ e.1.1 ∧ u < k), z e ((eqK e.1).symm (Sum.inr (B, u, k))))))
        else 0
      enc1_add := fun i w₁ w₂ z₁ z₂ => by
        funext idx; simp only [Pi.add_apply]
        have hsum : (∑ e : {e : ↥H.edges // i ∈ e.1},
            if ¬ Disjoint e.1.1 (eqX idx).1 then z₁ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) +
              z₂ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) =
            (∑ e : {e : ↥H.edges // i ∈ e.1},
              if ¬ Disjoint e.1.1 (eqX idx).1 then z₁ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) +
            (∑ e : {e : ↥H.edges // i ∈ e.1},
              if ¬ Disjoint e.1.1 (eqX idx).1 then z₂ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [hsum]; ring
      enc2_add := fun A _ k _ w₁ w₂ z₁ z₂ => by
        funext idx; simp only [Pi.add_apply]
        split_ifs with hkB
        · have h1 : (∑ e : {e : ↥H.edges // k ∈ e.1},
              ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 (eqX idx).1 = some k then
                z₁ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) + z₂ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) =
              (∑ e : {e : ↥H.edges // k ∈ e.1},
                ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 (eqX idx).1 = some k then
                  z₁ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) +
              (∑ e : {e : ↥H.edges // k ∈ e.1},
                ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 (eqX idx).1 = some k then
                  z₂ e ((eqK e.1).symm (Sum.inl (i, eqX idx))) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          have h2 : (∑ e : {e : ↥H.edges // k ∈ e.1},
              ((∑ v ∈ (eqX idx).1.filter (fun v => v ∈ e.1.1 ∧ k < v),
                  (z₁ e ((eqK e.1).symm (Sum.inr (eqX idx, k, v))) + z₂ e ((eqK e.1).symm (Sum.inr (eqX idx, k, v))))) -
               (∑ u ∈ (eqX idx).1.filter (fun u => u ∈ e.1.1 ∧ u < k),
                  (z₁ e ((eqK e.1).symm (Sum.inr (eqX idx, u, k))) + z₂ e ((eqK e.1).symm (Sum.inr (eqX idx, u, k))))))) =
              (∑ e : {e : ↥H.edges // k ∈ e.1},
                ((∑ v ∈ (eqX idx).1.filter (fun v => v ∈ e.1.1 ∧ k < v),
                    z₁ e ((eqK e.1).symm (Sum.inr (eqX idx, k, v)))) -
                 (∑ u ∈ (eqX idx).1.filter (fun u => u ∈ e.1.1 ∧ u < k),
                    z₁ e ((eqK e.1).symm (Sum.inr (eqX idx, u, k)))))) +
              (∑ e : {e : ↥H.edges // k ∈ e.1},
                ((∑ v ∈ (eqX idx).1.filter (fun v => v ∈ e.1.1 ∧ k < v),
                    z₂ e ((eqK e.1).symm (Sum.inr (eqX idx, k, v)))) -
                 (∑ u ∈ (eqX idx).1.filter (fun u => u ∈ e.1.1 ∧ u < k),
                    z₂ e ((eqK e.1).symm (Sum.inr (eqX idx, u, k)))))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
          rw [h1, h2]; ring
        · ring }
  -- 1. Decodability: any `U2 ⊆ A` with `|U2| ≥ U` contains some `B ∈ Bs`, and `∑_{i ∈ A} X_{i, B} - ∑_{k ∈ B} Y_{k, B}^A = Σ_A`!
  have hdec : S.toSecAggScheme.IsDecodable := by
    apply S.isDecodable_of_decoder
    intro A U2 hA hsub hU2
    obtain ⟨B0, hB0_sub, hB0_card⟩ := Finset.exists_subset_card_eq hU2
    have hB0_mem : B0 ∈ Bs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB0_card⟩
    let bIdx := eqX.symm ⟨B0, hB0_mem⟩
    refine ⟨fun p _ =>
      (∑ i : ↥A, p.1 i bIdx) - (∑ k ∈ B0.attach, p.2 ⟨k.1, hB0_sub k.2⟩ bIdx), ?_⟩
    intro ω; funext l; fin_cases l
    have hB0_eq : eqX bIdx = ⟨B0, hB0_mem⟩ := eqX.apply_symm_apply _
    -- Telescoping of pairwise keys on each edge `e`
    have hpair_zero : ∀ e : ↥H.edges,
        (∑ k ∈ B0.filter (fun k => k ∈ e.1),
          ((∑ v ∈ B0.filter (fun v => v ∈ e.1 ∧ k < v),
              ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, k, v)))) -
           (∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k),
              ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))))) = 0 := by
      intro e
      rw [Finset.sum_sub_distrib]
      have hswap : (∑ k ∈ B0.filter (fun k => k ∈ e.1),
          ∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k),
            ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F)) =
          ∑ u ∈ B0.filter (fun u => u ∈ e.1),
            ∑ k ∈ B0.filter (fun k => k ∈ e.1 ∧ u < k),
              ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F) := by
        have hL : (∑ k ∈ B0.filter (fun k => k ∈ e.1),
            ∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k),
              ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F)) =
            ∑ k ∈ B0, ∑ u ∈ B0, if k ∈ e.1 ∧ u ∈ e.1 ∧ u < k then
              ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ∈ e.1
          · simp only [hk, ↓reduceIte, true_and, Finset.sum_filter]
          · simp [hk]
        have hR : (∑ u ∈ B0.filter (fun u => u ∈ e.1),
            ∑ k ∈ B0.filter (fun k => k ∈ e.1 ∧ u < k),
              ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F)) =
            ∑ u ∈ B0, ∑ k ∈ B0, if k ∈ e.1 ∧ u ∈ e.1 ∧ u < k then
              ((ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))) : F) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ e.1
          · simp only [hu, ↓reduceIte, Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ e.1 <;> by_cases hlt : u < k <;> simp [hk, hlt]
          · simp [hu]
        rw [hL, hR, Finset.sum_comm]
      rw [hswap, sub_self]
    -- Re-index Round-1 and Round-2 sums
    let W0 (i : Fin K) : F := ω (Sum.inl i) (0 : Fin 1)
    let Z0 (e : ↥H.edges) (idx : Fin (S.keyDim e)) : F := ω (Sum.inr e) idx
    have hXsum : (∑ i : ↥A, (S.toSecAggScheme.XSet A ω i bIdx : F)) =
        (∑ i ∈ A, W0 i) +
        ∑ i ∈ A, ∑ e : ↥H.edges,
          if i ∈ e.1 ∧ ¬ Disjoint e.1 B0 then Z0 e ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 := by
      have h1 : (∑ i : ↥A, (S.toSecAggScheme.XSet A ω i bIdx : F)) =
          ∑ i ∈ A, (W0 i + ∑ e : {e : ↥H.edges // i ∈ e.1},
            if ¬ Disjoint e.1.1 B0 then Z0 e.1 ((eqK e.1).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0) := by
        rw [← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun i _ => ?_
        have henc : (S.toSecAggScheme.XSet A ω i bIdx : F) =
            W0 i.1 + ∑ e : {e : ↥H.edges // i.1 ∈ e.1},
              if ¬ Disjoint e.1.1 (eqX bIdx).1 then Z0 e.1 ((eqK e.1).symm (Sum.inl (i.1, eqX bIdx))) else 0 := rfl
        rw [henc, hB0_eq]
      rw [h1, Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : (∑ e : ↥H.edges,
          if i ∈ e.1 ∧ ¬ Disjoint e.1 B0 then ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : ↥H.edges => i ∈ e.1),
            if ¬ Disjoint e.1 B0 then ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by by_cases h : i ∈ e.1 <;> simp [h]
      rw [hfilt]
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
      · intro e1 _ e2 _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hYsum : (∑ k ∈ B0.attach, (S.toSecAggScheme.YSet A U2 hA hsub ω ⟨k.1, hB0_sub k.2⟩ bIdx : F)) =
        ∑ i ∈ A, ∑ e : ↥H.edges,
          if i ∈ e.1 ∧ ¬ Disjoint e.1 B0 then Z0 e ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 := by
      have hB0A : B0 ⊆ A := hB0_sub.trans hsub
      have h1 : (∑ k ∈ B0.attach, (S.toSecAggScheme.YSet A U2 hA hsub ω ⟨k.1, hB0_sub k.2⟩ bIdx : F)) =
          (∑ k ∈ B0, ∑ e : ↥H.edges, if k ∈ e.1 then
            ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k then
              Z0 e ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0) +
          (∑ e : ↥H.edges, ∑ k ∈ B0.filter (fun k => k ∈ e.1),
            ((∑ v ∈ B0.filter (fun v => v ∈ e.1 ∧ k < v), Z0 e ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, k, v)))) -
             (∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k), Z0 e ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k)))))) := by
        have hstep : ∀ k : ↥B0,
            (S.toSecAggScheme.YSet A U2 hA hsub ω ⟨k.1, hB0_sub k.2⟩ bIdx : F) =
            (∑ e : ↥H.edges, if k.1 ∈ e.1 then
              ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k.1 then
                Z0 e ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0) +
            (∑ e : ↥H.edges, if k.1 ∈ e.1 then
              ((∑ v ∈ B0.filter (fun v => v ∈ e.1 ∧ k.1 < v), Z0 e ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, k.1, v)))) -
               (∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k.1), Z0 e ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k.1))))) else 0) := by
          intro k
          have henc : (S.toSecAggScheme.YSet A U2 hA hsub ω ⟨k.1, hB0_sub k.2⟩ bIdx : F) =
              if k.1 ∈ (eqX bIdx).1 ∧ (eqX bIdx).1 ⊆ A then
                (∑ e : {e : ↥H.edges // k.1 ∈ e.1},
                  ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 (eqX bIdx).1 = some k.1 then
                    Z0 e.1 ((eqK e.1).symm (Sum.inl (i, eqX bIdx))) else 0) +
                (∑ e : {e : ↥H.edges // k.1 ∈ e.1},
                  ((∑ v ∈ (eqX bIdx).1.filter (fun v => v ∈ e.1.1 ∧ k.1 < v),
                      Z0 e.1 ((eqK e.1).symm (Sum.inr (eqX bIdx, k.1, v)))) -
                   (∑ u ∈ (eqX bIdx).1.filter (fun u => u ∈ e.1.1 ∧ u < k.1),
                      Z0 e.1 ((eqK e.1).symm (Sum.inr (eqX bIdx, u, k.1))))))
              else 0 := rfl
          rw [henc, hB0_eq]
          have hcond : k.1 ∈ B0 ∧ B0 ⊆ A := ⟨k.2, hB0A⟩
          simp only [hcond, and_self, ↓reduceIte]
          congr 1
          · rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun (e : {e : ↥H.edges // k.1 ∈ e.1}) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          · rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun (e : {e : ↥H.edges // k.1 ∈ e.1}) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_attach B0 (fun k => ∑ e : ↥H.edges, if k ∈ e.1 then
            ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k then
              ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0)
        · rw [Finset.sum_attach B0 (fun k => ∑ e : ↥H.edges, if k ∈ e.1 then
            ((∑ v ∈ B0.filter (fun v => v ∈ e.1 ∧ k < v), ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, k, v)))) -
             (∑ u ∈ B0.filter (fun u => u ∈ e.1 ∧ u < k), ω (Sum.inr e) ((eqK e).symm (Sum.inr (⟨B0, hB0_mem⟩, u, k))))) else 0),
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_filter]
      rw [h1, Finset.sum_eq_zero (fun e _ => hpair_zero e), add_zero]
      -- Swap `k ∈ B0`, `e`, `i ∈ A`: for each `(i, e)` with `i ∈ e ∧ ¬ Disjoint e B0`,
      -- `assign e B0 = some k*` picks a UNIQUE `k* ∈ e ∩ B0`!
      rw [Finset.sum_comm]
      have hswap2 : (∑ e : ↥H.edges, ∑ k ∈ B0, if k ∈ e.1 then
          ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k then
            ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0) =
          ∑ i ∈ A, ∑ e : ↥H.edges,
            if i ∈ e.1 ∧ ¬ Disjoint e.1 B0 then ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 := by
        have hstep : ∀ e : ↥H.edges,
            (∑ k ∈ B0, if k ∈ e.1 then
              ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k then
                ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0) =
            ∑ i ∈ A, if i ∈ e.1 ∧ ¬ Disjoint e.1 B0 then
              ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 := by
          intro e
          have h1 : (∑ k ∈ B0, if k ∈ e.1 then
              ∑ i ∈ A, if i ∈ e.1 ∧ assign e.1 B0 = some k then
                ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 else 0) =
              ∑ k ∈ B0, ∑ i ∈ A, if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B0 = some k then
                ω (Sum.inr e) ((eqK e).symm (Sum.inl (i, ⟨B0, hB0_mem⟩))) else 0 :=
            Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ e.1 <;> simp [hk]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hnd : ¬ Disjoint e.1 B0
          · have hne : (e.1 ∩ B0).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnd
            let k0 := (e.1 ∩ B0).min' hne
            have hk0 := Finset.mem_inter.mp (Finset.min'_mem _ hne)
            rw [Finset.sum_eq_single k0]
            · simp [assign, hne, k0, hk0.1, hnd]
            · intro k _ hkne; simp [assign, hne, k0, Ne.symm hkne]
            · intro h; exact absurd hk0.2 h
          · have hne : ¬ (e.1 ∩ B0).Nonempty := fun h => hnd (Finset.not_disjoint_iff_nonempty_inter.mpr h)
            simp [assign, hne, hnd]
        rw [Finset.sum_congr rfl fun e _ => hstep e, Finset.sum_comm]
      exact hswap2
    change (∑ i : ↥A, (S.toSecAggScheme.XSet A ω i bIdx : F)) -
      (∑ k ∈ B0.attach, (S.toSecAggScheme.YSet A U2 hA hsub ω ⟨k.1, hB0_sub k.2⟩ bIdx : F)) = ∑ i ∈ A, W0 i
    rw [hXsum, hYsum]; ring
  -- 2. Security via `isSecure_of_keyShift`!
  have hsec : S.toSecAggScheme.IsSecure := by
    apply S.isSecure_of_keyShift
    intro A C hA hCT Δw hΔwC hΔwSum
    -- For every `(i, B)` with `i ∉ C`, connectivity gives an honest edge `e*(i, B) ∈ E_C` with `i ∈ e*` and `e* ∩ B ≠ ∅`!
    have hex_edge : ∀ (i : Fin K), i ∉ C → ∀ (B : ↥Bs),
        ∃ e : ↥H.edges, Disjoint e.1 C ∧ i ∈ e.1 ∧ ¬ Disjoint e.1 B.1 := by
      intro i hiC B
      have hB_card : B.1.card = U := (Finset.mem_powersetCard.mp B.2).2
      by_cases hiB : i ∈ B.1
      · by_cases hgt : 2 ≤ (B.1 \ C).card
        · let P : Finset (Fin K) := {i}
          let Q : Finset (Fin K) := (B.1 \ C).erase i
          have hiBC : i ∈ B.1 \ C := Finset.mem_sdiff.mpr ⟨hiB, hiC⟩
          have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiBC]; omega)
          have hdisj : Disjoint P Q := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
          have hPQ : P ∪ Q = B.1 \ C := Finset.insert_erase hiBC
          obtain ⟨e, he, hdC, hndP, _⟩ := hall C hCT B.1 (le_of_eq hB_card.symm) P Q ⟨i, Finset.mem_singleton_self i⟩ hQ_ne hdisj hPQ
          have hie : i ∈ e := by
            rcases Finset.not_disjoint_iff.mp hndP with ⟨x, hxe, hxP⟩
            rwa [Finset.mem_singleton.mp hxP] at hxe
          exact ⟨⟨e, he⟩, hdC, hie, by rw [Finset.not_disjoint_iff]; exact ⟨i, hie, hiB⟩⟩
        · -- `B \ C = {i}`: enlarge `B` by any `j ∉ B` (exists since `U < K`, and `j ∉ C` since `|C| ≤ T < U` and `B \ C = {i}` forces `C ⊆ B`!)
          have hB_lt : B.1.card < (Finset.univ : Finset (Fin K)).card := by simp [hB_card]; omega
          obtain ⟨j, _, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
          have hjC : j ∉ C := by
            intro hjC
            have h1 := Finset.card_sdiff_add_card_inter B.1 C
            have h2 : (B.1 ∩ C).card < C.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
                fun h => hjB (Finset.mem_inter.mp (h ▸ hjC)).1⟩)
            omega
          let B' := insert j B.1
          have hB'_card : U ≤ B'.card := by rw [Finset.card_insert_of_notMem hjB, hB_card]; omega
          have hiBC : i ∈ B' \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hiB, hiC⟩
          have hjBC : j ∈ B' \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self j B.1, hjC⟩
          have hji : j ≠ i := fun h => hjB (h ▸ hiB)
          let P : Finset (Fin K) := {i}
          let Q : Finset (Fin K) := (B' \ C).erase i
          have hQ_ne : Q.Nonempty := ⟨j, Finset.mem_erase.mpr ⟨hji, hjBC⟩⟩
          obtain ⟨e, he, hdC, hndP, _⟩ := hall C hCT B' hB'_card P Q ⟨i, Finset.mem_singleton_self i⟩ hQ_ne
            (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)) (Finset.insert_erase hiBC)
          have hie : i ∈ e := by
            rcases Finset.not_disjoint_iff.mp hndP with ⟨x, hxe, hxP⟩
            rwa [Finset.mem_singleton.mp hxP] at hxe
          exact ⟨⟨e, he⟩, hdC, hie, by rw [Finset.not_disjoint_iff]; exact ⟨i, hie, hiB⟩⟩
      · -- `i ∉ B`: apply connectivity to `B' = insert i B` with `P = {i}`, `Q = B \ C`!
        let B' := insert i B.1
        have hB'_card : U ≤ B'.card := by rw [Finset.card_insert_of_notMem hiB, hB_card]; omega
        have hBC_ne : (B.1 \ C).Nonempty := Finset.card_pos.mp (by
          have h1 := Finset.card_sdiff_add_card_inter B.1 C
          have h2 : (B.1 ∩ C).card ≤ C.card := Finset.card_le_card Finset.inter_subset_right
          omega)
        have hdisj : Disjoint ({i} : Finset (Fin K)) (B.1 \ C) :=
          Finset.disjoint_singleton_left.mpr fun h => hiB (Finset.mem_sdiff.mp h).1
        have hPQ : {i} ∪ (B.1 \ C) = B' \ C := by
          ext x; simp only [B', Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro (rfl | ⟨hxB, hxC⟩)
            · exact ⟨Or.inl rfl, hiC⟩
            · exact ⟨Or.inr hxB, hxC⟩
          · rintro ⟨rfl | hxB, hxC⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxB, hxC⟩
        obtain ⟨e, he, hdC, hndP, hndQ⟩ := hall C hCT B' hB'_card {i} (B.1 \ C)
          ⟨i, Finset.mem_singleton_self i⟩ hBC_ne hdisj hPQ
        have hie : i ∈ e := by
          rcases Finset.not_disjoint_iff.mp hndP with ⟨x, hxe, hxP⟩
          rwa [Finset.mem_singleton.mp hxP] at hxe
        have hndB : ¬ Disjoint e B.1 := fun h => hndQ (h.mono_right Finset.sdiff_subset)
        exact ⟨⟨e, he⟩, hdC, hie, hndB⟩
    -- Choose one honest edge `eStar i hiC B` for each honest `i` and `B ∈ Bs`
    choose eStar heStarC heStarI heStarB using hex_edge
    -- Define `Δz1 e (i, B) := -Δw i 0` if `i ∉ C ∧ e = eStar i _ B`, else `0`
    let Δz1 (e : ↥H.edges) (i : Fin K) (B : ↥Bs) : F :=
      if hiC : i ∉ C then if e = eStar i hiC B then -Δw i 0 else 0 else 0
    -- For each `B ∈ Bs` with `B ⊆ A`, the induced Round-2 totals on `B \ C` sum to `-∑_{i ∈ A \ C} Δw i 0 = 0`!
    -- Apply `connected_zero_sum_flow` on `G_C[B \ C]` to get `Δz2 B` canceling the totals!
    let tot (B : ↥Bs) (k : Fin K) : F :=
      ∑ e : {e : ↥H.edges // k ∈ e.1},
        ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 B.1 = some k then Δz1 e.1 i B else 0
    have htot_zero_C : ∀ (B : ↥Bs) (k : Fin K), k ∈ C → tot B k = 0 := by
      intro B k hkC
      refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · dsimp [Δz1]; by_cases hiC : i ∉ C
        · simp only [hiC]
          by_cases heq : e.1 = eStar i hiC B
          · have hke : k ∈ (eStar i hiC B).1 := heq ▸ e.2
            exact absurd hkC (Finset.disjoint_left.mp (heStarC i hiC B) hke)
          · simp [heq]
        · simp [hiC]
      · rfl
    have htot_sum : ∀ (B : ↥Bs), B.1 ⊆ A → ∑ k ∈ B.1 \ C, (-tot B k) = 0 := by
      intro B hBA
      have h1 : (∑ k ∈ B.1 \ C, tot B k) = ∑ k ∈ B.1, tot B k := by
        have hsplit : (∑ k ∈ B.1 \ C, tot B k) + (∑ k ∈ B.1 ∩ C, tot B k) = ∑ k ∈ B.1, tot B k := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
              Finset.sdiff_union_inter]
        have hzero : (∑ k ∈ B.1 ∩ C, tot B k) = 0 :=
          Finset.sum_eq_zero fun k hk => htot_zero_C B k (Finset.mem_inter.mp hk).2
        rw [hzero, add_zero] at hsplit; exact hsplit
      have h2 : (∑ k ∈ B.1, tot B k) = ∑ i ∈ A \ C, (-Δw i 0) := by
        -- Each honest `i ∈ A \ C` contributes `Δz1 (eStar i _ B) i B = -Δw i 0` to the unique `k* = min(eStar ∩ B) ∈ B`!
        have hswap : (∑ k ∈ B.1, tot B k) =
            ∑ i ∈ A, ∑ e : ↥H.edges, ∑ k ∈ B.1,
              if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0 := by
          have hstep : ∀ k ∈ B.1, tot B k =
              ∑ e : ↥H.edges, ∑ i ∈ A,
                if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0 := by
            intro k _
            dsimp [tot]
            have hfilt : (∑ e : ↥H.edges, ∑ i ∈ A,
                if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0) =
                ∑ e ∈ (Finset.univ : Finset ↥H.edges).filter (fun e : ↥H.edges => k ∈ e.1), ∑ i ∈ A,
                  if i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases hk : k ∈ e.1 <;> simp [hk]
            change (∑ e : {e : ↥H.edges // k ∈ e.1}, _) = ∑ e : ↥H.edges, _
            rw [hfilt]
            refine Finset.sum_bij (fun (e : {e : ↥H.edges // k ∈ e.1}) _ => e.1)
              (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
              (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
          have hcomm2 : (∑ e : ↥H.edges, ∑ k ∈ B.1, ∑ i ∈ A,
              if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0) =
              ∑ e : ↥H.edges, ∑ i ∈ A, ∑ k ∈ B.1,
                if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [hcomm2, Finset.sum_comm]
        rw [hswap]
        have hsplitA : (∑ i ∈ A \ C, ∑ e : ↥H.edges, ∑ k ∈ B.1,
              if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0) +
            (∑ i ∈ A ∩ C, ∑ e : ↥H.edges, ∑ k ∈ B.1,
              if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0) =
            ∑ i ∈ A, ∑ e : ↥H.edges, ∑ k ∈ B.1,
              if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0 := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2),
              Finset.sdiff_union_inter]
        rw [← hsplitA]
        have hC0 : (∑ i ∈ A ∩ C, ∑ e : ↥H.edges, ∑ k ∈ B.1,
            if k ∈ e.1 ∧ i ∈ e.1 ∧ assign e.1 B.1 = some k then Δz1 e i B else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun k _ => ?_
          have hiC : i ∈ C := (Finset.mem_inter.mp hi).2
          split_ifs <;> simp [Δz1, hiC]
        rw [hC0, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
        rw [Finset.sum_eq_single (eStar i hiC B)]
        · have hne : ((eStar i hiC B).1 ∩ B.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp (heStarB i hiC B)
          let k0 := ((eStar i hiC B).1 ∩ B.1).min' hne
          have hk0_mem : k0 ∈ (eStar i hiC B).1 ∩ B.1 := Finset.min'_mem _ hne
          rw [Finset.sum_eq_single k0]
          · simp [assign, hne, k0, (Finset.mem_inter.mp hk0_mem).1, heStarI i hiC B, Δz1, hiC]
          · intro k _ hkne
            simp [assign, hne, k0, Ne.symm hkne]
          · intro h; exact absurd (Finset.mem_inter.mp hk0_mem).2 h
        · intro e _ hne
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs <;> simp [Δz1, hiC, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_neg_distrib, h1, h2, Finset.sum_neg_distrib, hΔwSum 0, neg_zero, neg_zero]
    -- Choose `flow B` for every `B ∈ Bs` with `B ⊆ A`
    have hflow_ex : ∀ B : ↥Bs, ∃ f : ↥H.edges → Fin K → Fin K → F,
        (∀ e u v, ¬ Disjoint e.1 C → f e u v = 0) ∧
        (∀ e u v, ¬ (u ∈ e.1 ∧ v ∈ e.1) → f e u v = 0) ∧
        (B.1 ⊆ A → ∀ k ∈ B.1,
          (∑ e : ↥H.edges,
            ((∑ v ∈ B.1.filter (fun v => v ∈ e.1 ∧ k < v), f e k v) -
             (∑ u ∈ B.1.filter (fun u => u ∈ e.1 ∧ u < k), f e u k))) = -tot B k) := by
      intro B
      by_cases hBA : B.1 ⊆ A
      · have hB_card : B.1.card = U := (Finset.mem_powersetCard.mp B.2).2
        obtain ⟨f, hfC, hfS, hfDiv⟩ := connected_zero_sum_flow H C (B.1 \ C)
          (hall C hCT B.1 (le_of_eq hB_card.symm)) (fun k => -tot B k) (htot_sum B hBA)
        refine ⟨f, hfC, fun e u v hnot => hfS e u v (fun h => hnot ⟨h.2.2.1, h.2.2.2.1⟩), fun _ k hkB => ?_⟩
        by_cases hkC : k ∈ C
        · rw [htot_zero_C B k hkC, neg_zero]
          refine Finset.sum_eq_zero fun e _ => ?_
          have h1 : (∑ v ∈ B.1.filter (fun v => v ∈ e.1 ∧ k < v), f e k v) = 0 :=
            Finset.sum_eq_zero fun v _ => hfS e k v (fun h => (Finset.mem_sdiff.mp h.1).2 hkC)
          have h2 : (∑ u ∈ B.1.filter (fun u => u ∈ e.1 ∧ u < k), f e u k) = 0 :=
            Finset.sum_eq_zero fun u _ => hfS e u k (fun h => (Finset.mem_sdiff.mp h.2.1).2 hkC)
          rw [h1, h2, sub_self]
        · have hkBC : k ∈ B.1 \ C := Finset.mem_sdiff.mpr ⟨hkB, hkC⟩
          have heq : (∑ e : ↥H.edges,
              ((∑ v ∈ B.1.filter (fun v => v ∈ e.1 ∧ k < v), f e k v) -
               (∑ u ∈ B.1.filter (fun u => u ∈ e.1 ∧ u < k), f e u k))) =
              ∑ e : ↥H.edges,
                ((∑ v ∈ (B.1 \ C).filter (fun v => v ∈ e.1 ∧ k < v), f e k v) -
                 (∑ u ∈ (B.1 \ C).filter (fun u => u ∈ e.1 ∧ u < k), f e u k)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            congr 1
            · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)]
              intro v hv hnot
              refine hfS e k v fun h => hnot (Finset.mem_filter.mpr ⟨h.2.1, (Finset.mem_filter.mp hv).2⟩)
            · rw [← Finset.sum_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)]
              intro u hu hnot
              refine hfS e u k fun h => hnot (Finset.mem_filter.mpr ⟨h.1, (Finset.mem_filter.mp hu).2⟩)
          rw [heq, hfDiv k hkBC]
      · exact ⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => absurd h hBA⟩
    choose flow hflowC hflowE hflowDiv using hflow_ex
    -- Assemble `Δz`!
    refine ⟨fun e idx => match eqK e idx with
      | Sum.inl (i, B) => Δz1 e i B
      | Sum.inr (B, u, v) => flow B e u v, ?_, ?_, ?_⟩
    · intro e hnd; funext idx; dsimp only
      cases eqK e idx with
      | inl p =>
        dsimp [Δz1]; by_cases hiC : p.1 ∉ C
        · simp only [hiC]
          by_cases heq : e = eStar p.1 hiC p.2
          · subst heq; exact absurd (heStarC p.1 hiC p.2) hnd
          · simp [heq]
        · simp [hiC]
      | inr p => exact hflowC p.1 e p.2.1 p.2.2 hnd
    · intro i; funext idx; dsimp only [S, Pi.zero_apply]
      set B := eqX idx
      by_cases hiC : i ∈ C
      · have hwi : Δw i 0 = 0 := congrFun (hΔwC i hiC) 0
        rw [hwi, zero_add]
        refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hnd : ¬ Disjoint e.1.1 B.1
        · simp only [hnd, Equiv.apply_symm_apply, Δz1, hiC, not_true_eq_false, ↓reduceDIte, ite_self]
        · simp [hnd]
      · rw [Finset.sum_eq_single ⟨eStar i hiC B, heStarI i hiC B⟩]
        · simp only [heStarB i hiC B, ↓reduceIte, Equiv.apply_symm_apply, Δz1, hiC, not_false_eq_true, ↓reduceDIte]
          ring
        · intro e _ hne
          by_cases hnd : ¬ Disjoint e.1.1 B.1
          · have hne1 : e.1 ≠ eStar i hiC B := fun h => hne (Subtype.ext h)
            simp only [hnd, ↓reduceIte, Equiv.apply_symm_apply, Δz1, hiC, not_false_eq_true, ↓reduceDIte, hne1]
          · simp [hnd]
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro k hkA; funext idx; dsimp only [S, Pi.zero_apply]
      set B := eqX idx
      split_ifs with hkB
      · simp only [Equiv.apply_symm_apply]
        have h1 : (∑ e : {e : ↥H.edges // k ∈ e.1},
            ∑ i ∈ A, if i ∈ e.1.1 ∧ assign e.1.1 B.1 = some k then Δz1 e.1 i B else 0) = tot B k := rfl
        have h2 : (∑ e : {e : ↥H.edges // k ∈ e.1},
            ((∑ v ∈ B.1.filter (fun v => v ∈ e.1.1 ∧ k < v), flow B e.1 k v) -
             (∑ u ∈ B.1.filter (fun u => u ∈ e.1.1 ∧ u < k), flow B e.1 u k))) = -tot B k := by
          have hsimp : (∑ e : {e : ↥H.edges // k ∈ e.1},
              ((∑ v ∈ B.1.filter (fun v => v ∈ e.1.1 ∧ k < v), flow B e.1 k v) -
               (∑ u ∈ B.1.filter (fun u => u ∈ e.1.1 ∧ u < k), flow B e.1 u k))) =
              ∑ e : ↥H.edges,
                ((∑ v ∈ B.1.filter (fun v => v ∈ e.1 ∧ k < v), flow B e k v) -
                 (∑ u ∈ B.1.filter (fun u => u ∈ e.1 ∧ u < k), flow B e u k)) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun e : ↥H.edges => k ∈ e.1)))]
            · refine Finset.sum_bij (fun e _ => e.1) (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
                (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ => rfl)
            · intro e _ hnot
              have hke : k ∉ e.1 := fun hk => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
              have h1 : (∑ v ∈ B.1.filter (fun v => v ∈ e.1 ∧ k < v), flow B e k v) = 0 :=
                Finset.sum_eq_zero fun v _ => hflowE B e k v (fun h => hke h.1)
              have h2 : (∑ u ∈ B.1.filter (fun u => u ∈ e.1 ∧ u < k), flow B e u k) = 0 :=
                Finset.sum_eq_zero fun u _ => hflowE B e u k (fun h => hke h.2)
              rw [h1, h2, sub_self]
          rw [hsimp, hflowDiv B hkB.2 k hkB.1]
        rw [h1, h2, add_neg_cancel]
      · rfl
  refine ⟨(Fintype.card ↥Bs, Fintype.card ↥Bs, fun e => Fintype.card (KIdx e)), S.toSecAggScheme, ?_⟩
  exact S.achievesRates_of_valid ⟨hdec, hsec⟩ (fun _ => by simp [S]) (fun _ _ _ _ => by simp [S]) (fun _ => by simp [S])

/-- **Theorem 4, Part 1 (`thm:feasibility-corner`)**: Exact vertex-connectivity feasibility characterization. -/
theorem thm_feasibility_iff {K U T : ℕ} (H : Hypergraph K) (hTU : T < U) (hUK : U < K) :
    (AchievableJoint H U T).Nonempty ↔
    ∀ C : Finset (Fin K), C.card = T → H.VertexConnectivityGe C (min (K - U + 1) (K - T - 1)) := by
  constructor
  · rintro ⟨⟨R1, R2, Re⟩, sch, hach⟩ C hC
    rw [H.vertexConnectivityGe_iff_active_connected hTU hUK C hC]
    exact fun A hA => thm_feasibility_necessity sch hach.1 C (le_of_eq hC) A hA
  · intro hκ
    exact thm_feasibility_sufficiency (ZMod 2) hTU hUK hκ

/-! ### 5. Theorem 4, Part 2: Optimal-Corner Rigidity and Complete-Graph Necessity -/

/-- Subadditivity of any normalized polymatroid `f(J) ≤ ∑ j ∈ J, f({j})`. -/
lemma IsPolymatroid.le_sum_singletons {m : ℕ} {f : Finset (Fin m) → ℝ}
    (hf : IsPolymatroid m f) (J : Finset (Fin m)) :
    f J ≤ ∑ j ∈ J, f {j} := by
  induction J using Finset.induction_on with
  | empty => simp [hf.1]
  | @insert a s ha ih =>
    have hsub := hf.2.2 {a} s
    have hinter : {a} ∩ s = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr ha)
    rw [Finset.singleton_union, hinter, hf.1, add_zero] at hsub
    rw [Finset.sum_insert ha]
    linarith

set_option maxHeartbeats 1200000 in
/-- Core submodular inequality for Theorem 4 Part 2: for any scheme achieving `(R1, R2)` on a
    hypergraph with `max |e| ≤ K - U + 1`, for every `C` (`|C| ≤ T`) and `i ∉ C`,
    `1 ≤ |{e ∈ E_{i,C} : |e| ≤ K - U}| * (R1 - 1) + |{e ∈ E_{i,C} : |e| = K - U + 1}| * (R1 - 1 + R2)`. -/
theorem thm_optimal_corner_core_bound {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hmax : ∀ e ∈ H.edges, e.card ≤ K - U + 1)
    (sch : SecAggScheme H U T) {R1 R2 : ℝ} {Re : ↥H.edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re)
    (C : Finset (Fin K)) (hCT : C.card ≤ T) (i : Fin K) (hiC : i ∉ C) :
    1 ≤ ((((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card ≤ K - U)).card : ℝ)) * (R1 - 1) +
        ((((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card = K - U + 1)).card : ℝ)) * (R1 - 1 + R2) := by
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  have hLpos : (0 : ℝ) < (sch.L : ℝ) := Nat.cast_pos.mpr sch.hL
  have hLqpos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  let Eic := (Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1)
  let eqv : ↥Eic ≃ Fin Eic.card := Fintype.equivFinOfCardEq (Fintype.card_coe Eic)
  let f : Finset (Fin Eic.card) → ℝ := fun J =>
    H2Cond sch.dist (sch.X i) (fun ω =>
      (sch.W i ω, sch.D C ω,
        restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) Jᶜ ω))
  have hf_poly : IsPolymatroid Eic.card f := sch.H2Cond_complement_isPolymatroid C i
  -- `L log2 q ≤ f(univ) ≤ R1 L log2 q`
  have hf_univ_le : f Finset.univ ≤ R1 * ((sch.L : ℝ) * log2 sch.q) := by
    have h1 : f Finset.univ ≤ H2 sch.dist (sch.X i) := H2Cond_le sch.dist (sch.X i) _
    have h2 := hach.2.1 i
    unfold Hq at h2
    rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at h2
    linarith
  have hWZ : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω)) = (sch.L : ℝ) * log2 sch.q := by
    have h1 := sch.HqCond_Sigma_D C {i} (Finset.singleton_nonempty i) (Finset.disjoint_singleton_left.mpr hiC)
    unfold HqCond at h1
    have hWiD : H2Cond sch.dist (sch.W i) (sch.D C) = (sch.L : ℝ) * log2 sch.q := by
      have hsig : sch.Sigma {i} = sch.W i := by funext ω l; simp [SecAggScheme.Sigma]
      rw [hsig] at h1; exact (div_eq_iff (ne_of_gt hqpos)).mp h1
    let dzIdx : Finset (PrimIdx H) := SecAggScheme.DIdx H C ∪
      ((Finset.univ : Finset ↥H.edges).filter (fun e => i ∈ e.1)).image Sum.inr
    have hsep : ({Sum.inl i} : Finset (PrimIdx H)) ∩ dzIdx ⊆ ∅ := by
      intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      rw [Finset.mem_singleton.mp h1] at h2
      rcases Finset.mem_union.mp h2 with hD | hZ
      · rcases Finset.mem_union.mp hD with hC | hE
        · rcases Finset.mem_image.mp hC with ⟨k, hk, heq⟩; injection heq with hki; exact absurd (hki ▸ hk) hiC
        · rcases Finset.mem_image.mp hE with ⟨_, _, heq⟩; cases heq
      · rcases Finset.mem_image.mp hZ with ⟨_, _, heq⟩; cases heq
    have hind := I2Cond_piDist_eq_zero sch.primDist {Sum.inl i} dzIdx ∅ hsep
      (fun p => p ⟨Sum.inl i, Finset.mem_singleton_self _⟩)
      (fun p => ((fun k : ↥C => p ⟨Sum.inl k.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩))⟩,
                  fun e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C} => p ⟨Sum.inr e.1, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩, rfl⟩))⟩),
                 fun e : {e : ↥H.edges // i ∈ e.1} => p ⟨Sum.inr e.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)⟩))
    have hind' : I2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω))
        (restrictTuple (fun idx (ω : sch.Omega) => ω idx) (∅ : Finset (PrimIdx H))) = 0 := hind
    rw [I2Cond_eq_sub] at hind'
    have hEmpty1 : H2Cond sch.dist (sch.W i) (restrictTuple (fun idx (ω : sch.Omega) => ω idx) (∅ : Finset (PrimIdx H))) = H2 sch.dist (sch.W i) := by
      let emp (ω : sch.Omega) := restrictTuple (fun idx (ω : sch.Omega) => ω idx) (∅ : Finset (PrimIdx H)) ω
      unfold H2Cond
      have h1 : H2 sch.dist (fun ω => (sch.W i ω, emp ω)) = H2 sch.dist (sch.W i) := by
        apply le_antisymm
        · let mkPair : (Fin sch.L → sch.F) → (Fin sch.L → sch.F) × (∀ x : ↥(∅ : Finset (PrimIdx H)), sch.PrimCoord x.1) :=
            fun w => (w, fun x => absurd x.2 (Finset.notMem_empty _))
          have hc : mkPair ∘ sch.W i = fun ω => (sch.W i ω, emp ω) := by
            funext ω; exact Prod.ext rfl (funext fun x => absurd x.2 (Finset.notMem_empty _))
          rw [← hc]; exact H2_comp_le sch.dist (sch.W i) mkPair
        · exact H2_comp_le sch.dist (fun ω => (sch.W i ω, emp ω)) Prod.fst
      have h2 : H2 sch.dist emp = 0 := by
        have hge := H2_nonneg sch.dist emp
        let fromUnit : Unit → (∀ x : ↥(∅ : Finset (PrimIdx H)), sch.PrimCoord x.1) :=
          fun _ x => absurd x.2 (Finset.notMem_empty _)
        have hc : fromUnit ∘ (fun _ : sch.Omega => ()) = emp := by
          funext ω x; exact absurd x.2 (Finset.notMem_empty _)
        have hle := H2_comp_le sch.dist (fun _ : sch.Omega => ()) fromUnit
        rw [hc] at hle
        have h0 : H2 sch.dist (fun _ : sch.Omega => ()) = 0 := by
          have hle0 := H2_le_log2_card sch.dist (fun _ : sch.Omega => ())
          have hge0 := H2_nonneg sch.dist (fun _ : sch.Omega => ())
          simp [log2] at hle0; linarith
        linarith
      linarith
    have hEmpty2 : H2Cond sch.dist (sch.W i) (fun ω => ((sch.D C ω, sch.ZUser i ω), restrictTuple (fun idx (ω : sch.Omega) => ω idx) (∅ : Finset (PrimIdx H)) ω)) =
        H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω)) := by
      let emp (ω : sch.Omega) := restrictTuple (fun idx (ω : sch.Omega) => ω idx) (∅ : Finset (PrimIdx H)) ω
      let dz (ω : sch.Omega) := (sch.D C ω, sch.ZUser i ω)
      apply le_antisymm
      · exact H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (dz ω, emp ω)) Prod.fst
      · let addEmp : (((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
            (∀ e : {e : ↥H.edges // i ∈ e.1}, sch.KeyType e.1)) →
            ((((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
              (∀ e : {e : ↥H.edges // i ∈ e.1}, sch.KeyType e.1)) ×
             (∀ x : ↥(∅ : Finset (PrimIdx H)), sch.PrimCoord x.1)) :=
          fun p => (p, fun x => absurd x.2 (Finset.notMem_empty _))
        have hc : addEmp ∘ dz = fun ω => (dz ω, emp ω) := by
          funext ω; exact Prod.ext rfl (funext fun x => absurd x.2 (Finset.notMem_empty _))
        rw [← hc]; exact H2Cond_comp_right_le sch.dist (sch.W i) dz addEmp
    have hWi_eq : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q := by
      have hle := H2Cond_le sch.dist (sch.W i) (sch.D C)
      have hge := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω)) Prod.fst
      have hcfst : Prod.fst ∘ (fun ω => (sch.D C ω, sch.ZUser i ω)) = sch.D C := rfl
      rw [hcfst] at hge
      linarith [hEmpty1, hEmpty2, hind', hWiD]
    linarith [hEmpty1, hEmpty2, hind', hWi_eq]
  have hf_univ_ge : (sch.L : ℝ) * log2 sch.q ≤ f Finset.univ := by
    have hpriv := (sch.lem_prelim_round1_privacy hach.1 hTU hUK C hCT).1
    unfold IqCond at hpriv
    have hpriv2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hiHC : i ∈ Hypergraph.honestUsers C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩
    have hWX_ind : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.W i) (sch.X i) (sch.D C)
      have h1 : I2Cond sch.dist (sch.W i) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.X i) (sch.D C) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
        have hle := H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω))
          (fun p => (p.1 ⟨i, hiHC⟩, p.2))
        have hcomp : ((fun p => (p.1 ⟨i, hiHC⟩, p.2)) ∘ fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω)) =
            fun ω => (sch.W i ω, sch.D C ω) := rfl
        rw [hcomp] at hle; linarith
      have h2 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.X i) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have hle := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => (sch.XAll ω, sch.D C ω)) (fun p => (p.1 i, p.2))
        have hcomp : ((fun p => (p.1 i, p.2)) ∘ fun ω => (sch.XAll ω, sch.D C ω)) =
            fun ω => (sch.X i ω, sch.D C ω) := rfl
        rw [hcomp] at hle; linarith
      linarith
    have hdet := sch.lem_prelim_individual_det hach.1.1 hUK i
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.ZUser i ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    have hX_ge : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist (sch.X i) (sch.D C) := by
      have h1 : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, sch.ZUser i ω)) ≤
          H2Cond sch.dist (sch.X i) (sch.D C) :=
        H2Cond_comp_right_le sch.dist (sch.X i) (fun ω => (sch.D C ω, sch.ZUser i ω)) Prod.fst
      have hc := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, sch.ZUser i ω))
      have hleW : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω)) ≤
          H2Cond sch.dist (fun ω => (sch.W i ω, sch.X i ω)) (fun ω => (sch.D C ω, sch.ZUser i ω)) :=
        H2Cond_comp_left_le sch.dist (fun ω => (sch.W i ω, sch.X i ω)) Prod.fst _
      have hdet3 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, sch.ZUser i ω))) = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, sch.ZUser i ω)))
        have hle := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, sch.ZUser i ω)))
          (fun p => (p.1, p.2.2))
        have hcomp : ((fun p => (p.1, p.2.2)) ∘ fun ω => (sch.X i ω, (sch.D C ω, sch.ZUser i ω))) =
            fun ω => (sch.X i ω, sch.ZUser i ω) := rfl
        rw [hcomp] at hle
        linarith
      linarith
    have hf_eq : f Finset.univ = H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) := by
      dsimp only [f]; rw [Finset.compl_univ]
      apply le_antisymm
      · exact H2Cond_comp_right_le sch.dist (sch.X i)
          (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) ∅ ω))
          (fun p => (p.1, p.2.1))
      · let addEmpty : ((Fin sch.L → sch.F) × ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1))) →
            ((Fin sch.L → sch.F) × ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)) ×
             (∀ j : ↥(∅ : Finset (Fin Eic.card)), sch.KeyType (eqv.symm j.1).1)) :=
          fun p => (p.1, p.2, fun x => absurd x.2 (Finset.notMem_empty _))
        have hcomp : addEmpty ∘ (fun ω => (sch.W i ω, sch.D C ω)) =
            (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun (j : Fin Eic.card) ω => sch.Z (eqv.symm j).1 ω) ∅ ω)) := by
          funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun x => absurd x.2 (Finset.notMem_empty _)))
        rw [← hcomp]
        exact H2Cond_comp_right_le sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω)) addEmpty
    rw [I2Cond_comm, I2Cond_eq_sub] at hWX_ind
    linarith
  -- Now bound each singleton `f({j})` using Drop-i (if `|e| ≤ K - U`) or Keep-i (if `|e| = K - U + 1`)!
  have hsing : ∀ j : Fin Eic.card,
      f {j} ≤ (if (eqv.symm j).1.1.card ≤ K - U then (R1 - 1) else (R1 - 1 + R2)) * ((sch.L : ℝ) * log2 sch.q) := by
    intro j
    set e := (eqv.symm j).1
    have heEic : e ∈ Eic := (eqv.symm j).2
    have heDisj : Disjoint e.1 C := (Finset.mem_filter.mp heEic).2.1
    have hie : i ∈ e.1 := (Finset.mem_filter.mp heEic).2.2
    have hcard_le : e.1.card ≤ K - U + 1 := hmax e.1 e.2
    -- Note that `H(W_i | D_C, Z_{Eic \ {e}}) = L log2 q` and `H(X_i | D_C, Z_{Eic \ {e}}) ≤ R1 L log2 q`,
    -- while `f({j}) = H(X_i | W_i, D_C, Z_{Eic \ {e}}) = H(X_i | D_C, Z_{Eic \ {e}}) + H(W_i | X_i, D_C, Z_{Eic \ {e}}) - L log2 q`.
    have hchain : f {j} ≤ (R1 - 1) * ((sch.L : ℝ) * log2 sch.q) +
        H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) := by
      let Zrest (ω : sch.Omega) := restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω
      have hc1 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, Zrest ω))
      have hc2 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) (fun ω => (sch.D C ω, Zrest ω))
      have hswap : H2Cond sch.dist (fun ω => (sch.W i ω, sch.X i ω)) (fun ω => (sch.D C ω, Zrest ω)) =
          H2Cond sch.dist (fun ω => (sch.X i ω, sch.W i ω)) (fun ω => (sch.D C ω, Zrest ω)) :=
        le_antisymm
          (H2Cond_comp_left_le sch.dist (fun ω => (sch.X i ω, sch.W i ω)) Prod.swap (fun ω => (sch.D C ω, Zrest ω)))
          (H2Cond_comp_left_le sch.dist (fun ω => (sch.W i ω, sch.X i ω)) Prod.swap (fun ω => (sch.D C ω, Zrest ω)))
      have hre1 : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, (sch.D C ω, Zrest ω))) = f {j} := rfl
      have hre2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, Zrest ω))) =
          H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, Zrest ω)) := rfl
      have hXle : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, Zrest ω)) ≤ R1 * ((sch.L : ℝ) * log2 sch.q) := by
        have h1 := H2Cond_le sch.dist (sch.X i) (fun ω => (sch.D C ω, Zrest ω))
        have h2 := hach.2.1 i; unfold Hq at h2
        rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at h2; linarith
      -- `H(W_i | D_C, Zrest) = L log2 q` since `W_i` is independent of `(D_C, Zrest)`
      have hW_ge : (sch.L : ℝ) * log2 sch.q ≤ H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, Zrest ω)) := by
        -- `Zrest` is a function of `ZUser i`!
        let toZrest : ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
            (∀ e' : {e' : ↥H.edges // i ∈ e'.1}, sch.KeyType e'.1) →
            (((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
             (∀ j' : ↥(({j} : Finset (Fin Eic.card))ᶜ), sch.KeyType (eqv.symm j'.1).1)) :=
          fun p => (p.1, fun j' => p.2 ⟨(eqv.symm j'.1).1, (Finset.mem_filter.mp (eqv.symm j'.1).2).2.2⟩)
        have hle := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.D C ω, sch.ZUser i ω)) toZrest
        have hct : toZrest ∘ (fun ω => (sch.D C ω, sch.ZUser i ω)) = fun ω => (sch.D C ω, Zrest ω) := rfl
        rw [hct] at hle
        linarith [hWZ]
      linarith
    by_cases hleKU : e.1.card ≤ K - U
    · simp only [hleKU, ↓reduceIte]
      -- Pick `B ⊆ [K] \ e` of size `U` containing `C` (possible since `C ⊆ [K] \ e` and `|[K] \ e| = K - |e| ≥ U`)
      have hCsub : C ⊆ Finset.univ \ e.1 := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, heDisj.symm⟩
      have hcard_avail : U ≤ (Finset.univ \ e.1).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      have hrem : U - C.card ≤ ((Finset.univ \ e.1) \ C).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCsub]; omega
      rcases Finset.exists_subset_card_eq hrem with ⟨S, hSsub, hScard⟩
      let B := C ∪ S
      have hdisjCS : Disjoint C S := Finset.disjoint_sdiff.mono_right hSsub
      have hBcard : B.card = U := by rw [Finset.card_union_of_disjoint hdisjCS, hScard]; omega
      have hCB : C ⊆ B := Finset.subset_union_left
      have heDisjB : Disjoint e.1 B := by
        rw [Finset.disjoint_union_right]
        refine ⟨heDisj, Finset.disjoint_left.mpr fun x hxe hxS => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hSsub hxS)).1).2 hxe⟩
      have hiB : i ∉ B := Finset.disjoint_left.mp heDisjB hie
      have hdrop := sch.drop_i_determinacy_le hach.1.1 C i hiC B hBcard hCB hiB
      unfold HqCond at hdrop
      have hdrop2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun e' ω => sch.Z e' ω)
            ((Finset.univ : Finset ↥H.edges).filter (fun e' => Disjoint e'.1 C ∧ i ∈ e'.1 ∧ ¬ Disjoint e'.1 (B \ C))) ω)) = 0 :=
        (div_eq_zero_iff.mp hdrop).resolve_right (ne_of_gt hqpos)
      -- `M_{i, C, B \ C}` is a subset of `Eic \ {e}` because `Disjoint e B`!
      let Mset := (Finset.univ : Finset ↥H.edges).filter (fun e' => Disjoint e'.1 C ∧ i ∈ e'.1 ∧ ¬ Disjoint e'.1 (B \ C))
      let projM : ((sch.XType i) ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
          (∀ j' : ↥(({j} : Finset (Fin Eic.card))ᶜ), sch.KeyType (eqv.symm j'.1).1)) →
          ((sch.XType i) ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
          (∀ e' : ↥Mset, sch.KeyType e'.1)) :=
        fun p => (p.1, p.2.1, fun e' =>
          have he'Eic : e'.1 ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e'.2).2.1, (Finset.mem_filter.mp e'.2).2.2.1⟩
          have hne : eqv ⟨e'.1, he'Eic⟩ ≠ j := by
            intro h
            have heq : e'.1 = e := congrArg Subtype.val (eqv.symm_apply_eq.mpr h.symm).symm
            have hnd : ¬ Disjoint e.1 (B \ C) := heq ▸ (Finset.mem_filter.mp e'.2).2.2.2
            exact hnd (heDisjB.mono_right Finset.sdiff_subset)
          cast (congrArg (fun x : ↥Eic => sch.KeyType x.1) (eqv.symm_apply_apply ⟨e'.1, he'Eic⟩))
            (p.2.2 ⟨eqv ⟨e'.1, he'Eic⟩, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne)⟩))
      have hle := H2Cond_comp_right_le sch.dist (sch.W i)
        (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) projM
      have hcompM : (projM ∘ fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) =
          (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) Mset ω)) := by
        funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun e' => ?_))
        dsimp only [Function.comp_apply, projM, restrictTuple]
        generalize_proofs h1 h2
        exact (cast_eq_iff_heq).mpr (congr_arg_heq (fun x : ↥Eic => sch.Z x.1 ω) (eqv.symm_apply_apply ⟨e'.1, h1⟩))
      rw [hcompM] at hle
      have h0 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω))
        linarith
      linarith
    · simp only [hleKU, ↓reduceIte]
      have hcard_eq : e.1.card = K - U + 1 := by omega
      -- Set `A := [K] \ (e \ {i})`: `|A| = K - (K - U) = U` and `insert i C ⊆ A` and `e ∩ A = {i}`!
      let A := Finset.univ \ (e.1.erase i)
      have hAcard : A.card = U := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem hie]; omega
      have hCA : insert i C ⊆ A := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact Finset.notMem_erase _ _
        · intro hxe; exact Finset.disjoint_left.mp heDisj (Finset.mem_of_mem_erase hxe) hxC
      have hkeep := sch.keep_i_bound hach.1.1 C i hiC A hAcard hCA
      dsimp only at hkeep
      unfold HqCond Hq at hkeep
      have hkeep2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun e' ω => sch.Z e' ω) (Eic \ Eic.filter (fun e' => e'.1 ∩ A = {i})) ω)) ≤
          H2 sch.dist (sch.Y A (le_of_eq hAcard.symm) i (hCA (Finset.mem_insert_self _ _))) :=
        (div_le_div_iff_of_pos_right hqpos).mp hkeep
      have hR2 := hach.2.2.1 A (le_of_eq hAcard.symm) i (hCA (Finset.mem_insert_self _ _))
      unfold Hq at hR2
      have hYle : H2 sch.dist (sch.Y A (le_of_eq hAcard.symm) i (hCA (Finset.mem_insert_self _ _))) ≤
          R2 * ((sch.L : ℝ) * log2 sch.q) := by
        rw [div_le_iff₀ hLpos, div_le_iff₀ hqpos] at hR2; linarith
      -- Every `e' ∈ Eic \ P` is in `Eic \ {e}` because `e ∩ A = {i}`!
      have heA : e.1 ∩ A = {i} := by
        ext x; simp only [Finset.mem_inter, A, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxe, hnot⟩; by_contra hne; exact hnot ⟨hne, hxe⟩
        · rintro rfl; exact ⟨hie, fun h => h.1 rfl⟩
      let Kset := Eic \ Eic.filter (fun e' => e'.1 ∩ A = {i})
      let projK : ((sch.XType i) ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
          (∀ j' : ↥(({j} : Finset (Fin Eic.card))ᶜ), sch.KeyType (eqv.symm j'.1).1)) →
          ((sch.XType i) ×
          ((∀ _ : ↥C, Fin sch.L → sch.F) × (∀ e' : {e' : ↥H.edges // e'.1 ∈ H.colludingEdges C}, sch.KeyType e'.1)) ×
          (∀ e' : ↥Kset, sch.KeyType e'.1)) :=
        fun p => (p.1, p.2.1, fun e' =>
          have he'Eic : e'.1 ∈ Eic := (Finset.mem_sdiff.mp e'.2).1
          have hne : eqv ⟨e'.1, he'Eic⟩ ≠ j := by
            intro h
            have heq : e'.1 = e := congrArg Subtype.val (eqv.symm_apply_eq.mpr h.symm).symm
            exact (Finset.mem_sdiff.mp e'.2).2 (Finset.mem_filter.mpr ⟨he'Eic, heq ▸ heA⟩)
          cast (congrArg (fun x : ↥Eic => sch.KeyType x.1) (eqv.symm_apply_apply ⟨e'.1, he'Eic⟩))
            (p.2.2 ⟨eqv ⟨e'.1, he'Eic⟩, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne)⟩))
      have hle := H2Cond_comp_right_le sch.dist (sch.W i)
        (fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) projK
      have hcompK : (projK ∘ fun ω => (sch.X i ω, sch.D C ω,
          restrictTuple (fun (j' : Fin Eic.card) ω => sch.Z (eqv.symm j').1 ω) ({j} : Finset (Fin Eic.card))ᶜ ω)) =
          (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) Kset ω)) := by
        funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun e' => ?_))
        dsimp only [Function.comp_apply, projK, restrictTuple]
        generalize_proofs h1 h2
        exact (cast_eq_iff_heq).mpr (congr_arg_heq (fun x : ↥Eic => sch.Z x.1 ω) (eqv.symm_apply_apply ⟨e'.1, h1⟩))
      rw [hcompK] at hle
      linarith
  -- Combine `hf_univ_ge`, `IsPolymatroid.le_sum_singletons`, and `hsing`!
  have hsum := (IsPolymatroid.le_sum_singletons hf_poly Finset.univ).trans (Finset.sum_le_sum fun j _ => hsing j)
  have hsplit : (∑ j : Fin Eic.card,
      (if (eqv.symm j).1.1.card ≤ K - U then (R1 - 1) else (R1 - 1 + R2)) * ((sch.L : ℝ) * log2 sch.q)) =
      (((((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card ≤ K - U)).card : ℝ)) * (R1 - 1) +
       ((((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card = K - U + 1)).card : ℝ)) * (R1 - 1 + R2)) *
      ((sch.L : ℝ) * log2 sch.q) := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    · congr 1
      refine Nat.cast_inj.mpr (Finset.card_bij (fun j _ => (eqv.symm j).1) ?_ ?_ ?_)
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := Finset.mem_filter.mp (eqv.symm j).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1, h2.2.2, h1⟩
      · intro j1 _ j2 _ h; exact eqv.symm.injective (Subtype.ext h)
      · intro e he
        have h := Finset.mem_filter.mp he
        have heEic : e ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.1⟩
        exact ⟨eqv ⟨e, heEic⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h.2.2.2⟩, by simp⟩
    · congr 1
      refine Nat.cast_inj.mpr (Finset.card_bij (fun j _ => (eqv.symm j).1) ?_ ?_ ?_)
      · intro j hj
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := Finset.mem_filter.mp (eqv.symm j).2
        have hle := hmax (eqv.symm j).1.1 (eqv.symm j).1.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1, h2.2.2, by omega⟩
      · intro j1 _ j2 _ h; exact eqv.symm.injective (Subtype.ext h)
      · intro e he
        have h := Finset.mem_filter.mp he
        have heEic : e ∈ Eic := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.1⟩
        exact ⟨eqv ⟨e, heEic⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, by simp⟩
  rw [hsplit] at hsum
  nlinarith

/-- **Theorem 4, Part 2a (`thm:feasibility-corner`)**: If `max |e| ≤ K - U`, then `(1, R2)` is not
    in the communication capacity region `R*(H, U, T)` for any `R2`. -/
theorem thm_optimal_corner_small_edges_impossible {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hmax : ∀ e ∈ H.edges, e.card ≤ K - U) (R2 : ℝ) :
    (1, R2) ∉ CommCapacityRegion H U T := by
  -- Pick any `C` of size `T` and `i ∉ C`
  have hTK : T ≤ K := by omega
  rcases Finset.exists_subset_card_eq (show T ≤ (Finset.univ : Finset (Fin K)).card by simp [hTK]) with ⟨C, _, hCcard⟩
  have hHC_ne : (Hypergraph.honestUsers C).Nonempty := by
    rw [← Finset.card_pos]; unfold Hypergraph.honestUsers
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  rcases hHC_ne with ⟨i, hiHC⟩
  have hiC : i ∉ C := (Finset.mem_sdiff.mp hiHC).2
  set N := ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card ≤ K - U)).card
  -- Every achievable `(R1, R2')` satisfies `1 ≤ N * (R1 - 1)`, so `R1 ≥ 1 + 1 / max(N, 1)` (or empty if `N = 0`)!
  have hR1_lb : ∀ p ∈ AchievableComm H U T, 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ p.1 := by
    rintro ⟨R1, R2'⟩ ⟨sch, Re, hach⟩
    have hcore := thm_optimal_corner_core_bound hTU hUK (fun e he => le_trans (hmax e he) (Nat.le_succ _))
      sch hach C (le_of_eq hCcard) i hiC
    have h0 : ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card = K - U + 1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h; have := hmax e.1 e.2; omega
    rw [h0, Nat.cast_zero, zero_mul, add_zero] at hcore
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hR1_ge1 : 1 ≤ R1 := by
      by_contra hlt; push Not at hlt
      have : (N : ℝ) * (R1 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (by linarith)
      linarith
    have hstep : 1 ≤ ((N + 1 : ℕ) : ℝ) * (R1 - 1) := by
      push_cast; nlinarith
    dsimp only
    have hdiv : 1 / ((N + 1 : ℕ) : ℝ) ≤ R1 - 1 := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith
  -- Since `{p | 1 + 1/(N+1) ≤ p.1}` is closed and contains `AchievableComm`, it contains `CommCapacityRegion`!
  have hclosed : IsClosed {p : ℝ × ℝ | 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have hsub : CommCapacityRegion H U T ⊆ {p : ℝ × ℝ | 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ p.1} :=
    closure_minimal hR1_lb hclosed
  intro hmem
  have h := hsub hmem
  dsimp at h
  have hpos : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- **Theorem 4, Part 2b (`thm:feasibility-corner`)**: If `max |e| ≤ K - U + 1` and
    `(1, 1/(U-T)) ∈ R*(H, U, T)`, then for every `C` (`|C| = T`) and `i ∉ C`,
    `|{e ∈ E_{i,C} : |e| = K - U + 1}| ≥ U - T`. -/
theorem thm_optimal_corner_degree_lower {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hmax : ∀ e ∈ H.edges, e.card ≤ K - U + 1)
    (hmem : (1, (1 : ℝ) / ((U - T : ℕ) : ℝ)) ∈ CommCapacityRegion H U T)
    (C : Finset (Fin K)) (hC : C.card = T) (i : Fin K) (hiC : i ∉ C) :
    U - T ≤ ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card = K - U + 1)).card := by
  set n1 := ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card ≤ K - U)).card
  set k := ((Finset.univ : Finset ↥H.edges).filter (fun e => Disjoint e.1 C ∧ i ∈ e.1 ∧ e.1.card = K - U + 1)).card
  have hclosed : IsClosed {p : ℝ × ℝ | 1 ≤ (n1 : ℝ) * (p.1 - 1) + (k : ℝ) * (p.1 - 1 + p.2)} :=
    isClosed_le continuous_const (by fun_prop)
  have hsub : CommCapacityRegion H U T ⊆ {p : ℝ × ℝ | 1 ≤ (n1 : ℝ) * (p.1 - 1) + (k : ℝ) * (p.1 - 1 + p.2)} := by
    refine closure_minimal ?_ hclosed
    rintro ⟨R1, R2⟩ ⟨sch, Re, hach⟩
    exact thm_optimal_corner_core_bound hTU hUK hmax sch hach C (le_of_eq hC) i hiC
  have h := hsub hmem
  dsimp at h
  have hdpos : (0 : ℝ) < ((U - T : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_real : ((U - T : ℕ) : ℝ) ≤ (k : ℝ) := by
    have : 1 ≤ (k : ℝ) / ((U - T : ℕ) : ℝ) := by ring_nf at h ⊢; linarith
    exact (one_le_div hdpos).mp this
  exact Nat.cast_le.mp hk_real

/-- **Theorem 4, Part 2c (`thm:feasibility-corner`)**: For any graph `G` (`|e| = 2` for all `e`),
    `(1, 1/(U-T)) ∈ R*(G, U, T)` implies `U = K - 1` and `G` is the complete graph `K_K`. -/
theorem thm_optimal_corner_graph_necessity {K U T : ℕ} {G : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hgraph : ∀ e ∈ G.edges, e.card = 2)
    (hmem : (1, (1 : ℝ) / ((U - T : ℕ) : ℝ)) ∈ CommCapacityRegion G U T) :
    U = K - 1 ∧ G = Hypergraph.completeUniform K 2 (by omega) := by
  have hUeq : U = K - 1 := by
    by_contra hne
    have hle : 2 ≤ K - U := by omega
    exact thm_optimal_corner_small_edges_impossible hTU hUK (fun e he => by rw [hgraph e he]; exact hle) _ hmem
  refine ⟨hUeq, ?_⟩
  -- Every pair `{u, v}` (`u ≠ v`) must be in `G.edges`!
  cases G with | mk Gedges =>
  congr 1
  ext e
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · exact hgraph e
  · intro hcard2
    rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, rfl⟩
    -- Pick a coalition `C` of size `T` disjoint from `{u, v}` (possible since `K - 2 ≥ T` as `T < U = K - 1`)
    have hrem : T ≤ (Finset.univ \ ({u, v} : Finset (Fin K))).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair huv]; omega
    rcases Finset.exists_subset_card_eq hrem with ⟨C, hCsub, hCcard⟩
    have huC : u ∉ C := fun h => (Finset.mem_sdiff.mp (hCsub h)).2 (Finset.mem_insert_self _ _)
    have hvC : v ∉ C := fun h => (Finset.mem_sdiff.mp (hCsub h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hdeg := thm_optimal_corner_degree_lower hTU hUK (fun e' he' => by rw [hgraph e' he']; omega) hmem C hCcard u huC
    -- The set `S := {e' ∈ G.edges : Disjoint e' C ∧ u ∈ e' ∧ |e'| = 2}` maps injectively into `(H_C \ {u})` of size `K - T - 1 = U - T`!
    set S := (Finset.univ : Finset ↥Gedges).filter (fun e' => Disjoint e'.1 C ∧ u ∈ e'.1 ∧ e'.1.card = K - U + 1)
    let target := (Hypergraph.honestUsers C).erase u
    have htarget_card : target.card = U - T := by
      dsimp only [target, Hypergraph.honestUsers]
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huC⟩),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hCcard]; omega
    -- If `{u, v} ∉ G.edges`, then every `e' ∈ S` maps to a vertex in `target.erase v` (size `U - T - 1`), contradiction!
    by_contra hnot
    let toVert : ↥S → Fin K := fun e' =>
      have hne : (e'.1.1.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp e'.2).2.2.1,
            hgraph e'.1.1 e'.1.2]; omega
      (e'.1.1.erase u).min' hne
    have htoVert_mem : ∀ (e' : ↥Gedges) (he' : e' ∈ S), toVert ⟨e', he'⟩ ∈ target.erase v := by
      intro e' he'
      have h := Finset.mem_filter.mp he'
      have hne : (e'.1.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem h.2.2.1, hgraph e'.1 e'.2]; omega
      have hmin : (e'.1.erase u).min' hne ∈ e'.1.erase u := Finset.min'_mem _ hne
      have hw_ne_u : (e'.1.erase u).min' hne ≠ u := (Finset.mem_erase.mp hmin).1
      have hw_in : (e'.1.erase u).min' hne ∈ e'.1 := (Finset.mem_erase.mp hmin).2
      have hw_notC : (e'.1.erase u).min' hne ∉ C := Finset.disjoint_left.mp h.2.1 hw_in
      have hw_ne_v : (e'.1.erase u).min' hne ≠ v := by
        intro heqv
        have heq_pair : e'.1 = {u, v} := by
          have hsub : {u, v} ⊆ e'.1 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h.2.2.1
            · rw [Finset.mem_singleton.mp hx, ← heqv]; exact hw_in
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hgraph e'.1 e'.2, Finset.card_pair huv])).symm
        exact hnot (heq_pair ▸ e'.2)
      exact Finset.mem_erase.mpr ⟨hw_ne_v, Finset.mem_erase.mpr ⟨hw_ne_u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw_notC⟩⟩⟩
    have hcard_le : S.card ≤ (target.erase v).card := by
      refine Finset.card_le_card_of_injOn (fun e' => if h : e' ∈ S then toVert ⟨e', h⟩ else u) ?_ ?_
      · intro e' he'
        have he'' : e' ∈ S := Finset.mem_coe.mp he'
        change (if h : e' ∈ S then toVert ⟨e', h⟩ else u) ∈ target.erase v
        simp only [he'', ↓reduceDIte]
        exact htoVert_mem e' he''
      · intro e1 he1 e2 he2 heq
        have he1' : e1 ∈ S := Finset.mem_coe.mp he1
        have he2' : e2 ∈ S := Finset.mem_coe.mp he2
        simp only [he1', he2', ↓reduceDIte] at heq
        have h1 := Finset.mem_filter.mp he1'
        have h2 := Finset.mem_filter.mp he2'
        have hne1 : (e1.1.erase u).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem h1.2.2.1, hgraph e1.1 e1.2]; omega
        have hne2 : (e2.1.erase u).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem h2.2.2.1, hgraph e2.1 e2.2]; omega
        have hm1 : (e1.1.erase u).min' hne1 ∈ e1.1.erase u := Finset.min'_mem _ hne1
        have hm2 : (e2.1.erase u).min' hne2 ∈ e2.1.erase u := Finset.min'_mem _ hne2
        have hset1 : e1.1 = {u, (e1.1.erase u).min' hne1} := by
          have hsub : {u, (e1.1.erase u).min' hne1} ⊆ e1.1 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h1.2.2.1
            · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_erase.mp hm1).2
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hgraph e1.1 e1.2, Finset.card_pair (Finset.mem_erase.mp hm1).1.symm])).symm
        have hset2 : e2.1 = {u, (e2.1.erase u).min' hne2} := by
          have hsub : {u, (e2.1.erase u).min' hne2} ⊆ e2.1 := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact h2.2.2.1
            · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_erase.mp hm2).2
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hgraph e2.1 e2.2, Finset.card_pair (Finset.mem_erase.mp hm2).1.symm])).symm
        have heq_min : (e1.1.erase u).min' hne1 = (e2.1.erase u).min' hne2 := heq
        exact Subtype.ext (by rw [hset1, hset2, heq_min])
    have hv_target : v ∈ target := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩⟩
    rw [Finset.card_erase_of_mem hv_target, htarget_card] at hcard_le
    omega

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
