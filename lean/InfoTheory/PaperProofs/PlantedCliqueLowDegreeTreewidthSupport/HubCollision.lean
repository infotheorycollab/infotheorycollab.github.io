import InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidthSupport.HubBlock

/-! Residual collisions in the hub block: for a fixed clique set `K`, the members `E'` with the same
external part as `E` number at most `C(k,t) 2^{m(t)}`, where `t = |V(E) ∩ K|`. -/

namespace InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth

open Finset

variable {n : ℕ}

/-- The external part `E_out(K)`: edges not inside `K`. -/
noncomputable def outPart (K : Finset (Fin n)) (E : Finset (Edge n)) : Finset (Edge n) := by
  classical
  exact E.filter fun e => ¬ e.1.toFinset ⊆ K

/-- The internal part `E_in(K)`: edges inside `K`. -/
noncomputable def inPart (K : Finset (Fin n)) (E : Finset (Edge n)) : Finset (Edge n) := by
  classical
  exact E.filter fun e => e.1.toFinset ⊆ K

theorem out_union_in (K : Finset (Fin n)) (E : Finset (Edge n)) : outPart K E ∪ inPart K E = E := by
  classical
  ext e; simp only [outPart, inPart, mem_union, mem_filter]; tauto

theorem incident_sdiff_out (K : Finset (Fin n)) (E : Finset (Edge n)) :
    incidentVertices E \ K = incidentVertices (outPart K E) \ K := by
  classical
  ext x
  simp only [mem_sdiff, mem_incidentVertices, outPart, mem_filter]
  constructor
  · rintro ⟨⟨e, he, hx⟩, hxK⟩
    exact ⟨⟨e, ⟨he, fun h => hxK (h (Sym2.mem_toFinset.2 hx))⟩, hx⟩, hxK⟩
  · rintro ⟨⟨e, ⟨he, -⟩, hx⟩, hxK⟩
    exact ⟨⟨e, he, hx⟩, hxK⟩

theorem outPart_eq_empty_iff (K : Finset (Fin n)) (E : Finset (Edge n)) :
    outPart K E = ∅ ↔ incidentVertices E ⊆ K := by
  classical
  simp only [outPart, filter_eq_empty_iff, not_not]
  constructor
  · intro h x hx
    obtain ⟨e, he, hxe⟩ := mem_incidentVertices.1 hx
    exact h he (Sym2.mem_toFinset.2 hxe)
  · intro h e he y hy
    exact h (mem_incidentVertices.2 ⟨e, he, Sym2.mem_toFinset.1 hy⟩)

theorem edge_subset_incident {E : Finset (Edge n)} {e : Edge n} (he : e ∈ E) :
    e.1.toFinset ⊆ incidentVertices E :=
  fun _ hx => mem_incidentVertices.2 ⟨e, he, Sym2.mem_toFinset.1 hx⟩

/-- **Collision count.** For `E` in the hub block and any `K`, with `t = |V(E) ∩ K|`,
`#{E' ∈ 𝓗 : E'_out(K) = E_out(K)} ≤ C(|K|, t) 2^{m(t)}`. -/
theorem collision_count {v w : ℕ} (K : Finset (Fin n)) {E : Finset (Edge n)}
    (hE : E ∈ hubBlock n v w) :
    ((hubBlock n v w).filter fun E' => outPart K E' = outPart K E).card ≤
      K.card.choose (incidentVertices E ∩ K).card *
        2 ^ hubEdgeCount (incidentVertices E ∩ K).card w := by
  classical
  set t := (incidentVertices E ∩ K).card
  set R := incidentVertices E \ K with hRdef
  have hEv := (mem_hubBlock hE).1
  let target := (K.powersetCard t).biUnion fun T => (edgesTouching T (hubSetOf v w (R ∪ T))).powerset
  have hmaps : ∀ E' ∈ (hubBlock n v w).filter (fun E' => outPart K E' = outPart K E),
      inPart K E' ∈ target := by
    intro E' hE'
    obtain ⟨hE'H, hout⟩ := mem_filter.1 hE'
    obtain ⟨hE'v, hcov⟩ := mem_hubBlock hE'H
    have hR : incidentVertices E' \ K = R := by
      rw [incident_sdiff_out, hout, ← incident_sdiff_out]
    set T := incidentVertices E' ∩ K with hTdef
    have hT : T.card = t := by
      rw [hTdef]
      have h1 := card_sdiff_add_card_inter (incidentVertices E') K
      have h2 := card_sdiff_add_card_inter (incidentVertices E) K
      rw [hR, hRdef] at h1
      have h3 : (incidentVertices E').card = (incidentVertices E).card := hE'v.trans hEv.symm
      omega
    have hU : R ∪ T = incidentVertices E' := by rw [← hR]; exact sdiff_union_inter _ _
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨inter_subset_right, hT⟩, mem_powerset.2 ?_⟩
    intro e he
    have he' := he
    simp only [inPart, mem_filter] at he'
    obtain ⟨heE', heK⟩ := he'
    have heT : e.1.toFinset ⊆ T := subset_inter (edge_subset_incident heE') heK
    obtain ⟨x, hx, hxA⟩ := hcov e heE'
    exact mem_edgesTouching.2 ⟨heT, x, hx, hU ▸ hxA⟩
  have hinj : Set.InjOn (inPart K) ((hubBlock n v w).filter (fun E' => outPart K E' = outPart K E)) := by
    intro E₁ h₁ E₂ h₂ h
    rw [← out_union_in K E₁, ← out_union_in K E₂, (mem_filter.1 h₁).2, (mem_filter.1 h₂).2, h]
  refine (card_le_card_of_injOn _ hmaps hinj).trans ((card_biUnion_le).trans ?_)
  calc ∑ T ∈ K.powersetCard t, ((edgesTouching T (hubSetOf v w (R ∪ T))).powerset).card
      ≤ ∑ _T ∈ K.powersetCard t, 2 ^ hubEdgeCount t w := by
        refine sum_le_sum fun T hT => ?_
        rw [card_powerset]
        apply Nat.pow_le_pow_right (by norm_num)
        have := card_edgesTouching_le (S := T) (A := hubSetOf v w (R ∪ T))
          ((card_le_card inter_subset_left).trans (card_hubSetOf_le v w _))
        rwa [(mem_powersetCard.1 hT).2] at this
    _ = K.card.choose t * 2 ^ hubEdgeCount t w := by rw [sum_const, card_powersetCard, smul_eq_mul]

end InfoTheory.PaperProofs.PlantedCliqueLowDegreeTreewidth
