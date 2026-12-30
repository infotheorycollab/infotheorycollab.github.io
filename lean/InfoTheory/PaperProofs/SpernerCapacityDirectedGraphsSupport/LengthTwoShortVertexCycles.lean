import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCoarseCycleBound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapGeometry

/-! Identify the short vertex cycles inside a partial tournament reversal. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Extend the prescribed bijection by the identity away from its domain.
Only the action on its domain is used in the parity tests. -/
def partialReversalAction {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) (u : Fin n) : Fin n :=
  if h : ∃ x : Fin m, i x = u then j h.choose else u

@[simp] theorem partialReversalAction_apply {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) (x : Fin m) :
    partialReversalAction i j (i x) = j x := by
  have h : ∃ y : Fin m, i y = i x := ⟨x, rfl⟩
  rw [partialReversalAction, dif_pos h, i.injective h.choose_spec]

theorem partialReversalAction_injOn {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    Set.InjOn (partialReversalAction i j) (Set.range i) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  simp only [partialReversalAction_apply] at h
  exact congrArg i (j.injective h)

theorem partialReversalAction_reverses {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω) :
    ∀ u ∈ Set.range i, ∀ v ∈ Set.range i,
      (tournamentOfBits n ω).edge u v ↔
        (tournamentOfBits n ω).edge (partialReversalAction i j v) (partialReversalAction i j u) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  simpa only [partialReversalAction_apply] using (partialReversal_iff_satisfiesParity i j ω).mpr hω x y

/-- The genuine one- and two-cycles of the partial bijection. Both the
vertex and its image must lie in the domain of that bijection. -/
def partialReversalShortVertices {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => u ∈ Set.range i ∧ partialReversalAction i j u ∈ Set.range i ∧
    partialReversalAction i j (partialReversalAction i j u) = u)

theorem mem_partialReversalShortVertices {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) (u : Fin n) :
    u ∈ partialReversalShortVertices i j ↔ u ∈ Set.range i ∧ partialReversalAction i j u ∈ Set.range i ∧
      partialReversalAction i j (partialReversalAction i j u) = u := by
  simp only [partialReversalShortVertices, Finset.mem_filter, Finset.mem_univ, true_and]

theorem partialReversalShortVertices_mapsTo {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    {u : Fin n} (hu : u ∈ partialReversalShortVertices i j) :
    partialReversalAction i j u ∈ partialReversalShortVertices i j := by
  obtain ⟨hDomain, hImage, hSquare⟩ := (mem_partialReversalShortVertices i j u).mp hu
  exact (mem_partialReversalShortVertices i j _).mpr ⟨hImage, hSquare.symm ▸ hDomain, by rw [hSquare]⟩

theorem partialReversalShortVertices_subset_overlap {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n) :
    partialReversalShortVertices i j ⊆ partialReversalOverlap i j := by
  intro u hu
  obtain ⟨hDomain, ⟨x, hx⟩, hSquare⟩ := (mem_partialReversalShortVertices i j u).mp hu
  rw [← hx, partialReversalAction_apply] at hSquare
  exact (mem_partialReversalOverlap i j u).mpr ⟨hDomain, ⟨x, hSquare⟩⟩

theorem partialReversalShortVertices_fixed_unique {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω)
    {u v : Fin n} (hu : u ∈ partialReversalShortVertices i j) (hv : v ∈ partialReversalShortVertices i j)
    (hU : partialReversalAction i j u = u) (hV : partialReversalAction i j v = v) : u = v := by
  by_contra hne
  have hT := isTournament_tournamentOfBits n ω
  have h := partialReversalAction_reverses i j ω hω u ((mem_partialReversalShortVertices i j u).mp hu).1
    v ((mem_partialReversalShortVertices i j v).mp hv).1
  rw [hU, hV] at h
  exact (hT.2 u v hne).elim (fun h' => hT.1 _ _ h' (h.mp h')) (fun h' => hT.1 _ _ (h.mpr h') h')

/-- If the pair returns within two steps, an arc reversal cannot exchange
its endpoints in two steps. Both vertices therefore lie in the short set. -/
theorem partialReversalShortVertices_of_pair_return {n m : ℕ} (i : Fin m ↪o Fin n) (j : Fin m ↪ Fin n)
    (ω : TournamentBits n) (hω : satisfiesParity (partialReversalTests i j) ω)
    {u v : Fin n} (hne : u ≠ v) (hu : u ∈ Set.range i) (hv : v ∈ Set.range i)
    (hfu : partialReversalAction i j u ∈ Set.range i) (hfv : partialReversalAction i j v ∈ Set.range i)
    (hReturn :
      (partialReversalAction i j (partialReversalAction i j u) = u ∧
        partialReversalAction i j (partialReversalAction i j v) = v) ∨
      (partialReversalAction i j (partialReversalAction i j u) = v ∧
        partialReversalAction i j (partialReversalAction i j v) = u)) :
    u ∈ partialReversalShortVertices i j ∧ v ∈ partialReversalShortVertices i j := by
  have hNo := partialReversal_double_ne_swap (isTournament_tournamentOfBits n ω) (Set.range i)
    (partialReversalAction i j) (partialReversalAction_reverses i j ω hω) hne hu hv hfu hfv
  obtain ⟨hU, hV⟩ := hReturn.resolve_right hNo
  exact ⟨(mem_partialReversalShortVertices i j u).mpr ⟨hu, hfu, hU⟩,
    (mem_partialReversalShortVertices i j v).mpr ⟨hv, hfv, hV⟩⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
