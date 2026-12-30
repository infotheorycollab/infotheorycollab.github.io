import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationOperationalStage
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCleanupAlgorithm

/-! The cover obtained by composing the stopped degree reductions. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A finite tuple of permutation columns, with its length. -/
abbrev PermutationCoverTuple (n : ℕ) := Σ k : ℕ, Fin k → Equiv.Perm (Fin n)

/-- The residual graph records exactly the demands still uncovered by all
columns accumulated before and during the next stage. -/
theorem residualDemand_append_edge_iff {V : Type*} {k l : ℕ} (T H : DiGraph V)
    (π : Fin k → Equiv.Perm V) (ψ : Fin l → Equiv.Perm V) (u v : V) :
    (residualDemand T H (Fin.addCases π ψ)).edge u v ↔
      (residualDemand T (residualDemand T H π) ψ).edge u v := by
  let joined : Fin (k + l) → Equiv.Perm V := Fin.addCases π ψ
  change (H.edge u v ∧ ∀ i, ¬ T.edge (joined i u) (joined i v)) ↔
    (H.edge u v ∧ (∀ i, ¬ T.edge (π i u) (π i v))) ∧ (∀ i, ¬ T.edge (ψ i u) (ψ i v))
  constructor
  · rintro ⟨hDemand, hMissed⟩
    exact ⟨⟨hDemand, fun i => by simpa [joined] using hMissed (i.castAdd l)⟩,
      fun i => by simpa [joined] using hMissed (i.natAdd k)⟩
  · rintro ⟨⟨hDemand, hOld⟩, hNew⟩
    refine ⟨hDemand, ?_⟩
    apply Fin.addCases
    · intro i
      simpa [joined] using hOld i
    · intro i
      simpa [joined] using hNew i

theorem residualDemand_append_degree {V : Type*} [Fintype V] {k l : ℕ} (T H : DiGraph V)
    (π : Fin k → Equiv.Perm V) (ψ : Fin l → Equiv.Perm V) (v : V) :
    demandIncidentDegree (residualDemand T H (Fin.addCases π ψ)) v =
      demandIncidentDegree (residualDemand T (residualDemand T H π) ψ) v := by
  unfold demandIncidentDegree
  congr 1
  · apply congrArg Finset.card
    ext u
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using residualDemand_append_edge_iff T H π ψ v u
  · apply congrArg Finset.card
    ext u
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using residualDemand_append_edge_iff T H π ψ u v

/-- Continuing from each stopped state with a cover of its residual demand
gives a cover of the original demand in every sampled outcome. -/
theorem permCover_bind_residual {n k : ℕ} (T H : DiGraph (Fin n))
    (stage : PMF (Fin k → Equiv.Perm (Fin n)))
    (future : ∀ π ∈ stage.support, PMF (PermutationCoverTuple n))
    (hCover : ∀ π hπ, ∀ tail ∈ (future π hπ).support,
      PermCoversDemand T (residualDemand T H π) tail.1 tail.2) :
    let output : PMF (PermutationCoverTuple n) := stage.bindOnSupport fun π hπ =>
      (future π hπ).map (fun tail => ⟨k + tail.1, Fin.addCases π tail.2⟩)
    ∀ x ∈ output.support, PermCoversDemand T H x.1 x.2 := by
  intro output x hx
  let append (π : Fin k → Equiv.Perm (Fin n)) (tail : PermutationCoverTuple n) : PermutationCoverTuple n :=
    ⟨k + tail.1, Fin.addCases π tail.2⟩
  let step (π : Fin k → Equiv.Perm (Fin n)) (hπ : π ∈ stage.support) := (future π hπ).map (append π)
  change x ∈ (stage.bindOnSupport step).support at hx
  obtain ⟨π, hπ, hx⟩ := (stage.mem_support_bindOnSupport_iff step x).mp hx
  obtain ⟨tail, hTail, rfl⟩ := (PMF.mem_support_map_iff (append π) (future π hπ) x).mp hx
  exact permCover_concat T H π tail.2 (hCover π hπ tail hTail)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
