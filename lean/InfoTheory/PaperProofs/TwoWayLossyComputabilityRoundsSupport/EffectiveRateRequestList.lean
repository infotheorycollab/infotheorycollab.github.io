import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateSolverBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualPostprocess

/-! # The exact ordered requests for the binary LP machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace RationalTwoWayInput

/-- Product grid in the order of the executable list fold, preceded by its seed. -/
def solverRequestPoints (I : RationalTwoWayInput) : List (ℚ × ℚ) :=
  (0, 0) :: (rationalDualAxisPoints I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ×ˢ
    rationalDualAxisPoints I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance)

theorem solverRequestPoints_mem {I : RationalTwoWayInput} {g : ℚ × ℚ} :
    g ∈ I.solverRequestPoints ↔ g ∈ I.penaltyGrid := by
  have he : g ∈ (rationalDualAxisPoints I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ×ˢ
      rationalDualAxisPoints I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance) ↔
      (g, (0 : ℚ)) ∈ rationalDualReplyList I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget (fun _ => 0) := by
    unfold rationalDualReplyList
    simp only [List.mem_map, Prod.mk.injEq, and_true]
    exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ha⟩
  have hzero : (0, 0) ∈ I.penaltyGrid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  rw [solverRequestPoints, List.mem_cons, he, rationalDualReplyList_mem]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro (rfl | ⟨g', hg', rfl⟩)
    · exact hzero
    · exact hg'
  · intro hg
    exact Or.inr ⟨g, hg, rfl⟩

theorem solverRequestPoints_length (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) :
    I.solverRequestPoints.length = I.penaltyGrid.card + 1 := by
  obtain ⟨h1, h2⟩ := I.interiorBudget_pos hk hl hD hγ
  have hM : 0 < I.penaltyCutoff := zero_lt_one.trans_le (le_max_left _ _)
  have h := rationalDualReplyList_length (M0 := I.penaltyCutoff) (Dmax := I.Dmax)
    (γ := I.tolerance) hM h1 h2 (fun _ => 0)
  simp only [rationalDualReplyList, List.length_map] at h
  rw [solverRequestPoints, List.length_cons]
  exact congrArg (· + 1) h

/-- The ordered programs sent to the binary LP dispatcher. -/
def solverRequests (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] :
    List EncodedRationalLP :=
  I.solverRequestPoints.map I.programAt

theorem GridMeshBound.request_list_size {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) :
    I.solverRequests.length ≤ S ^ 2 + 1 ∧
      ∀ P ∈ I.solverRequests, P.encode.length ≤ I.gridInputTapeCap S := by
  constructor
  · unfold solverRequests
    rw [List.length_map, I.solverRequestPoints_length hk hl hD hγ]
    exact Nat.add_le_add_right h.grid_card 1
  · intro P hP
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
    exact h.input_tape_length hγ (solverRequestPoints_mem.mp hg)

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
