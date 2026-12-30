import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshSource

/-! # Register invariants at the original binary mesh endpoint -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource

open RationalRegisters BernsteinMeshRegisters

private def inputHeight (k l B : ℕ) : ℕ := k * l + 4 * B + 2

private theorem initial_fits (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    BankFits (inputHeight I.k I.l I.binaryEncoding.length + literalHeight I.k I.l) (loaded I hk hl) := by
  obtain ⟨_, hd₁, hd₂, hlam₁, hlam₂, hε⟩ := I.binaryInput_heights
  have slopeFits : BernsteinRatHeight (SourceSlopeLP.slope I hk hl) (inputHeight I.k I.l I.binaryEncoding.length) :=
    rationalBernsteinSourceSlope_height hk hl I.d₁ hd₁ I.d₂ hd₂ I.D hlam₁ hlam₂
  have rewardFits : BernsteinRatHeight (Nat.clog 2 (I.k * I.l) : ℚ) (I.k * I.l) := by
    apply BernsteinRatHeight.natCast
    exact (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := I.k * I.l)).le).trans
      (Nat.lt_two_pow_self (n := I.k * I.l)).le
  exact initialBank_fits slopeFits (rewardFits.mono (by unfold inputHeight; omega))
    (hε.mono (by unfold inputHeight; omega))

def endpointHeight (k l B S : ℕ) : ℕ :=
  let initial := inputHeight k l B + literalHeight k l
  let afterDegree := listHeight degreeBlock.length initial + S + 1
  listHeight gridBlock.length afterDegree + S + 1 + S + 1

private theorem ceiling_fits (c : MeshCeiling.Cells Cell) (s : RegisterState Cell) {B S : ℕ}
    (fits : BankFits B s) (candidate : s.bank c.candidate = 0) (one : s.bank c.one = 1)
    (cap : Nat.ceil (s.bank c.residual) ≤ S) :
    BankFits (B + S + 1) (MeshCeiling.trajectory c s (Nat.ceil (s.bank c.residual))) :=
  ⟨MeshCeiling.trajectory_height c s candidate one cap fits.values,
    MeshCeiling.trajectory_held_lengths c s candidate one cap (fits.values c.residual)
      (fun side => (fits.held side).trans (by omega))⟩

theorem final_one (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (meshRegisterState I hk hl).bank .one = 1 := by
  let t := stages (loaded I hk hl)
  have spec := stages_correct I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance
  exact (MeshCeiling.trajectory_preserves directionsCells t.gridOutput (by decide : Cell.one ≠ directionsCells.candidate)
    (by decide : Cell.one ≠ directionsCells.residual) (Nat.ceil (t.gridOutput.bank directionsCells.residual))).trans
      spec.directionsReady.2.2

theorem final_fits (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) {S : ℕ}
    (caps : let mesh := sourceMeshes I hk hl; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S) :
    BankFits (endpointHeight I.k I.l I.binaryEncoding.length S) (meshRegisterState I hk hl) := by
  let t := stages (loaded I hk hl)
  have spec := stages_correct I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance
  have boundsDegree : Nat.ceil (t.degreeInput.bank degreeCells.residual) ≤ S := by
    exact (congrArg Nat.ceil spec.degreeReady.1).le.trans caps.1
  have boundsGrid : Nat.ceil (t.gridInput.bank gridCells.residual) ≤ S := by
    exact (congrArg Nat.ceil spec.gridReady.1).le.trans caps.2.1
  have boundsDirections : Nat.ceil (t.gridOutput.bank directionsCells.residual) ≤ S := by
    exact (congrArg Nat.ceil spec.directionsReady.1).le.trans caps.2.2
  have degreeFit := (fixedList_bounds degreeBlock (loaded I hk hl) (initial_fits I hk hl)).2
  have ceilDegree := ceiling_fits degreeCells t.degreeInput degreeFit spec.degreeReady.2.1 spec.degreeReady.2.2 boundsDegree
  have gridFit := (fixedList_bounds gridBlock t.degreeOutput ceilDegree).2
  have ceilGrid := ceiling_fits gridCells t.gridInput gridFit spec.gridReady.2.1 spec.gridReady.2.2 boundsGrid
  exact ceiling_fits directionsCells t.gridOutput ceilGrid spec.directionsReady.2.1 spec.directionsReady.2.2 boundsDirections

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshSource
