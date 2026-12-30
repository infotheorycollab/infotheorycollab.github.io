import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceHeaders
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshFinalBounds

/-! # The complete source-to-header bound for the typed Bernstein program -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinSourceHeaders

open StateTransition Turing

/-- This execution starts with only the encoded rational instance. The mesh
height certificate supplies the scratch-register bound internally. -/
noncomputable def fromBinaryInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) {S : ℕ}
    (caps : let mesh := BernsteinMeshSource.sourceMeshes I hk hl; mesh.n ≤ S ∧ mesh.N ≤ S ∧ mesh.J ≤ S)
    (program : let mesh := BernsteinMeshSource.sourceMeshes I hk hl
      RationalBernsteinLP I.k I.l mesh.n mesh.N mesh.J) :
    EvalsToInTime (machine solver I.k I.l).step (initList (machine solver I.k I.l) I.binaryEncoding)
      (some (endpoint solver I hk hl program.toEncoded))
      (BernsteinMeshSource.sourceMeshStepBound solver I.k I.l I.binaryEncoding.length S +
        headerTime solver I.k I.l (BernsteinMeshSource.endpointHeight I.k I.l I.binaryEncoding.length S) program.toEncoded) :=
  inTime solver I hk hl hlam program.toEncoded (BernsteinMeshSource.final_fits I hk hl caps)
    (BernsteinMeshSource.final_one I hk hl) caps rfl rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinSourceHeaders
