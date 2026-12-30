import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ClassConsequences
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ClosureSystems
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarTransfer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open Screening

/-- Each clause is equivalent to item 6, with the three equivalent
forms of item 7 separated out. -/
theorem eight_way (l : Literature) (hex : NaturalMatroid.ExpansionLaw)
    (hkt : Extremal.Published) :
    (OnClass ICClass capacity ↔ Radial.HCG) ∧
    (OnClass ICClass zero ↔ Radial.HCG) ∧
    (OnClass ColClass capacity ↔ Radial.HCG) ∧
    (OnClass ColClass zero ↔ Radial.HCG) ∧
    (Upper (value outer) ↔ Radial.HCG) ∧
    (NaturalMatroid.KT2 ↔ Radial.HCG) ∧
    (CoREPred AMEM ↔ Radial.HCG) ∧
    (REPred SIIP ↔ Radial.HCG) ∧
    (Extremal.KT1 ↔ Radial.HCG) := by
  obtain ⟨hi,hiz⟩ := (indexed l).equivalence
  obtain ⟨hc,hcz⟩ := (colocated l).equivalence
  exact ⟨hi,hiz,hc,hcz,outer_equivalence l,(NaturalMatroid.equivalent hex).1,
    Radial.equivalent.1.symm,Radial.equivalent.2.symm,Extremal.nets hkt hex⟩

theorem cone_sandwich (l : Literature) :
    (HCL → Weak capacity) ∧ (Weak capacity → Radial.HCG) ∧ (HCL → Radial.HCG) ∧
    (capacity = value outer → (Weak capacity ↔ Radial.HCG)) :=
  ⟨hcl_capacity (fun _ hd => l.yyz _ hd),comp_nets l,Star.direct,
    fun he => ⟨comp_nets l,equality_capacity he⟩⟩

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.eight_way, ``Algorithm.cone_sandwich] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
