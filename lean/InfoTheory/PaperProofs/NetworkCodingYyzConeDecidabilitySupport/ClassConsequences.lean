import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ClassReduction
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TightFamilies
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.PromisedHard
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

variable {P : Graph → Prop} {f : Code → Graph}

theorem ExactFamily.implications (h : ExactFamily P f) :
    (Upper (value outer) → OnClass P capacity) ∧
    (OnClass P capacity ↔ OnClass P zero) ∧
    (OnClass P capacity → Radial.HCG) := by
  refine ⟨fun hu => onClass_of_cuts lower hu h.outer_eq,
    ⟨fun hc => hc.congr (fun g hg => (h.operational g hg).symm),
     fun hc => hc.congr h.operational⟩,?_⟩
  exact fun hc => hc.nets h.algorithm h.member fun v hv => (h.recognizes v hv).below

theorem ExactFamily.equivalence (h : ExactFamily P f) :
    (OnClass P capacity ↔ Radial.HCG) ∧ (OnClass P zero ↔ Radial.HCG) := by
  obtain ⟨hu,hz,hc⟩ := h.implications
  have he : OnClass P capacity ↔ Radial.HCG := ⟨hc,fun hn => hu (hcg_upper hn)⟩
  exact ⟨he,hz.symm.trans he⟩

theorem ExactFamily.hard {W : Type} [Primcodable W] {wp : W → Prop}
    (h : ExactFamily P f) (d : WordReduction wp) (hr : REPred wp) (hu : ¬ ComputablePred wp) :
    HardOn P capacity ∧ HardOn P zero :=
  ⟨hardOn d hr hu h.algorithm h.member h.recognizes h.operational (fun _ _ => rfl),
   hardOn d hr hu h.algorithm h.member h.recognizes h.operational h.operational⟩

theorem rate_one_obstruction {W : Type} [Primcodable W] {wp : W → Prop}
    (l : Literature) (d : WordReduction wp) (hr : REPred wp) (hu : ¬ ComputablePred wp) :
    (HardOn ICClass capacity ∧ HardOn ICClass zero) ∧
    (HardOn ColClass capacity ∧ HardOn ColClass zero) :=
  ⟨(indexed l).hard d hr hu,(colocated l).hard d hr hu⟩

theorem outer_equivalence (l : Literature) : Upper (value outer) ↔ Radial.HCG :=
  ⟨fun hu => (indexed l).implications.2.2 ((indexed l).implications.1 hu),hcg_upper⟩

theorem comp_nets (l : Literature) (h : Weak capacity) : Radial.HCG :=
  (indexed l).implications.2.2 h.onClass

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.ExactFamily.implications, ``Algorithm.ExactFamily.equivalence, ``Algorithm.ExactFamily.hard, ``Algorithm.rate_one_obstruction, ``Algorithm.outer_equivalence, ``Algorithm.comp_nets] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
