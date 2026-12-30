import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.AllRanks
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialEquivalence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset Gadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
namespace Algorithm

open scoped Classical

theorem amem_criterion {a : Code → ℝ}
    (h : ∀ v, promise v → (a v < 1 ↔ ¬ AMEM v)) (v : Code) :
    ¬ AMEM v ↔ ¬ valid v ∨ promise v ∧ a v < 1 := by
  constructor
  · intro hn
    by_cases hv : valid v
    · have ht : 2 ≤ v.1.arity := Classical.byContradiction fun hs => hn (small_valid v hv hs)
      have hp : promise v := ⟨ht,by rw [real_q];exact hv⟩
      exact .inr ⟨hp,(h _ hp).mpr hn⟩
    exact .inl hv
  · rintro (hv|⟨hp,ha⟩)
    · exact fun hx => hv (Known.almostEntropic_isPolymatroid ((AMEM_iff_numerator v).mp hx))
    exact (h _ hp).mp ha

theorem core_of_family {a : Code → ℝ}
    (h : ∀ v, promise v → (a v < 1 ↔ ¬ AMEM v)) (ha : Weak a) :
    CoREPred AMEM := by
  obtain ⟨f,hf,he⟩ := re_iff_stage.mp ha.below_one
  let step := fun v k => decide (¬ valid v) || (decide (promise v) && f v k)
  have hs : Computable₂ step :=
    Primrec.or.to_comp.comp (prim_valid.not.computablePred.decide.comp Computable.fst)
      (Primrec.and.to_comp.comp (prim_promise.computablePred.decide.comp Computable.fst) hf)
  apply re_iff_stage.mpr
  refine ⟨step,hs,fun v => ?_⟩
  rw [amem_criterion h,he]
  simp only [step,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro (hv|⟨hp,k,hk⟩)
    · exact ⟨0,.inl hv⟩
    exact ⟨k,.inr ⟨hp,hk⟩⟩
  rintro ⟨k,hv|⟨hp,hk⟩⟩
  · exact .inl hv
  exact .inr ⟨hp,k,hk⟩

theorem nets_of_family {a : Code → ℝ}
    (h : ∀ v, promise v → (a v < 1 ↔ ¬ AMEM v)) (ha : Weak a) :
    Radial.HCG := Radial.equivalent.1.mpr (core_of_family h ha)

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.amem_criterion, ``Algorithm.core_of_family, ``Algorithm.nets_of_family] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
