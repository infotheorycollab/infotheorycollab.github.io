import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseLimit
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CompareKL
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

open InformationTheory ProbabilityTheory

def addNoise (M : Measure (E × E)) (R : Measure E) :=
  (M.prod R).map (fun z => (z.1.1,z.1.2+z.2))

theorem addNoise_fst (M : Measure (E × E)) (R : Measure E) [IsProbabilityMeasure R] :
    (addNoise M R).fst = M.fst := by
  rw [addNoise,Measure.fst,Measure.map_map measurable_fst
    (by fun_prop : Measurable (fun z : (E × E) × E => (z.1.1,z.1.2+z.2)))]
  rw [show (Prod.fst ∘ (fun z : (E × E) × E => (z.1.1,z.1.2+z.2))) =
    Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem addNoise_snd (M : Measure (E × E)) (R : Measure E) [SFinite R] :
    (addNoise M R).snd = M.snd ∗ R := by
  rw [addNoise,Measure.snd,Measure.map_map measurable_snd
    (by fun_prop : Measurable (fun z : (E × E) × E => (z.1.1,z.1.2+z.2)))]
  have hm : M.snd.prod R = (M.prod R).map (Prod.map Prod.snd id) := by
    simpa only [Measure.snd,Measure.map_id] using
      Measure.map_prod_map M R measurable_snd measurable_id
  have ha : Measurable (fun z : E × E => z.1+z.2) := measurable_fst.add measurable_snd
  rw [Measure.conv,hm,Measure.map_map ha (measurable_snd.prodMap measurable_id)] <;> rfl

theorem addNoise_prod (Q P R : Measure E) [SFinite Q] [SFinite P] [SFinite R] :
    addNoise (Q.prod P) R = Q.prod (P ∗ R) := by
  let f (z : E × E) := z.1+z.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  have he : Q.prod (P ∗ R) = (Q.prod (P.prod R)).map (Prod.map id f) := by
    simpa only [Measure.conv,Measure.map_id] using Measure.map_prod_map Q (P.prod R) measurable_id hf
  rw [addNoise,he,← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap hf) MeasurableEquiv.prodAssoc.measurable] <;> rfl

theorem addNoise_info (M : Measure (E × E)) [IsProbabilityMeasure M]
    (R : Measure E) [IsProbabilityMeasure R] : pairInfo (addNoise M R) ≤ pairInfo M := by
  unfold pairInfo
  rw [addNoise_fst,addNoise_snd,← addNoise_prod]
  unfold addNoise
  have h := klDiv_map_le (M.prod R) ((M.fst.prod M.snd).prod R)
    (by fun_prop : Measurable (fun z : (E × E) × E => (z.1.1,z.1.2+z.2)))
  refine h.trans_eq ?_
  rw [← Measure.compProd_const (μ := M),
    ← Measure.compProd_const (μ := M.fst.prod M.snd),klDiv_compProd_left]

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.addNoise_fst, ``Reverse.addNoise_snd, ``Reverse.addNoise_prod, ``Reverse.addNoise_info] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
