import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Signal
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def Regular (V Q : Measure E) : Prop := Q ≪ V ∧ Integrable (llr Q V) Q

def diffEntropy (V Q : Measure E) : ℝ := -∫ x, llr Q V x ∂Q

structure Reference (V G : Measure E) (c : ℝ) : Prop where
  density : G ≪ V
  full : V ≪ G
  cost : llr V G =ᵐ[V] fun x => c + ‖x‖ ^ 2

theorem reference_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ (G : Measure E) (c : ℝ), IsProbabilityMeasure G ∧ Reference volume G c := by
  let f := fun x : E => exp (-1 * ‖x‖ ^ 2)
  let Z := ∫ x, f x
  have hz : 0 < Z := by
    unfold Z f
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos]
    positivity
  have hi : Integrable f := .of_integral_ne_zero hz.ne'
  let g := fun x => ENNReal.ofReal (f x / Z)
  have hm : Measurable g := by unfold g f; fun_prop
  have hp (x : E) : 0 < f x / Z := div_pos (exp_pos _) hz
  let G := volume.withDensity g
  have hd : G ≪ volume := withDensity_absolutelyContinuous _ _
  have ha : volume ≪ G := by
    intro s hs
    rw [show G = volume.withDensity g from rfl,withDensity_apply_eq_zero hm] at hs
    simpa [show {x | g x ≠ 0} = Set.univ from Set.eq_univ_of_forall
      fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne'] using hs
  haveI : IsProbabilityMeasure G := by
    constructor
    rw [show G = volume.withDensity g from rfl,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const Z)
      (ae_of_all _ fun x => (hp x).le),integral_div,div_self hz.ne',ENNReal.ofReal_one]
  refine ⟨G, log Z, inferInstance, hd, ha, ?_⟩
  filter_upwards [neg_llr ha,Measure.rnDeriv_withDensity volume hm] with x hx he
  change -llr volume G x = llr G volume x at hx
  change G.rnDeriv volume x = g x at he
  rw [neg_eq_iff_eq_neg.mp hx]
  simp only [llr_def, he, g, ENNReal.toReal_ofReal (hp x).le, log_div (exp_pos _).ne' hz.ne',f,log_exp]
  ring

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.reference_exists] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
