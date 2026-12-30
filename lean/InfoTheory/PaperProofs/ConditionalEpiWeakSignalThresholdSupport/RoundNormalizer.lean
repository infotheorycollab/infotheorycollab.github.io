import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundEnergy
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialRatio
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

open Potential
variable {m c : ℝ}

theorem round_normalizer (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    c = (finrank ℝ E : ℝ)/2 * log (π / (m/2)) := by
  let f (x : E) := exp (-(m/2) * ‖x‖^2)
  have hf : (∫ x, f x) = (π / (m/2)) ^ ((finrank ℝ E : ℝ)/2) :=
    GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hm)
  have hi : Integrable f := .of_integral_ne_zero (by rw [hf]; positivity)
  have he (x : E) : dens (gaussV (roundOp m) c) x = exp (-c)*f x := by
    rw [dens,gaussV,round_form,real_inner_self_eq_norm_sq,neg_add,exp_add]
    unfold f
    congr 1
    ring
  have h₁ : ∫ x : E, dens (gaussV (roundOp m) c) x = 1 := by
    have hh := h.density
    have hh' : volume.withDensity (fun x : E => ENNReal.ofReal (dens (gaussV (roundOp m) c) x))
        Set.univ = 1 := by rw [← hh,measure_univ]
    have hint := (hi.const_mul (exp (-c))).congr (Eventually.of_forall fun x => (he x).symm)
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (exp_pos _).le)] at hh'
    exact (ENNReal.ofReal_eq_one.mp hh')
  simp_rw [he,integral_const_mul,hf] at h₁
  have hp : 0 < π / (m/2) := by positivity
  rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_eq_one_iff] at h₁
  linarith

theorem round_reference (h : Law (gaussV (roundOp (2:ℝ)) c) Q) : Reference volume Q c := by
  obtain ⟨ha,hb,hc⟩ := h.reference
  refine ⟨ha,hb,hc.trans (Eventually.of_forall fun x => ?_)⟩
  rw [gaussV,round_form,real_inner_self_eq_norm_sq]
  ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.round_normalizer, ``Reverse.round_reference] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
