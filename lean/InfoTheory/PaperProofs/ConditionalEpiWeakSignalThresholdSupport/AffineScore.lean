import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.QuadraticPotential
import Mathlib.MeasureTheory.Measure.Prod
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

open Potential

theorem affine_on_sum {b F : E → E} (hF : Continuous F)
    (hvol : (volume : Measure E) ≪ P) (A : E →L[ℝ] E)
    (h : ∀ᵐ z ∂Q.prod P, F (z.1 + z.2) = b z.1 + A z.2) :
    ∃ c : E, ∀ x, F x = A x + c := by
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  have he : (fun y => F (x+y)) = fun y => b x + A y :=
    ((hF.comp (continuous_const.add continuous_id)).ae_eq_iff_eq volume
      (continuous_const.add A.continuous)).mp (hvol.ae_le hx)
  refine ⟨b x - A x,fun y => ?_⟩
  have hy := congrFun he (y-x)
  rw [show x+(y-x) = y by abel,map_sub] at hy
  rw [hy]
  abel

theorem law_volume_ac {V : E → ℝ} (h : Law V P) : (volume : Measure E) ≪ P := by
  rw [h.density]
  exact withDensity_absolutelyContinuous' h.meas.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')

theorem affine_potential {V : E → ℝ} (h : Law V Q) {A : E →L[ℝ] E}
    (hs : ∀ v w, form A v w = form A w v)
    {b : E} (hg : ∀ x, gradV V x = A x + b) :
    V = fun x => gaussV A (V 0) x + ⟪b,x⟫ := by
  have hd (x : E) : HasFDerivAt (fun y => gaussV A (V 0) y + ⟪b,y⟫)
      (form A x + innerSL ℝ b) x :=
    (gauss_deriv (V 0) hs x).add (innerSL ℝ b).hasFDerivAt
  refine eq_of_fderiv_eq (h.smooth.differentiable (by norm_num))
    (fun x => (hd x).differentiableAt) (fun x => ?_) 0 (by simp [gaussV])
  rw [(hd x).fderiv]
  ext y
  change slope V y x = _
  rw [← project, hg,real_inner_comm (A x + b) y]
  change ⟪A x + b,y⟫ = ⟪A x,y⟫ + ⟪b,y⟫
  exact inner_add_left _ _ _

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.affine_on_sum, ``Reverse.law_volume_ac, ``Reverse.affine_potential] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
