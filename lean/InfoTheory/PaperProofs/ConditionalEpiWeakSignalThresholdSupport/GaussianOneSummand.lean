import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianMidpoint
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianReverse
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherTransport
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherUnique
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ShiftGap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Potential Weak Ent
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]

theorem sum_power_center_right (hq : finiteLaw Q) (hp : finiteLaw P) :
    power (Q ∗ center P) = power (Q ∗ P) := by
  rw [← snd_one (center P) Q, center]
  simp only [sub_eq_add_neg]
  rw [shifted_output P Q, snd_one]
  exact shift_power (hq.conv hp).1 _

theorem gaussian_right_rigidity (hC : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    [IsGaussian P] {S : E ≃ₗ[ℝ] E} (hS : S.toLinearMap.IsPositive)
    (hCov : Moments (center P) S.toLinearMap.toContinuousLinearMap)
    {J K : E →ₗ[ℝ] E} (hJ : fisherMatrix Q J) (hK : fisherMatrix P K)
    (heq : power (Q ∗ P) = power Q * power P * rootDet (J + K)) :
    IsGaussian Q := by
  obtain ⟨A,hA,hAA⟩ := factor hS
  obtain ⟨c,hwhite⟩ := whitened_gaussian_law hp hA hAA hCov
  let X := Q.map A.symm
  let Y := (center P).map A.symm
  let J' := A.toLinearMap * J * A.toLinearMap
  have hm := A.symm.toContinuousLinearEquiv.continuous.measurable
  haveI : IsProbabilityMeasure X :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure Y :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hfX : finiteLaw X := hq.linear _
  have hJ' : fisherMatrix X J' := fisher_under_inverse hA.isSymmetric hJ
  have hK' := gaussian_fisher_exact hp hS hCov hK
  have hpP := (gaussian_shape_power hp hS hCov).2
  have hpos := ((hJ.positive hq).1).add ((hK.positive hp).1)
  have hroot : rootDet (J'+1) = rootDet S.toLinearMap * rootDet (J+K) := by
    have hc : A.toLinearMap * K * A.toLinearMap = 1 := by
      rw [hK',covariance_inverse_congruence hAA]
    have he : J'+1 = A.toLinearMap * (J+K) * A.toLinearMap := by
      rw [mul_add,add_mul,hc]
    rw [he,rootDet_congruence hA hpos,hAA]
  have hscaleX : power X * rootDet S.toLinearMap = power Q := scale_power hq hA hAA
  have hscaleXY := scale_power (hq.conv (center_entropy hp).1) hA hAA
  rw [map_sum,sum_power_center_right hq hp] at hscaleXY
  have hscaled : power (X ∗ Y) = power X * rootDet (J'+1) := by
    apply mul_right_cancel₀ (root_pos hS).ne'
    calc
      power (X ∗ Y) * rootDet S.toLinearMap = power (Q ∗ P) := hscaleXY
      _ = (power X * rootDet S.toLinearMap) * rootDet S.toLinearMap * rootDet (J+K) := by
        rw [heq,hpP,hscaleX]
      _ = (power X * rootDet (J'+1)) * rootDet S.toLinearMap := by
        rw [hroot]
        ring
  haveI : IsGaussian X := round_equality_imp_gaussian hC hfX hJ' hwhite hscaled
  have he : X.map A = Q := by
    rw [show X = Q.map A.symm from rfl,Measure.map_map
      (show Measurable (A : E → E) from A.toContinuousLinearEquiv.continuous.measurable)
      (show Measurable (A.symm : E → E) from hm)]
    simp only [Function.comp_def,LinearEquiv.apply_symm_apply,Measure.map_id']
  exact he ▸ isGaussian_map_of_measurable (L := A.toLinearMap.toContinuousLinearMap)
    A.toContinuousLinearEquiv.continuous.measurable

open Lean in
run_cmd do
  for n in #[``sum_power_center_right, ``gaussian_right_rigidity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
