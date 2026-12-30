import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.AffinePullScore
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MapMoments
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianFisher
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real Weak Ent
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} [IsProbabilityMeasure Q]

theorem fisher_under_inverse {A : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsSymmetric)
    {J : E →ₗ[ℝ] E} (hJ : fisherMatrix Q J) :
    fisherMatrix (Q.map A.symm) (A.toLinearMap * J * A.toLinearMap) := by
  obtain ⟨s,hs,hm⟩ := hJ
  let Q' := Q.map A.symm
  let L := A.toLinearMap.toContinuousLinearMap
  let B := A.symm.toLinearMap.toContinuousLinearMap
  have hL : Measurable A := L.continuous.measurable
  have hB : Measurable A.symm := B.continuous.measurable
  have hQ' : Q'.map (fun y => A (y-0)) = Q := by
    simp only [sub_zero]
    rw [show Q' = Q.map A.symm from rfl, Measure.map_map hL hB]
    simp only [Function.comp_def, LinearEquiv.apply_symm_apply, Measure.map_id']
  haveI : IsProbabilityMeasure Q' :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have hS := pull_score_affine A.toContinuousLinearEquiv 0 (hQ'.symm ▸ hs)
  let s' (y : E) := L (s (A y))
  have hL' : L.adjoint = L := ha.clm_adjoint_eq
  have hcoe : (A.toContinuousLinearEquiv : E →L[ℝ] E) = L := ContinuousLinearMap.ext fun _ => rfl
  have hhS : CR.Score Q' s' := by
    simpa only [sub_zero,hcoe,hL',LinearEquiv.coe_toContinuousLinearEquiv'] using hS
  have hm' := mapped_covariance (Q.map s) hm L
  have hmeasure : Q'.map s' = (Q.map s).map L := by
    rw [show Q' = Q.map A.symm from rfl, Measure.map_map hhS.measurable hB,
      Measure.map_map L.continuous.measurable hs.measurable]
    congr 1
    funext y
    dsimp [s']
    rw [A.apply_symm_apply]
  have hmat : pushedCov L J.toContinuousLinearMap =
      (A.toLinearMap * J * A.toLinearMap).toContinuousLinearMap := by
    unfold pushedCov
    rw [hL']
    apply ContinuousLinearMap.coe_injective
    change A.toLinearMap * (J * A.toLinearMap) = _
    rw [mul_assoc]
    first | rfl | simp
  exact ⟨s',hhS,hmeasure.symm ▸ (hmat ▸ hm')⟩

theorem covariance_inverse_congruence {A S : E ≃ₗ[ℝ] E}
    (hA : A.toLinearMap * A.toLinearMap = S.toLinearMap) :
    A.toLinearMap * S.symm.toLinearMap * A.toLinearMap = 1 := by
  rw [← inverse_square hA, ← mul_assoc A.toLinearMap, right_inv, one_mul, left_inv]

theorem rootDet_congruence {A J : E →ₗ[ℝ] E} (ha : A.IsPositive) (hj : J.IsPositive) :
    rootDet (A * J * A) = rootDet (A * A) * rootDet J := by
  unfold rootDet
  rw [map_mul,map_mul,map_mul,
    Real.mul_rpow (mul_nonneg (det_nonneg ha) (det_nonneg hj)) (det_nonneg ha),
    Real.mul_rpow (det_nonneg ha) (det_nonneg hj),
    Real.mul_rpow (det_nonneg ha) (det_nonneg ha)]
  ring

open Lean in
run_cmd do
  for n in #[``fisher_under_inverse, ``covariance_inverse_congruence, ``rootDet_congruence] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
