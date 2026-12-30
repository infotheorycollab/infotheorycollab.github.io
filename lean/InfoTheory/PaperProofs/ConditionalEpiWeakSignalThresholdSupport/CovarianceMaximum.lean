import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.VarianceMaximum
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MapMoments
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Rescale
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

theorem center_entropy (h : finiteLaw Q) :
    finiteLaw (center Q) ∧ power (center Q) = power Q := by
  let a := ∫ x, x ∂Q
  let A := Homeomorph.addRight (-a)
  have hA : (A : E → E) = fun x => x-a := by
    funext x
    change x + -a = x-a
    rw [sub_eq_add_neg]
  have hm : MeasurableEmbedding (fun x : E => x-a) :=
    hA ▸ A.toMeasurableEquiv.measurableEmbedding
  have ht : Measure.map (fun x : E => x-a) volume = ENNReal.ofReal 1 • volume := by
    simp only [sub_eq_add_neg,map_add_right_eq_self,ENNReal.ofReal_one,one_smul]
  obtain ⟨hr,he⟩ := entropy_map h.1 hm zero_lt_one ht
  refine ⟨⟨hr,center_second Q h.2⟩,?_⟩
  unfold power
  change _ = _
  rw [show diffEntropy volume (center Q) = diffEntropy volume Q by
    change diffEntropy volume (Q.map (fun x : E => x-a)) = _
    simpa only [log_one,sub_zero] using he]

theorem whiten_cov {S A : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsPositive)
    (he : A.toLinearMap * A.toLinearMap = S.toLinearMap) :
    pushedCov A.symm.toLinearMap.toContinuousLinearMap S.toLinearMap.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by
  let B := A.symm.toLinearMap.toContinuousLinearMap
  have hb : B.adjoint = B := (ha.toLinearMap_symm.isSymmetric).clm_adjoint_eq
  change B.comp (S.toLinearMap.toContinuousLinearMap.comp B.adjoint) = _
  rw [hb]
  apply ContinuousLinearMap.coe_injective
  change A.symm.toLinearMap * (S.toLinearMap * A.symm.toLinearMap) = 1
  rw [← he,mul_assoc,right_inv,mul_one,left_inv]

def GaussianShape (Q : Measure E) :=
  ∃ (B : E ≃ₗ[ℝ] E) (c : ℝ), Law (gaussV (roundOp 1) c) ((center Q).map B)

theorem gaussian_maximum (h : finiteLaw Q) {S : E ≃ₗ[ℝ] E}
    (hs : S.toLinearMap.IsPositive) (hc : Moments (center Q) S.toLinearMap.toContinuousLinearMap) :
    power Q ≤ rootDet S.toLinearMap ∧
      (power Q = rootDet S.toLinearMap → GaussianShape Q) := by
  obtain ⟨A,ha,he⟩ := factor hs
  obtain ⟨hf,hp⟩ := center_entropy h
  let B := A.symm.toLinearMap.toContinuousLinearMap
  haveI : IsProbabilityMeasure ((center Q).map A.symm) :=
    (Measure.isProbabilityMeasure_map_iff B.continuous.measurable.aemeasurable).mpr inferInstance
  have hm := mapped_covariance (P := center Q) hc B
  rw [whiten_cov ha he] at hm
  have hu : (∫ x, ‖x‖^2 ∂(center Q).map A.symm) = (finrank ℝ E : ℝ) := by
    change (∫ x, ‖x‖^2 ∂(center Q).map B) = _
    rw [hm.total]
    exact LinearMap.trace_id ℝ E
  have hb := standard_entropy_max (hf.linear A.symm) hu
  have hw := scale_power hf ha he
  rw [hp] at hw
  refine ⟨hw.symm.le.trans ?_,fun hE => ?_⟩
  · simpa using mul_le_mul_of_nonneg_right hb.1 (root_pos hs).le
  have hG : power ((center Q).map A.symm) = 1 :=
    mul_right_cancel₀ (root_pos hs).ne' (by simpa using hw.trans hE)
  obtain ⟨c,hc⟩ := hb.2 hG
  exact ⟨A.symm,c,hc⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.center_entropy, ``Reverse.whiten_cov, ``Reverse.gaussian_maximum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
