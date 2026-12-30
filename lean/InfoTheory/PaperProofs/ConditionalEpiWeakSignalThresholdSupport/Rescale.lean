import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyPower
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherMap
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

theorem factor {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap.IsPositive ∧ A.toLinearMap * A.toLinearMap = S.toLinearMap := by
  obtain ⟨R,hr,he⟩ := positive_root hs
  have hi : Function.Injective R := by
    intro x y hx
    apply S.injective
    change S.toLinearMap x = S.toLinearMap y
    rw [← he,Module.End.mul_apply,Module.End.mul_apply,hx]
  exact ⟨LinearEquiv.ofBijective R ⟨hi,LinearMap.surjective_of_injective hi⟩,hr,he⟩

theorem scale_power (hq : finiteLaw Q) {A S : E ≃ₗ[ℝ] E} (ha : A.toLinearMap.IsPositive)
    (he : A.toLinearMap * A.toLinearMap = S.toLinearMap) :
    power (Q.map A.symm) * rootDet S.toLinearMap = power Q := by
  have hp : (A.symm.toLinearMap).IsPositive := ha.toLinearMap_symm
  have hd : |A.symm.toLinearMap.det| ^ (2 / (finrank ℝ E : ℝ)) =
      rootDet A.symm.toLinearMap ^ 2 := by
    rw [abs_of_nonneg (det_nonneg hp),rootDet,← Real.rpow_mul_natCast (det_nonneg hp)]
    push_cast
    ring_nf
  rw [power_linear hq,hd,← he,root_mul ha ha, mul_assoc,← sq,← mul_pow,root_inv ha,one_pow,mul_one]

/-- Scalar reverse EPI with extended Fisher information encoded by finite upper bounds.
If either information is infinite there are no such bounds. -/
def isotropic (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ∀ (X Y : Measure E) [IsProbabilityMeasure X] [IsProbabilityMeasure Y],
    finiteLaw X → finiteLaw Y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    CR.fisher X (ContinuousLinearMap.id ℝ E) ≤ ENNReal.ofReal a →
    CR.fisher Y (ContinuousLinearMap.id ℝ E) ≤ ENNReal.ofReal b →
    power (X ∗ Y) ≤ power X * power Y * ((a+b) / finrank ℝ E)

theorem anisotropic (hc : isotropic E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : CR.fisher Q S.toLinearMap.toContinuousLinearMap ≤ ENNReal.ofReal a)
    (hy : CR.fisher P S.toLinearMap.toContinuousLinearMap ≤ ENNReal.ofReal b) :
    rootDet S.toLinearMap * power (Q ∗ P) ≤ power Q * power P * ((a+b) / finrank ℝ E) := by
  obtain ⟨A,hr,he⟩ := factor hs
  have hm := A.symm.toContinuousLinearEquiv.continuous.measurable
  have : IsProbabilityMeasure (Q.map A.symm) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map A.symm) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hu := pull_fisher Q A hr.isSymmetric
  have hv := pull_fisher P A hr.isSymmetric
  rw [he] at hu hv
  have h := hc _ _ (hq.linear A.symm) (hp.linear A.symm) a b ha hb (hu.trans hx) (hv.trans hy)
  rw [← map_sum] at h
  rw [← scale_power (hq.conv hp) hr he,← scale_power hq hr he,← scale_power hp hr he]
  convert mul_le_mul_of_nonneg_right h (sq_nonneg (rootDet S.toLinearMap)) using 1 <;> ring

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.factor, ``Reverse.scale_power, ``Reverse.anisotropic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
