import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.StrictGap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ReverseFinite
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


theorem positive_equiv_ne_zero (S : E ≃ₗ[ℝ] E) :
    S.toLinearMap.toContinuousLinearMap ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  intro he
  apply hv
  exact S.injective (by simpa using congrArg (fun A : E →L[ℝ] E => A v) he)

theorem finite_deficits (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {J K : E →ₗ[ℝ] E} (hj : fisherMatrix Q J) (hk : fisherMatrix P K)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) :
    power W ≤ rootDet S.toLinearMap ∧
    power (Q ∗ P) ≤ power Q * power P * rootDet (J+K) ∧
    rootDet S.toLinearMap * rootDet (J+K) ≤
      LinearMap.trace ℝ E (S.toLinearMap * (J+K)) / finrank ℝ E ∧
    ∀ r < gain (power Q * power P) (power (Q ∗ P)) (power W) S.toLinearMap (J+K),
      ∀ᶠ t in 𝓝[>] (0:ℝ), r ≤ commonGap Q P W t := by
  have hM := gaussian_maximum hw hs hc
  obtain ⟨A,ha,hA⟩ := sum_equiv hq hp hj hk
  have hJ : (J+K).IsPositive := hA ▸ ha
  refine ⟨hM.1,determinant_bound h hq hp hj hk,(spectral_gap hs hJ S.surjective).1,?_⟩
  intro r hr
  have hpos := S.toLinearMap.isPositive_toContinuousLinearMap_iff.mpr hs
  obtain ⟨hqJ,heq⟩ := hj.test hpos
  obtain ⟨hpK,hep⟩ := hk.test hpos
  have hT := uniform_slope (W := fun _ : Unit => W) hp hq (fun _ => hw)
    (fun _ => hc) (tail_limit (center_second W hw.2)) (fun _ _ => le_rfl)
    hpos (positive_equiv_ne_zero S) heq.ge hep.ge (fun _ => le_rfl) (r := r) (by
      rw [← map_add,← mul_add]
      exact hr)
  exact hT.mono fun _ h => h ()

theorem strict_of_nongaussian (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap)
    (hn : ¬ GaussianShape W) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < commonGap Q P W t := by
  obtain ⟨hM,he⟩ := gaussian_maximum hw hs hc
  have hg := lt_of_le_of_ne hM (fun hEq => hn (he hEq))
  have hf := uniform_strict (W := fun _ : Unit => W) (extend_scalar h) hp hq
    (fun _ => hw) hs (fun _ => hc) (tail_limit (center_second W hw.2))
    (fun _ _ => le_rfl) (sub_pos.mpr hg) (fun _ => le_rfl)
  exact hf.mono fun _ hv => hv ()

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.positive_equiv_ne_zero, ``Reverse.finite_deficits, ``Reverse.strict_of_nongaussian] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
