import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LinearNeighborhood
import Mathlib.Data.EReal.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Filter Weak Ent
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P W : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure W]

theorem determinant_normalized_liminf (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : finiteLaw W) {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) :
    (↑(power (Q ∗ P) * (rootDet S.toLinearMap - power W)) : EReal) ≤
      liminf (fun A : E ≃ₗ[ℝ] E => (↑(rawGap Q P (W.map A) /
        detScale A.toLinearMap.toContinuousLinearMap) : EReal))
      (Filter.comap (fun A : E ≃ₗ[ℝ] E => ‖A.toLinearMap.toContinuousLinearMap‖) (𝓝[>] 0)) := by
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hbad
  obtain ⟨δ,hδ,hd⟩ := linear_neighborhood (extend_scalar h) hq hp hw hs hc
    (EReal.coe_lt_coe_iff.mp hr')
  refine (not_lt_of_ge ?_) hr
  rw [liminf_eq]
  apply le_sSup
  refine eventually_comap.mpr ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht A hA
  have ht' : t < δ := ht
  exact EReal.coe_le_coe_iff.mpr (hd A (hA ▸ ht'.le)).le

open Lean in
run_cmd do
  for ax in ← collectAxioms ``determinant_normalized_liminf do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
