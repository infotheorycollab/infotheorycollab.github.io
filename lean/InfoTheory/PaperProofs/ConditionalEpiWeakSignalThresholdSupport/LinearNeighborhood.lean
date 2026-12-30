import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GapScaling
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Deficits
import Mathlib.Topology.MetricSpace.Sequences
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


open ContinuousLinearMap

theorem normalize_equiv (A : E ≃ₗ[ℝ] E) :
    ∃ B : E ≃ₗ[ℝ] E, ‖B.toLinearMap.toContinuousLinearMap‖ = 1 ∧
      ‖A.toLinearMap.toContinuousLinearMap‖ • B.toLinearMap = A.toLinearMap := by
  let T := A.toLinearMap.toContinuousLinearMap
  let t := ‖T‖
  have ht : 0 < t := norm_pos_iff.mpr (positive_equiv_ne_zero A)
  let V := t⁻¹ • T
  have hdet : V.toLinearMap.det ≠ 0 := by
    rw [show V.toLinearMap = t⁻¹ • T.toLinearMap from rfl,LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht.ne')) A.isUnit_det'.ne_zero
  obtain ⟨B,hB⟩ := linearEquiv_of_det hdet
  have he : B.toLinearMap.toContinuousLinearMap = V := ContinuousLinearMap.coe_injective hB
  refine ⟨B,?_,?_⟩
  · rw [he,show V = t⁻¹ • T from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
    exact inv_mul_cancel₀ ht.ne'
  rw [hB,show V.toLinearMap = t⁻¹ • T.toLinearMap from rfl,smul_smul]
  change (t*t⁻¹) • A.toLinearMap = _
  rw [mul_inv_cancel₀ ht.ne',one_smul]

/-- An equivalent neighborhood formulation of the determinant-normalized
lower limit, including sequences with unbounded condition numbers. -/
theorem linear_neighborhood (h : isotropic E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hr : r < power (Q ∗ P) * (rootDet S.toLinearMap - power W)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E ≃ₗ[ℝ] E, ‖A.toLinearMap.toContinuousLinearMap‖ ≤ δ →
      r < rawGap Q P (W.map A) / detScale A.toLinearMap.toContinuousLinearMap := by
  by_contra! hn
  have hbad (i : ℕ) := hn (1/((i:ℝ)+1)) (by positivity)
  choose A hA hbad using hbad
  let t (i : ℕ) := ‖(A i).toLinearMap.toContinuousLinearMap‖
  have ht (i : ℕ) : 0 < t i := norm_pos_iff.mpr (positive_equiv_ne_zero (A i))
  have hlim : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨squeeze_zero (fun i => (ht i).le) hA tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun i => ht i⟩
  choose B hB hnorm using fun i => normalize_equiv (A i)
  have hR (i : ℕ) : (A i).toLinearMap.toContinuousLinearMap =
      t i • (B i).toLinearMap.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    exact (hnorm i).symm
  have hS (i : ℕ) : (B i).toLinearMap.toContinuousLinearMap ∈ Metric.sphere 0 1 := by
    simpa [Metric.mem_sphere,dist_eq_norm] using hB i
  obtain ⟨T,hT,k,hk,hTk⟩ := (isCompact_sphere (0 : E →L[ℝ] E) 1).tendsto_subseq hS
  have hT₀ : T ≠ 0 := by
    intro hz
    simp [hz] at hT
  have hv := linear_ray_limit h hq hp hw hs hc (B ∘ k) hTk
    (fun i => (hB (k i)).le) hT₀ (hlim.comp hk.tendsto_atTop) hr
  obtain ⟨i,hi⟩ := hv.exists
  change detScale (B (k i)).toLinearMap.toContinuousLinearMap * r <
    commonGap Q P (W.map (B (k i))) (t (k i)) at hi
  have he := raw_eq_scaled (Q := Q) (P := P) (hw.linear (B (k i))) (ht (k i))
  rw [scale_normalized_map W (A (k i)) (B (k i)) (hnorm (k i))] at he
  have hf := (div_le_iff₀ (detScale_equiv_pos (A (k i)))).mp (hbad (k i))
  rw [hR (k i),detScale_smul_pos _ (ht (k i)),he] at hf
  have hle : commonGap Q P (W.map (B (k i))) (t (k i)) ≤
      detScale (B (k i)).toLinearMap.toContinuousLinearMap * r := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (ht (k i)))
    convert hf using 1 <;> ring
  exact (not_lt_of_ge hle) hi

theorem linear_neighborhood_positive (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    {W : Measure E} [IsProbabilityMeasure W] (hw : finiteLaw W)
    {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) (hn : ¬ GaussianShape W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E ≃ₗ[ℝ] E, ‖A.toLinearMap.toContinuousLinearMap‖ ≤ δ →
      0 < rawGap Q P (W.map A) := by
  obtain ⟨hW,hG⟩ := gaussian_maximum hw hs hc
  have hlt := lt_of_le_of_ne hW (fun he => hn (hG he))
  have hpos := mul_pos (power_pos (Q ∗ P)) (sub_pos.mpr hlt)
  obtain ⟨δ,hδ,h⟩ := linear_neighborhood (extend_scalar h) hq hp hw hs hc hpos
  refine ⟨δ,hδ,fun A hA => ?_⟩
  exact (div_pos_iff_of_pos_right (detScale_equiv_pos A)).mp (h A hA)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.normalize_equiv, ``Reverse.linear_neighborhood, ``Reverse.linear_neighborhood_positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
