import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LinearNeighborhood
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.GaussianCharacteristic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory Module Real ProbabilityTheory Weak Ent
open scoped RealInnerProductSpace ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q P W : Measure E} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] [IsProbabilityMeasure W]

/-- The least singular value in its variational form on the unit sphere. -/
def minimumStretch (A : E ≃ₗ[ℝ] E) : ℝ :=
  sInf ((fun x => ‖A x‖) '' Metric.sphere 0 1)

theorem minimumStretch_inverse (A : E ≃ₗ[ℝ] E) :
    minimumStretch A = ‖A.symm.toLinearMap.toContinuousLinearMap‖⁻¹ := by
  let B := A.symm.toLinearMap.toContinuousLinearMap
  let t := ‖B‖
  have ht : 0 < t := norm_pos_iff.mpr (positive_equiv_ne_zero A.symm)
  obtain ⟨x,hx⟩ := exists_norm_eq E (zero_le_one : (0:ℝ) ≤ 1)
  have hx' : x ∈ Metric.sphere (0:E) 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hx
  let U := (fun x => ‖A x‖) '' Metric.sphere 0 1
  have hne : U.Nonempty := ⟨‖A x‖,x,hx',rfl⟩
  have hb : BddBelow U := ⟨0,fun y ⟨v,_,he⟩ => he ▸ norm_nonneg (A v)⟩
  have hlow : t⁻¹ ≤ minimumStretch A := by
    apply le_csInf hne
    rintro _ ⟨v,hv,rfl⟩
    have hu : ‖v‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hv
    have hl := B.le_opNorm (A v)
    change ‖A.symm (A v)‖ ≤ t * ‖A v‖ at hl
    rw [A.symm_apply_apply,hu] at hl
    exact (inv_le_iff_one_le_mul₀' ht).mpr hl
  refine le_antisymm ?_ hlow
  have hs : 0 < minimumStretch A := (inv_pos.mpr ht).trans_le hlow
  have hlower (v : E) : minimumStretch A * ‖v‖ ≤ ‖A v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    let w := ‖v‖⁻¹ • v
    have hv' := norm_pos_iff.mpr hv
    have hw : ‖w‖ = 1 := by
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv'.le),inv_mul_cancel₀ hv'.ne']
    have hm : ‖A w‖ ∈ U := ⟨w,by simpa [Metric.mem_sphere,dist_eq_norm] using hw,rfl⟩
    have hle := csInf_le hb hm
    change minimumStretch A ≤ ‖A w‖ at hle
    unfold w at hle
    rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv'.le)] at hle
    exact (le_div_iff₀ hv').mp (by simpa [div_eq_mul_inv,mul_comm] using hle)
  have hinv : t ≤ (minimumStretch A)⁻¹ := by
    refine B.opNorm_le_bound (inv_nonneg.mpr hs.le) fun y => ?_
    have hy := hlower (B y)
    change minimumStretch A * ‖B y‖ ≤ ‖A (A.symm y)‖ at hy
    rw [A.apply_symm_apply] at hy
    have hdiv : ‖B y‖ ≤ ‖y‖ / minimumStretch A :=
      (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hy)
    simpa [div_eq_mul_inv,mul_comm] using hdiv
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hs) ht).mpr hinv

theorem large_linear_neighborhood (h : courtade E) (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : finiteLaw W) {S : E ≃ₗ[ℝ] E} (hs : S.toLinearMap.IsPositive)
    (hc : Moments (center W) S.toLinearMap.toContinuousLinearMap) (hG : ¬ IsGaussian W) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ T : E ≃ₗ[ℝ] E, ‖T.toLinearMap.toContinuousLinearMap‖ ≤ δ →
        0 < rawGap Q P (W.map T)) ∧
      (∀ A : E ≃ₗ[ℝ] E, δ⁻¹ ≤ minimumStretch A →
        0 < rawGap (Q.map A) (P.map A) W) := by
  obtain ⟨δ,hδ,hsmall⟩ := linear_neighborhood_positive h hq hp hw hs hc
    (fun hg => hG (gaussian_shape_isGaussian hg))
  refine ⟨δ,hδ,hsmall,fun A hA => ?_⟩
  rw [minimumStretch_inverse] at hA
  have hN : 0 < ‖A.symm.toLinearMap.toContinuousLinearMap‖ :=
    norm_pos_iff.mpr (positive_equiv_ne_zero A.symm)
  have hsrc := hsmall A.symm ((inv_le_inv₀ hδ hN).mp hA)
  have hmA := A.toContinuousLinearEquiv.continuous.measurable
  have hmB := A.symm.toContinuousLinearEquiv.continuous.measurable
  have hb : (W.map A.symm).map A = W := by
    rw [Measure.map_map (show Measurable (A : E → E) from hmA)
      (show Measurable (A.symm : E → E) from hmB)]
    simp only [Function.comp_def,LinearEquiv.apply_symm_apply,Measure.map_id']
  have hlin := gap_linear_equiv hq hp (hw.linear A.symm) A
  rw [hb] at hlin
  rw [hlin]
  exact mul_pos (sq_pos_of_pos (detScale_equiv_pos A)) hsrc

open Lean in
run_cmd do
  for n in #[``minimumStretch_inverse, ``large_linear_neighborhood] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
