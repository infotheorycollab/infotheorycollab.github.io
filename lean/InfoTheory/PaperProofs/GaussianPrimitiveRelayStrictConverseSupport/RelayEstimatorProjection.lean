import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! An observation-dependent conditional mean attains the square-integrable estimation risk. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The conditional mean has an observation-measurable version and minimizes squared risk
among observation-measurable estimators with finite risk. -/
theorem conditionalMean_minimizes_sqError {Ω O E : Type*} [mΩ : MeasurableSpace Ω] [mO : MeasurableSpace O]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} (hX : MemLp X 2 μ)
    {obs : Ω → O} (hObs : Measurable obs) :
    let m := mO.comap obs
    ∃ est : O → E, StronglyMeasurable est ∧ (est ∘ obs) = μ[X | m] ∧
      Integrable (fun p => ‖X p - est (obs p)‖ ^ 2) μ ∧
      ∀ g : O → E, StronglyMeasurable g → Integrable (fun p => ‖X p - g (obs p)‖ ^ 2) μ →
        (∫ p, ‖X p - est (obs p)‖ ^ 2 ∂μ) ≤ ∫ p, ‖X p - g (obs p)‖ ^ 2 ∂μ := by
  let m := mO.comap obs
  have hm : m ≤ mΩ := hObs.comap_le
  let _ : Fact (m ≤ mΩ) := ⟨hm⟩
  let X₂ := hX.toLp X
  let P := (condExpL2 E ℝ hm X₂ : Lp E 2 μ)
  let ce := μ[X | m]
  have hP : P =ᵐ[μ] ce := hX.condExpL2_ae_eq_condExp hm
  have hCe : MemLp ce 2 μ := MemLp.ae_eq hP (Lp.memLp P)
  have hCeMeas : StronglyMeasurable[m] ce := stronglyMeasurable_condExp
  obtain ⟨est, hEstMeas, hEst⟩ := hCeMeas.exists_eq_measurable_comp
  have hEstAe : P =ᵐ[μ] est ∘ obs := hP.trans (Filter.Eventually.of_forall (congrFun hEst))
  have hiEst : Integrable (fun p => ‖X p - est (obs p)‖ ^ 2) μ := by
    have hE : MemLp (est ∘ obs) 2 μ := MemLp.ae_eq (Filter.Eventually.of_forall (congrFun hEst)) hCe
    exact (memLp_two_iff_integrable_sq_norm (hX.sub hE).aestronglyMeasurable).mp (hX.sub hE)
  refine ⟨est, hEstMeas, hEst.symm, hiEst, ?_⟩
  intro g hGMeas hiG
  have hLoss : MemLp (fun p => X p - g (obs p)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (hX.aestronglyMeasurable.sub (hGMeas.comp_measurable hObs).aestronglyMeasurable)).mpr hiG
  have hG : MemLp (g ∘ obs) 2 μ := by
    have hDiff : X - (fun p => X p - g (obs p)) = g ∘ obs := funext fun p => sub_sub_cancel _ _
    rw [← hDiff]
    exact hX.sub hLoss
  let g₂ := hG.toLp (g ∘ obs)
  have hObsSub : @Measurable Ω O m mO obs := measurable_iff_comap_le.mpr le_rfl
  have hGsub : AEStronglyMeasurable[m] (g₂ : Ω → E) μ :=
    (hGMeas.comp_measurable hObsSub).aestronglyMeasurable.congr hG.coeFn_toLp.symm
  have hPsub : AEStronglyMeasurable[m] (P : Ω → E) μ := aestronglyMeasurable_condExpL2 hm X₂
  have hDiffSub : AEStronglyMeasurable[m] (P - g₂ : Lp E 2 μ) μ :=
    (hPsub.sub hGsub).congr (Lp.coeFn_sub P g₂).symm
  have hOrth : ⟪X₂ - P, P - g₂⟫_ℝ = 0 := by
    have hInner : ⟪P, P - g₂⟫_ℝ = ⟪X₂, P - g₂⟫_ℝ := inner_condExpL2_eq_inner_fun hm X₂ (P - g₂) hDiffSub
    rw [inner_sub_left, hInner, sub_self]
  have eEst : (∫ p, ‖X p - est (obs p)‖ ^ 2 ∂μ) = ‖X₂ - P‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (X₂ - P), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub X₂ P, hX.coeFn_toLp, hEstAe] with p hSub hx hEstp
    rw [real_inner_self_eq_norm_sq, hSub, Pi.sub_apply, hx, hEstp]
    rfl
  have eG : (∫ p, ‖X p - g (obs p)‖ ^ 2 ∂μ) = ‖X₂ - g₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (X₂ - g₂), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub X₂ g₂, hX.coeFn_toLp, hG.coeFn_toLp] with p hSub hx hg
    rw [real_inner_self_eq_norm_sq, hSub, Pi.sub_apply, hx, hg]
    rfl
  rw [eEst, eG]
  rw [show X₂ - g₂ = (X₂ - P) + (P - g₂) by abel, norm_add_sq_real, hOrth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
