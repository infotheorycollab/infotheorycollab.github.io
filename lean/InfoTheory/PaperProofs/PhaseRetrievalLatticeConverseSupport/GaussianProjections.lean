module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The adjoint of an isometric embedding sends a standard Gaussian to a standard Gaussian. -/
theorem stdGaussian_map_adjoint_isometry (f : F →ₗᵢ[ℝ] E) :
    (stdGaussian E).map f.toContinuousLinearMap.adjoint = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  have H : charFun ((stdGaussian E).map f.toContinuousLinearMap.adjoint) t =
      charFun (stdGaussian E) (f t) := by
    rw [charFun_apply, charFun_apply, integral_map]
    · simp only [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
    · exact f.toContinuousLinearMap.adjoint.continuous.aemeasurable
    · fun_prop
  rw [H, charFun_stdGaussian, charFun_stdGaussian, f.norm_map]

/-- Orthogonal projection onto a fixed real subspace preserves the standard normalization. -/
theorem stdGaussian_map_orthogonalProjection (V : Submodule ℝ E) :
    (stdGaussian E).map V.orthogonalProjectionOnto = stdGaussian V := by
  have h : V.subtypeₗᵢ.toContinuousLinearMap.adjoint = V.orthogonalProjectionOnto := by
    ext x : 1
    exact ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      rfl
  rw [← h]
  exact stdGaussian_map_adjoint_isometry V.subtypeₗᵢ

/-- A constant conditional pushforward identifies the joint law as a product.
    In the sequential QR construction the previous columns form the first factor. -/
theorem map_prod_of_ae_fiber_law {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] (μ : Measure X) (ν : Measure Y)
    (ρ : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {f : X → U} {g : X × Y → V} (hf : Measurable f) (hg : Measurable g)
    (hρ : ∀ᵐ x ∂μ, ν.map (fun y => g (x, y)) = ρ) :
    (μ.prod ν).map (fun q => (f q.1, g q)) = (μ.map f).prod ρ := by
  have hm : Measurable (fun q : X × Y => (f q.1, g q)) := hf.comp measurable_fst |>.prodMk hg
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht)),
    Measure.prod_prod, Measure.map_apply hf hs]
  calc
    _ = ∫⁻ x, (f ⁻¹' s).indicator (fun _ => ρ t) x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with x hx
      by_cases H : f x ∈ s
      · have heq : Prod.mk x ⁻¹' (fun q => (f q.1, g q)) ⁻¹' (s ×ˢ t) =
          (fun y => g (x, y)) ⁻¹' t := by ext y; simp [H]
        have hmeas : Measurable (fun y => g (x, y)) := hg.comp (measurable_const.prodMk measurable_id)
        rw [heq, ← Measure.map_apply hmeas ht, hx]
        simp [H]
      · have heq : Prod.mk x ⁻¹' (fun q => (f q.1, g q)) ⁻¹' (s ×ˢ t) = ∅ := by
          ext y
          simp [H]
        simp [heq, H]
    _ = _ := by rw [lintegral_indicator (hf hs), lintegral_const, Measure.restrict_apply_univ, mul_comm]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
