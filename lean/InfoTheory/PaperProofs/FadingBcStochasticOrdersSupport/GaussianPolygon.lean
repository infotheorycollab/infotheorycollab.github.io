import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCloudComparison
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCloudContinuity
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCollapseModulus
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTail
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainSlope

open MeasureTheory Set Filter
open scoped NNReal
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def gainLogCapacity (μ : Measure ℝ) (p : ℝ) : ℝ :=
  ∫ s, Real.log (1+s*p) ∂μ

/-- Gaussian polygon in the covariance eigenvalue parametrization. The total
and conditional eigenvalues are listed in descending order. Power can exceed
half the trace because of a nonzero mean. The conditional rate is total
information minus cloud information. -/
def gaussianPolygon (μ₁ μ₂ : Measure ℝ) (p : ℝ) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ a b c d : ℝ,
    0 ≤ c ∧ 0 ≤ d ∧ c ≤ a ∧ d ≤ b ∧ b ≤ a ∧ d ≤ c ∧ a+b ≤ 2*p ∧
    r.2 ≤ gaussianCloudInfo μ₂ a b c d ∧
    r.1+r.2 ≤ gaussianCloudInfo μ₁ a b 0 0 ∧
    r.1+r.2 ≤ gaussianCloudInfo μ₁ a b 0 0 - gaussianCloudInfo μ₁ a b c d +
      gaussianCloudInfo μ₂ a b c d

/-- Small weak-user rate or a uniform cloud deficit on every bounded
power interval. Only the four eigenvalues are needed for compactness. -/
theorem gaussian_cloud_bounded_modulus (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁)
    (ho : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b c d : ℝ, 0 ≤ c → 0 ≤ d → c ≤ a → d ≤ b →
      a+b ≤ 2*M → ε ≤ gaussianCloudInfo μ₂ a b c d →
      δ ≤ gaussianCloudInfo μ₁ a b c d - gaussianCloudInfo μ₂ a b c d := by
  have hm₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hs₁ hs₂ hm₁ ho).1
  let B := fun (μ : Measure ℝ) (x : Fin 4 → ℝ≥0) =>
    gaussianCloudInfo μ (x 0) (x 1) (x 2) (x 3)
  have cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hm : Integrable id μ)
      (hs : ∀ᵐ s ∂μ, 0 ≤ s) : Continuous (B μ) := by
    have he : B μ = (fun x : Fin 4 → ℝ≥0 =>
        ((∫ s, Real.log (1+s*(x 0 : ℝ)) ∂μ) + (∫ s, Real.log (1+s*(x 1 : ℝ)) ∂μ) -
         (∫ s, Real.log (1+s*(x 2 : ℝ)) ∂μ) - (∫ s, Real.log (1+s*(x 3 : ℝ)) ∂μ))/2) := by
      funext x
      exact gaussianCloudInfo_eq μ hm hs (x 0).property (x 1).property (x 2).property (x 3).property
    rw [he]
    exact gaussian_cloud_eigenvalue_continuous μ hm hs
  let K : Set (Fin 4 → ℝ≥0) := Icc 0 (fun _ => (2*M).toNNReal) ∩
    ({x | x 2 ≤ x 0} ∩ {x | x 3 ≤ x 1})
  have hK : IsCompact K := isCompact_Icc.inter_right
    ((isClosed_le (continuous_apply 2) (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 3) (continuous_apply 1)))
  have hstrict (x) (hx : x ∈ K) (hb : 0 < B μ₂ x) : 0 < B μ₁ x - B μ₂ x :=
    sub_pos.mpr ((gaussianCloudInfo_order μ₁ μ₂ hs₁ hs₂ hm₁ ho hne
      (x 2).property (x 3).property hx.2.1 hx.2.2).2 hb)
  have h₂ := cont μ₂ hm₂ hs₂
  obtain ⟨δ,hδ,hmin⟩ := compact_positive_cloud_deficit hK h₂
    ((cont μ₁ hm₁ hs₁).sub h₂) hstrict hε
  refine ⟨δ,hδ,?_⟩
  intro a b c d hc hd hca hdb ht hb
  let x : Fin 4 → ℝ≥0 := ![⟨a,hc.trans hca⟩, ⟨b,hd.trans hdb⟩, ⟨c,hc⟩, ⟨d,hd⟩]
  have hx : x ∈ K := by
    refine ⟨⟨fun i => bot_le, ?_⟩, hca, hdb⟩
    intro i
    change x i ≤ (2*M).toNNReal
    apply NNReal.coe_le_coe.mp
    apply le_trans _ (Real.le_coe_toNNReal _)
    fin_cases i
    · change a ≤ 2*M
      linarith only [ht,hd,hdb]
    · change b ≤ 2*M
      linarith only [ht,hc,hca]
    · change c ≤ 2*M
      linarith only [ht,hca,hd,hdb]
    · change d ≤ 2*M
      linarith only [ht,hdb,hc,hca]
  exact hmin x hx hb

open Lean in
run_cmd do
  for decl in [``gainLogCapacity, ``gaussianPolygon, ``gaussian_cloud_bounded_modulus] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
