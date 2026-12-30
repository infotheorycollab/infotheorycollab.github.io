import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCurvatureExpectation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCloudCurvature
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationUniqueness
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations

open MeasureTheory Set Filter
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Strict increase of the expected log-capacity gap in the eigenvalue.
Only the dominating squared gain needs a first moment assumption. -/
theorem gaussian_gain_gap_strictMono (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁)
    (ho : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂) :
    StrictMonoOn (fun a : ℝ =>
      (∫ s, Real.log (1+s*a) ∂μ₁) - ∫ s, Real.log (1+s*a) ∂μ₂) (Ici 0) := by
  intro b hb a ha hba
  have hm₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hs₁ hs₂ hm₁ ho).1
  let T := fun (μ : Measure ℝ) (t : ℝ) => ∫ s, min s t ∂μ
  let K := fun (x t : ℝ) => x^2/(1+x*t)^2
  let F := fun (x t : ℝ) => K x t * T μ₁ t - K x t * T μ₂ t
  have rep (x : ℝ) (hx : 0 ≤ x) :
      IntegrableOn (F x) (Ioi 0) ∧
      (∫ s, Real.log (1+s*x) ∂μ₁) - (∫ s, Real.log (1+s*x) ∂μ₂) =
        ∫ t in Ioi (0 : ℝ), F x t := by
    obtain ⟨hi, he⟩ := gaussian_gain_curvature_expectation μ₁ hm₁ hs₁ hx
    obtain ⟨hj, hf⟩ := gaussian_gain_curvature_expectation μ₂ hm₂ hs₂ hx
    refine ⟨hi.sub hj, ?_⟩
    simp_rw [mul_comm _ x]
    rw [he, hf, ← integral_sub hi hj]
    <;> rfl
  have cont (μ : Measure ℝ) (hs : ∀ᵐ s ∂μ, 0 ≤ s) (hm : Integrable id μ) :
      Continuous (fun t : ℝ => T μ (max t 0)) := by
    refine continuous_of_dominated (F := fun t s : ℝ => min s (max t 0))
      (fun _ => by fun_prop) (fun t => ?_) hm (.of_forall fun _ => by fun_prop)
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (le_min h (le_max_right t 0))]
    exact min_le_left _ _
  have hk (t : ℝ) (ht : 0 < t) : 0 < K a t - K b t := by
    simpa only [K, mul_comm t a, mul_comm t b] using
      gaussian_cloud_curvature_pos hb hba ht.le
  have eq (t : ℝ) : F a t - F b t = (K a t - K b t) * (T μ₁ t - T μ₂ t) := by
    unfold F
    ring
  obtain ⟨hi, he⟩ := rep a ha
  obtain ⟨hj, hf⟩ := rep b hb
  change (∫ s, Real.log (1+s*b) ∂μ₁) - (∫ s, Real.log (1+s*b) ∂μ₂) <
    (∫ s, Real.log (1+s*a) ∂μ₁) - (∫ s, Real.log (1+s*a) ∂μ₂)
  rw [he, hf, ← sub_pos, ← integral_sub hi hj]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] F a - F b := by
    have hpos : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ∈ Ioi (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [hpos] with t ht
    change 0 ≤ F a t - F b t
    rw [eq]
    exact mul_nonneg (hk t ht).le (sub_nonneg.mpr (ho t ht))
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hi.sub hj)).mpr
  · let U := Ioi (0 : ℝ) ∩ {t | T μ₂ (max t 0) < T μ₁ (max t 0)}
    have hu : IsOpen U := isOpen_Ioi.inter (isOpen_lt (cont μ₂ hs₂ hm₂) (cont μ₁ hs₁ hm₁))
    obtain ⟨t, ht, hgap⟩ := positive_truncation_gap_of_distinct μ₁ μ₂ hs₁ hs₂ ho hne
    have hm : 0 < volume U :=
      hu.measure_pos volume ⟨t, ht, by simpa only [mem_setOf_eq, max_eq_left ht.le, T] using hgap⟩
    refine hm.trans_le (measure_mono ?_)
    intro x hx
    have h : 0 < x := hx.1
    have hgap' : T μ₂ x < T μ₁ x := by simpa only [mem_setOf_eq, max_eq_left h.le] using hx.2
    refine ⟨?_, h⟩
    change F a x - F b x ≠ 0
    rw [eq]
    exact (mul_pos (hk x h) (sub_pos.mpr hgap')).ne'


open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_gap_strictMono).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_gap_strictMono depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
