import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationRecovery

/-! Uniqueness and strict separation for nonnegative gain truncation profiles. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Equality of every nonnegative truncated mean determines the gain law,
without any first-moment hypothesis. -/
theorem nonnegative_gain_law_eq_of_truncation_profile (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) (hν : ∀ᵐ s ∂ν, 0 ≤ s)
    (hprofile : ∀ t ≥ 0, (∫ s, min s t ∂μ) = ∫ s, min s t ∂ν) : μ = ν := by
  have hsurv (a : ℝ) (ha : 0 ≤ a) : μ (Ioi a) = ν (Ioi a) := by
    have h1 := truncation_profile_right_derivative μ hμ ha
    have h2 := truncation_profile_right_derivative ν hν ha
    have heq : (fun n : ℕ =>
      ((∫ s, min s (a + 1 / ((n : ℝ)+1)) ∂μ) - (∫ s, min s a ∂μ)) /
        (1 / ((n : ℝ)+1))) = (fun n : ℕ =>
      ((∫ s, min s (a + 1 / ((n : ℝ)+1)) ∂ν) - (∫ s, min s a ∂ν)) /
        (1 / ((n : ℝ)+1))) := by
      funext n
      rw [hprofile _ (by positivity), hprofile _ ha]
    rw [heq] at h1
    have hr := tendsto_nhds_unique h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hr
  apply Measure.ext_of_Iic μ ν
  intro a
  by_cases ha : 0 ≤ a
  · have he := hsurv a ha
    have hmμ := measure_compl (μ := μ) (measurableSet_Ioi : MeasurableSet (Ioi a)) (measure_ne_top μ _)
    have hmν := measure_compl (μ := ν) (measurableSet_Ioi : MeasurableSet (Ioi a)) (measure_ne_top ν _)
    calc
      μ (Iic a) = 1 - μ (Ioi a) := by simpa using hmμ
      _ = 1 - ν (Ioi a) := by rw [he]
      _ = ν (Iic a) := by simpa using hmν.symm
  · have ha' : a < 0 := lt_of_not_ge ha
    have hzeroμ : μ (Iic a) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hμ.mono fun s hs hsa => by
      have : s ≤ a := hsa
      linarith)
    have hzeroν : ν (Iic a) = 0 := measure_eq_zero_iff_ae_notMem.mpr (hν.mono fun s hs hsa => by
      have : s ≤ a := hsa
      linarith)
    rw [hzeroμ,hzeroν]

/-- Distinct ordered gain laws have a strictly positive truncation gap at
some positive threshold. -/
theorem positive_truncation_gap_of_distinct (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hμ₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (horder : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂) :
    ∃ t > 0, (∫ s, min s t ∂μ₂) < ∫ s, min s t ∂μ₁ := by
  by_contra hn
  push_neg at hn
  apply hne
  apply nonnegative_gain_law_eq_of_truncation_profile μ₁ μ₂ hμ₁ hμ₂
  intro t ht
  by_cases htp : 0 < t
  · exact le_antisymm (hn t htp) (horder t htp)
  · have ht0 : t = 0 := by linarith
    subst t
    have he₁ : (∫ s, min s 0 ∂μ₁) = 0 := by
      have := integral_congr_ae (hμ₁.mono fun s hs => min_eq_right hs)
      simpa using this
    have he₂ : (∫ s, min s 0 ∂μ₂) = 0 := by
      have := integral_congr_ae (hμ₂.mono fun s hs => min_eq_right hs)
      simpa using this
    rw [he₁,he₂]

open Lean in
run_cmd do
  for decl in #[``nonnegative_gain_law_eq_of_truncation_profile, ``positive_truncation_gap_of_distinct] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
