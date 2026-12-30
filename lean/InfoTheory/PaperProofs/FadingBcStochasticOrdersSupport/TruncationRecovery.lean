import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.Truncations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! Recovery of nonnegative gain laws from truncated means. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private noncomputable def recoveryRamp (a h s : ℝ) := (min s (a+h)-min s a)/h

private theorem recoveryRamp_bounds {a h s : ℝ} (hh : 0 < h) :
    recoveryRamp a h s ∈ Icc 0 1 := by
  unfold recoveryRamp
  constructor
  · exact div_nonneg (sub_nonneg.mpr (min_le_min_left _ (by linarith))) hh.le
  · rw [div_le_one hh]
    rcases le_total s a with hs | hs
    · rw [min_eq_left hs, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right hs]
      linarith [min_le_right s (a+h)]

private theorem recovery_min_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ s ∂μ, 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s : ℝ => min s a) μ := by
  apply Integrable.of_bound (by fun_prop) a
  filter_upwards [hs] with s hs
  rw [Real.norm_of_nonneg (le_min hs ha)]
  exact min_le_right _ _

/-- Right difference quotients of the actual truncation profile recover the
strict survival probability, including atoms at the threshold. -/
theorem truncation_profile_right_derivative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ s ∂μ, 0 ≤ s) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ =>
      ((∫ s, min s (a + 1 / ((n : ℝ)+1)) ∂μ) - (∫ s, min s a ∂μ)) /
         (1 / ((n : ℝ)+1))) atTop (𝓝 ((μ (Ioi a)).toReal)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) (s : ℝ) := recoveryRamp a (δ n) s
  let G := (Ioi a).indicator (fun _ : ℝ => (1 : ℝ))
  have hpoint (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (G s)) := by
    apply tendsto_const_nhds.congr'
    by_cases h : a < s
    · have hsmall : ∀ᶠ n in atTop, δ n < s-a := hlim.eventually_lt_const (by linarith)
      filter_upwards [hsmall] with n hn
      have he : a+δ n ≤ s := by linarith
      have hs' : a ≤ s := h.le
      simp [F, recoveryRamp, G, indicator_apply, h, min_eq_right he, min_eq_right hs',
        (hδ n).ne']
    · apply Eventually.of_forall
      intro n
      have hs' : s ≤ a := le_of_not_gt h
      have he : s ≤ a+δ n := by linarith [hδ n]
      simp [F, recoveryRamp, G, indicator_apply, h, min_eq_left he, min_eq_left hs']
  have hG : (∫ s, G s ∂μ) = (μ (Ioi a)).toReal := by
    simp [G, integral_indicator measurableSet_Ioi, Measure.real, smul_eq_mul]
  have hD : Tendsto (fun n => ∫ s, F n s ∂μ) atTop (𝓝 ((μ (Ioi a)).toReal)) := by
    rw [← hG]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ (fun s => ?_)) (ae_of_all _ hpoint)
    · exact (show Continuous (F n) by unfold F recoveryRamp; fun_prop).aestronglyMeasurable
    · have hb := recoveryRamp_bounds (a := a) (s := s) (hδ n)
      simpa [F, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  apply hD.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [F,recoveryRamp,δ]
  rw [integral_div, integral_sub (recovery_min_integrable μ hs (by positivity))
    (recovery_min_integrable μ hs ha)]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``truncation_profile_right_derivative).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "truncation_profile_right_derivative depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
