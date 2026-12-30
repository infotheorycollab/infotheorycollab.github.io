import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianTailOvershoot
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TailSpikeLogMixture
import Mathlib.Analysis.SpecificLimits.Basic

/-! Estimates for the exact mixture coefficients and the posterior
log-likelihood on the positive Gaussian-tail window. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Bounds for the positive-output mixture coefficients. The normalized
rare-component weight is bounded by p/ρ, and the log of its ratio
coefficient differs from −log ρ by at most log 4. -/
theorem tail_spike_coefficient_bounds {ρ p : ℝ}
    (hρ : 0 < ρ) (hρ₂ : ρ ≤ 1/2) (hp : 0 ≤ p) (hpρ : p ≤ ρ) :
    let q := ρ+(1-ρ)*p
    let c := (1-ρ)/q
    0 < c ∧ c*p ≤ p/ρ ∧ |Real.log c + Real.log ρ| ≤ Real.log 4 := by
  let q := ρ+(1-ρ)*p
  let c := (1-ρ)/q
  have hr : 0 < 1-ρ := by linarith
  have hq₁ : ρ ≤ q := le_add_of_nonneg_right (mul_nonneg hr.le hp)
  have hq : 0 < q := hρ.trans_le hq₁
  have hq₂ : q ≤ 2*ρ := by
    dsimp [q]
    nlinarith only [hpρ, mul_nonneg hρ.le hp]
  have hc : 0 < c := div_pos hr hq
  have hb₁ : 1/4 ≤ c*ρ := by
    dsimp [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    nlinarith only [hq₂, mul_nonneg hρ.le (show 0 ≤ 1/2-ρ by linarith)]
  have hb₂ : c*ρ ≤ 1 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith only [hq₁, sq_nonneg ρ]
  refine ⟨hc, ?_, ?_⟩
  · have d := (le_div_iff₀ hρ).mpr hb₂
    exact (mul_le_mul_of_nonneg_right d hp).trans_eq (show 1/ρ*p=p/ρ by ring)
  · rw [← Real.log_mul hc.ne' hρ.ne', abs_le]
    constructor
    · have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) hb₁
      rw [Real.log_div one_ne_zero (by norm_num : (4:ℝ) ≠ 0), Real.log_one, zero_sub] at hl
      exact hl
    · exact (Real.log_nonpos (mul_nonneg hc.le hρ.le) hb₂).trans
        (Real.log_nonneg (by norm_num))

/-- The positive-output weight tends to zero after removing the
sub-threshold background component. The ratio coefficient is strictly
positive and its log differs from the paper's leading exponent by a
uniform constant. -/
theorem tail_spike_coefficients_eventually {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ᶠ Δ : ℝ in atTop,
      let ρ := Real.exp (-(β*Δ^2/2))
      let p := standardGaussianTail Δ
      let c := (1-ρ)/(ρ+(1-ρ)*p)
      0 < c ∧ 0 ≤ c*p ∧ c*p ≤ 1/2 ∧
        |Real.log c-β*Δ^2/2| ≤ Real.log 4 := by
  let a : ℝ := max (2/β) (2/(1-β))
  filter_upwards [eventually_ge_atTop (max 1 a)] with Δ hΔ
  have hΔ₁ : 1 ≤ Δ := (le_max_left _ _).trans hΔ
  have hΔ₀ : 0 ≤ Δ := by linarith
  have hΔa : a ≤ Δ := (le_max_right _ _).trans hΔ
  have hs : Δ ≤ Δ^2 := by nlinarith only [mul_nonneg hΔ₀ (sub_nonneg.mpr hΔ₁)]
  have hsmall {t : ℝ} (ht : 0 < t) (ha : 2/t ≤ a) :
      Real.exp (-(t*Δ^2/2)) ≤ 1/2 := by
    have hh := (div_le_iff₀ ht).mp (ha.trans (hΔa.trans hs))
    have hex : Real.exp (-(t*Δ^2/2)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hn : (-1:ℝ) ≤ Real.log (1/2) := by
      rw [Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), Real.log_one, zero_sub]
      linarith
    exact hex.trans ((Real.exp_le_exp.mpr hn).trans_eq (Real.exp_log (by norm_num)))
  let ρ := Real.exp (-(β*Δ^2/2))
  let p := standardGaussianTail Δ
  let c := (1-ρ)/(ρ+(1-ρ)*p)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₂ : ρ ≤ 1/2 := hsmall hβ₀ (le_max_left _ _)
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hupper : p ≤ Real.exp (-Δ^2/2) := by
    simpa only [max_eq_left hΔ₀] using standard_gaussian_tail_upper Δ
  have hratio : p/ρ ≤ 1/2 := calc
    _ ≤ Real.exp (-Δ^2/2) / ρ := div_le_div_of_nonneg_right hupper hρ.le
    _ = Real.exp (-((1-β)*Δ^2/2)) := by
      dsimp [ρ]
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ 1/2 := hsmall (sub_pos.mpr hβ₁) (le_max_right _ _)
  have hpρ : p ≤ ρ := by
    apply (div_le_one hρ).mp
    linarith
  obtain ⟨hc, hcp, hl⟩ := tail_spike_coefficient_bounds hρ hρ₂ hp hpρ
  refine ⟨hc, mul_nonneg hc.le hp, hcp.trans hratio, ?_⟩
  rw [show Real.log ρ = -(β*Δ^2/2) from Real.log_exp _, ← sub_eq_add_neg] at hl
  exact hl

/-- Once the coefficient bounds hold, the normalized log likelihood is
close to the positive part of β−(x/Δ)² whenever the posterior threshold
argument x is nonnegative. -/
theorem tail_spike_posterior_log_error {Δ β α c x : ℝ}
    (hΔ : 0 < Δ) (hx : 0 ≤ x) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1/2) (hc : 0 < c)
    (hl : |Real.log c - β*Δ^2/2| ≤ Real.log 4) :
    |Real.log (1-α+c*standardGaussianTail x)/(Δ^2/2) - max (β-(x/Δ)^2) 0| ≤
      (Real.log 2+Real.log 4+3/2+|Real.log (Real.sqrt (2*Real.pi))|+x)/(Δ^2/2) := by
  let D := Δ^2/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < standardGaussianTail x :=
    lt_of_lt_of_le (by positivity) (standard_gaussian_tail_lower hx)
  have hs : (Real.log c + Real.log (standardGaussianTail x))/D-(β-(x/Δ)^2) =
      ((Real.log c-β*Δ^2/2)+(Real.log (standardGaussianTail x)+x^2/2))/D := by
    dsimp [D]
    field_simp [hΔ.ne'] <;> ring
  have h := tail_spike_normalized_log_mixture_error
    (D := D) (z := β-(x/Δ)^2) hα₀ hα₁ hc hr hD
  rw [hs, abs_div, abs_of_pos hD] at h
  refine h.trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hD.le
  have herr := standard_gaussian_log_tail_error hx
  linarith only [abs_add_le (Real.log c - β*Δ^2/2)
    (Real.log (standardGaussianTail x)+x^2/2), hl, herr]

open Lean in
run_cmd do
  for result in #[``tail_spike_coefficient_bounds, ``tail_spike_coefficients_eventually,
      ``tail_spike_posterior_log_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
