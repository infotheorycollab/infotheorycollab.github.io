import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! Cubic drift for a nonnegative coordinate with an integrable envelope for
its one-step change. The arrival and service laws may depend on the state. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- The exact linear-in-increment term controls the leading conditional
drift. The remaining terms are bounded by an envelope for the increments. -/
theorem cubic_increment_bound {U : Type*} [MeasurableSpace U] [DiscreteMeasurableSpace U]
    (ν : Measure U) [IsProbabilityMeasure ν] (Δ H : U → ℝ)
    (hH : ∀ u, 1 ≤ H u) (hΔ : ∀ u, |Δ u| ≤ H u)
    (h3 : Integrable (fun u => H u ^ 3) ν) (q : ℝ) (hq : 0 ≤ q)
    (hnext : ∀ u, 0 ≤ q + Δ u) :
    Integrable (fun u => (q + Δ u) ^ 3) ν ∧
    (∫ u, (q + Δ u) ^ 3 ∂ν) - q ^ 3 ≤
      3 * q ^ 2 * (∫ u, Δ u ∂ν) +
        3 * q * (∫ u, H u ^ 2 ∂ν) + ∫ u, H u ^ 3 ∂ν := by
  have h0 (u : U) : 0 ≤ H u := (by norm_num : (0 : ℝ) ≤ 1).trans (hH u)
  have hiΔ : Integrable Δ ν := by
    apply h3.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun u => by
      rw [Real.norm_eq_abs]
      exact (hΔ u).trans (by simpa using pow_le_pow_right₀ (hH u) (show 1 ≤ 3 by decide))
  have h2 : Integrable (fun u => H u ^ 2) ν := by
    apply h3.mono' Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_right₀ (hH u) (by decide)
  have hi : Integrable (fun u => (q+Δ u)^3) ν := by
    apply (h3.const_mul ((q+1)^3)).mono' Measurable.of_discrete.aestronglyMeasurable
    apply ae_of_all
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnext u) _)]
    change (q+Δ u)^3 ≤ (q+1)^3*H u^3
    rw [← mul_pow]
    apply pow_le_pow_left₀ (hnext u)
    nlinarith only [(le_abs_self (Δ u)).trans (hΔ u),
      mul_nonneg hq (sub_nonneg.mpr (hH u))]
  refine ⟨hi, ?_⟩
  have hlin : Integrable (fun u => (3*q^2)*Δ u) ν := hiΔ.const_mul _
  have hquad : Integrable (fun u => (3*q)*H u^2) ν := h2.const_mul _
  have hsum := ((integrable_const (q^3)).add hlin).add hquad |>.add h3
  have hu (u : U) : (q + Δ u)^3 ≤ q^3 + (3*q^2)*Δ u + (3*q)*H u^2 + H u^3 := by
    obtain ⟨hl, hr⟩ := abs_le.mp (hΔ u)
    have hs := mul_le_mul_of_nonneg_left (sq_le_sq' hl hr) (by positivity : 0 ≤ 3*q)
    have hc := (Odd.pow_le_pow (by decide : Odd 3)).2 hr
    nlinarith only [hs, hc]
  have hle := integral_mono hi hsum hu
  have hlast := integral_add (((integrable_const (q^3)).add hlin).add hquad) h3
  have hmid := integral_add ((integrable_const (q^3)).add hlin) hquad
  simp only [Pi.add_apply] at hle hlast hmid
  rw [hlast, hmid, integral_add (integrable_const (q^3)) hlin, integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hle
  linarith only [hle]

open Lean Elab Command in
run_cmd do
  let n := ``cubic_increment_bound
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
