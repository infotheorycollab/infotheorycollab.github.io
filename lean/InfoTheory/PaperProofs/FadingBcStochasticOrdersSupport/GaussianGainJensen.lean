import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent

open MeasureTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Gaussian capacity is at most log(1+p E[S]); uses the nonnegative
finite-mean gain law and the pointwise supporting tangent. -/
theorem gaussian_gain_capacity_le_log_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) {p : ℝ} (hp : 0 ≤ p) :
    (∫ s, Real.log (1+s*p) ∂μ) ≤ Real.log (1+(∫ s, s ∂μ)*p) := by
  let m := ∫ s, s ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hpos
  let c := p/(1+p*m)
  have hi : Integrable (fun s : ℝ => Real.log (1+p*m) + c*(s-m)) μ :=
    (integrable_const _).add ((hμ.sub (integrable_const m)).const_mul c)
  have hbound := integral_mono_ae (gaussian_gain_log_integrable μ hμ hpos hp) hi
    (hpos.mono fun s hs => by
      have hh := gaussian_log_tangent hp hs hm
      simpa only [mul_comm s p] using hh)
  have hsub : Integrable (fun s : ℝ => s-m) μ := by
    convert hμ.sub (integrable_const m) using 1
    funext s
    rfl
  have he : (∫ s, Real.log (1+p*m) + c*(s-m) ∂μ) = Real.log (1+p*m) := by
    rw [integral_add (integrable_const _) (hsub.const_mul c),
      integral_const, integral_const_mul]
    have hs : (∫ s, s-m ∂μ) = 0 := by
      change (∫ s, id s - m ∂μ) = 0
      rw [integral_sub hμ (integrable_const m), integral_const]
      simp [m]
    rw [hs]
    simp
  rw [he] at hbound
  simpa only [mul_comm p m] using hbound

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_capacity_le_log_mean).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_capacity_le_log_mean depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
