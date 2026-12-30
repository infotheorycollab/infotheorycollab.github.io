import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RateExpansion

/-! First-order normalization of the binary coding rate on shell weights. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

/-- At square-root shell weights, the dispersion and logarithmic terms do
not contribute to the first-order rate, including at zero dispersion. -/
theorem binary_rate_sqrt_limit (D V ε a : ℝ) (w : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, 1 ≤ w n)
    (hscale : Tendsto (fun n => (w n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => binaryRate D V ε (w n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 (a*D)) := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n => (w n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    have h := hscale.mul (tendsto_inv_atTop_zero.comp hroot)
    simpa only [Function.comp_apply, ← div_eq_mul_inv, div_div, ← pow_two,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_zero] using h
  have hsqrt : Tendsto (fun n => Real.sqrt (w n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hdiv
    change Tendsto (fun n => Real.sqrt ((w n : ℝ)/(n : ℝ))) atTop (𝓝 (Real.sqrt 0)) at h
    have he (n : ℕ) : Real.sqrt ((w n : ℝ)/(n : ℝ)) =
        Real.sqrt (w n : ℝ)/Real.sqrt (n : ℝ) := Real.sqrt_div (Nat.cast_nonneg _) _
    simpa only [he, Real.sqrt_zero] using h
  have hlog : Tendsto (fun n => Real.log (w n : ℝ)/Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have hub := hsqrt.const_mul (2 : ℝ)
    rw [mul_zero] at hub
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    · filter_upwards [hw] with n hn
      have hp : (1 : ℝ) ≤ w n := by exact_mod_cast hn
      exact div_nonneg (Real.log_nonneg hp) (Real.sqrt_nonneg _)
    · filter_upwards [hw] with n hn
      have hp : (0 : ℝ) < w n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
      rw [Real.log_sqrt hp.le] at h
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h := ((hscale.const_mul D).add
    (hsqrt.const_mul (Real.sqrt V * InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv (1-ε)))).add
    (hlog.const_mul (if 0 < V then (1 : ℝ)/2 else 0))
  convert h using 1
  · funext n
    unfold binaryRate
    ring
  · simp [mul_comm]

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``binary_rate_sqrt_limit
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "binary_rate_sqrt_limit depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
