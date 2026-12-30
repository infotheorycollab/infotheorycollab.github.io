import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.ReverseDegraded
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.DegradedSide
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.SatoConverse
import Lean.Util.CollectAxioms

/-! The local capacity converses on both sides of degradation on the operational model. -/

open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- Theorem 1, converse. The fourth-order upper remainder holds on both sides
of the reverse-degraded line for both operational secrecy capacities. -/
theorem operational_reverse_degraded_converse (secrecy : Secrecy) {P Q τ : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    let V := V_param P Q
    let w := w_param P Q
    let D := D_param τ
    ∃ (δ₀ K : ℝ), 0 < δ₀ ∧ 0 ≤ K ∧ ∀ d : ℝ, |d| ≤ δ₀ →
      (capacity secrecy .unrestricted P Q τ d).toReal ≤
        (V / 2) * (d ^ 2 / D + 2 * w * τ ^ 2 * d ^ 3 / D ^ 2) + K * d ^ 4 := by
  refine theorem1_converse_of_sato hP hQ hτ0 hτ1
    (fun d => (capacity secrecy .unrestricted P Q τ d).toReal) ?_
  intro d k hkt
  have hWeak := real_weak_capacity_le_sato_ktau .unrestricted hP hQ hτ0 hkt (d := d)
  cases secrecy
  · exact hWeak
  · have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (weak_capacity_le_sato_ktau .unrestricted hP hQ hτ0 hkt (d := d))
    exact (ENNReal.toReal_mono hFinite (strong_capacity_le_weak .unrestricted P Q τ d)).trans hWeak

/-- Theorem 4(2), the three explicit upper estimates for the operational weak capacity. -/
theorem operational_degraded_upper_bounds {P Q τ d : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    let c := (capacity .weak .unrestricted P Q τ d).toReal
    let A := 1 + S_param P Q + 2 * Q * d + Q * d ^ 2
    let V := V_param P Q
    let w := w_param P Q
    let S := S_param P Q
    (∀ β : ℝ, |1 + β * d| < τ →
      c ≤ L_rate P Q τ d + (1 / 2) * Real.log (1 +
        d ^ 2 * (V * (1 + S) + S * (β + w) ^ 2 + 2 * Q * β * (1 + β) * d +
          Q * β ^ 2 * d ^ 2) / (A * (τ ^ 2 - (1 + β * d) ^ 2)))) ∧
    c ≤ L_rate P Q τ d + (1 / 2) * Real.log (1 + d ^ 2 * Q * (1 + P) / ((τ ^ 2 - 1) * A)) ∧
    (|1 - w * d| < τ → c ≤ L_rate P Q τ d + (1 / 2) * Real.log (1 +
      d ^ 2 * (V * (1 + S) - 2 * V * w * d + Q * w ^ 2 * d ^ 2) /
        (A * (τ ^ 2 - (1 - w * d) ^ 2)))) := by
  have hτ0 : 0 < τ := zero_lt_one.trans hτ
  have hsato : SatoUpperBound (capacity .weak .unrestricted P Q τ d).toReal P Q τ d := by
    intro ρ k hlo hhi
    exact real_weak_capacity_le_sato .unrestricted hP hQ hτ0.le hlo hhi (fun h => by linarith)
  refine ⟨fun β hβ => theorem4_part2_beta_of_sato hP hQ hτ hsato hβ,
    theorem4_part2_fixed_of_sato hP hQ hτ hsato,
    fun hd => theorem4_part2_opt_of_sato hP hQ hτ hsato hd⟩

/-- The degraded-line Sato converse appearing in Proposition 1, with the same
operational capacity as the helper-genie erratum. -/
theorem operational_degraded_line_sato {P Q τ : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hτ : 1 < τ) :
    (capacity .weak .unrestricted P Q τ 0).toReal ≤
      C (S_param P Q) - C (S_param P Q / τ ^ 2) := by
  have h := (operational_degraded_upper_bounds hP hQ hτ (d := 0)).2.1
  simpa [L_rate, S_param] using h

open Lean in
run_cmd do
  for decl in [``operational_reverse_degraded_converse, ``operational_degraded_upper_bounds,
      ``theorem4_quadratic_gap_coefficient_min, ``theorem4_part2_beta_asymp,
      ``operational_degraded_line_sato] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
