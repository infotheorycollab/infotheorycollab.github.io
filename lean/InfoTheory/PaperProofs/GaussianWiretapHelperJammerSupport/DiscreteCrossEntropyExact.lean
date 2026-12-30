import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.DiscreteCrossEntropy
import Lean.Util.CollectAxioms

/-! Exact discrete cross entropy, including countably many atoms and infinite entropy. -/

open Filter InformationTheory MeasureTheory
open scoped ENNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

/-- The relative entropy between two discrete distributions is bounded by their
cross entropy in nats. Normalization cancels the linear terms in the divergence. -/
theorem klDiv_le_discrete_crossEntropy {U : Type*} [MeasurableSpace U]
    [Countable U] [MeasurableSingletonClass U]
    (μ ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν ≤ ∫⁻ u, atomSurprisal (ν {u}) ∂μ := by
  let cost : U → ℝ≥0∞ := fun u => atomSurprisal (ν {u})
  have hc : Measurable cost := measurable_of_countable _
  by_cases hCost : (∫⁻ u, cost u ∂μ) = ∞
  · rw [hCost]
    exact le_top
  have hKL : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hCost, ENNReal.one_ne_top⟩) (klDiv_le_discrete_crossEntropy_add_one μ ν)
  obtain ⟨hAC, hInt⟩ := klDiv_ne_top_iff.mp hKL
  have hFinite := ae_lt_top' hc.aemeasurable hCost
  have hBound : ∀ᵐ u ∂μ, llr μ ν u ≤ (cost u).toReal := by
    filter_upwards [hFinite] with u hu
    let r := μ.rnDeriv ν u
    let q := ν {u}
    have hq : q ≠ 0 := by
      intro hq0
      exact hu.ne (by simp [cost, q, atomSurprisal, hq0])
    have hqPos := ENNReal.toReal_pos hq (measure_ne_top ν {u})
    have hqLe : q.toReal ≤ 1 := measureReal_le_one
    have hNeg : 0 ≤ -Real.log q.toReal := neg_nonneg.mpr (Real.log_nonpos hqPos.le hqLe)
    have hProd : r * q = μ {u} := by
      have h := Measure.setLIntegral_rnDeriv hAC {u}
      simpa only [lintegral_singleton, r, q] using h
    have hLe : r.toReal * q.toReal ≤ 1 := by
      rw [← ENNReal.toReal_mul, hProd]
      exact measureReal_le_one
    change Real.log r.toReal ≤ (atomSurprisal q).toReal
    rw [atomSurprisal, ite_eq_right hq, ENNReal.toReal_ofReal hNeg]
    rcases eq_or_lt_of_le (show 0 ≤ r.toReal from ENNReal.toReal_nonneg) with hr | hr
    · simpa only [← hr, Real.log_zero] using hNeg
    · rw [← Real.log_inv]
      apply Real.log_le_log hr
      rwa [inv_eq_one_div, le_div_iff₀ hqPos]
  apply (ENNReal.toReal_le_toReal hKL hCost).mp
  rw [toReal_klDiv_of_measure_eq hAC (by simp), ← integral_toReal hc.aemeasurable hFinite]
  exact integral_mono_ae hInt (integrable_toReal_of_lintegral_ne_top hc.aemeasurable hCost) hBound

open Lean in
run_cmd do
  let decl := ``klDiv_le_discrete_crossEntropy
  let extra := (← Lean.collectAxioms decl).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
