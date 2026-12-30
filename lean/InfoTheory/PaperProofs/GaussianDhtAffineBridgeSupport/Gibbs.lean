import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! # Gibbs' inequality with a nonnegative test density -/

open MeasureTheory InformationTheory Set Filter Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- Gibbs' inequality. For a nonnegative `ν`-integrable `g` that is positive `μ`-almost
everywhere, `∫ log g dμ ≤ D(μ ‖ ν) + log ∫ g dν`. -/
theorem integral_log_le_klDiv_add_log {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞)
    {g : Ω → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g ν)
    (hgpos : ∀ᵐ x ∂μ, 0 < g x) (hlog : Integrable (fun x => log (g x)) μ) :
    0 < ∫ x, g x ∂ν ∧
      ∫ x, log (g x) ∂μ ≤ (klDiv μ ν).toReal + log (∫ x, g x ∂ν) := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hkl
  let Z := ∫ x, g x ∂ν
  have hZ : 0 < Z := by
    refine lt_of_le_of_ne (integral_nonneg hg0) fun h => ?_
    have h0 := (integral_eq_zero_iff_of_nonneg hg0 hgi).mp h.symm
    have h1 := hac.ae_le h0
    have : ∀ᵐ x ∂μ, False := by
      filter_upwards [h1, hgpos] with x hx hx'
      simp only [Pi.zero_apply] at hx
      exact absurd hx hx'.ne'
    exact this.exists.elim fun _ h => h
  refine ⟨hZ, ?_⟩
  let ρ : Ω → ℝ := fun x => (μ.rnDeriv ν x).toReal
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hρpos : ∀ᵐ x ∂μ, 0 < ρ x := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top μ ν)] with x h1 h2
    exact ENNReal.toReal_pos h1.ne' h2.ne
  let h : Ω → ℝ := fun x => g x / (Z * ρ x)
  have hhm : Measurable h := hgm.div (hρm.const_mul Z)
  have hh0 : ∀ x, 0 ≤ h x := fun x => div_nonneg (hg0 x) (mul_nonneg hZ.le ENNReal.toReal_nonneg)
  have hbound : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ 1 := by
    rw [← lintegral_rnDeriv_mul hac hhm.ennreal_ofReal.aemeasurable]
    calc ∫⁻ x, μ.rnDeriv ν x * ENNReal.ofReal (h x) ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal (g x / Z) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
          rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          change ρ x * (g x / (Z * ρ x)) ≤ g x / Z
          rcases eq_or_lt_of_le (show 0 ≤ ρ x from ENNReal.toReal_nonneg) with h0 | h0
          · rw [← h0]; simpa using div_nonneg (hg0 x) hZ.le
          · apply le_of_eq; field_simp
      _ = ENNReal.ofReal (∫ x, g x / Z ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal (hgi.div_const Z)
            (ae_of_all _ fun x => div_nonneg (hg0 x) hZ.le)).symm
      _ = 1 := by rw [integral_div]; change ENNReal.ofReal (Z / Z) = 1; rw [div_self hZ.ne']; simp
  have hhi : Integrable h μ :=
    ⟨hhm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hh0)]; exact lt_of_le_of_lt hbound (by simp)⟩
  have hh1 : ∫ x, h x ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hhm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hbound)
  have hpt : ∀ᵐ x ∂μ, log (g x) - log Z - llr μ ν x ≤ h x - 1 := by
    filter_upwards [hgpos, hρpos] with x h1 h2
    have h3 : 0 < h x := div_pos h1 (mul_pos hZ h2)
    have h4 := log_le_sub_one_of_pos h3
    have h5 : log (h x) = log (g x) - (log Z + log (ρ x)) := by
      change log (g x / (Z * ρ x)) = _
      rw [log_div h1.ne' (mul_pos hZ h2).ne', log_mul hZ.ne' h2.ne']
    have h6 : llr μ ν x = log (ρ x) := rfl
    rw [h6]; linarith
  have hint : ∫ x, (log (g x) - log Z - llr μ ν x) ∂μ ≤ ∫ x, (h x - 1) ∂μ :=
    integral_mono_ae ((hlog.sub (integrable_const _)).sub hllr) (hhi.sub (integrable_const _)) hpt
  have e1 : ∫ x, (log (g x) - log Z - llr μ ν x) ∂μ =
      ∫ x, (log (g x) - log Z) ∂μ - ∫ x, llr μ ν x ∂μ :=
    integral_sub (hlog.sub (integrable_const _)) hllr
  rw [e1, integral_sub hlog (integrable_const _), integral_sub hhi (integrable_const _)] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith

/-- The Donsker–Varadhan lower bound. -/
theorem integral_le_klDiv_add_log_exp {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞)
    {f : Ω → ℝ} (hfm : Measurable f) (hfi : Integrable f μ)
    (hexp : Integrable (fun x => exp (f x)) ν) :
    ∫ x, f x ∂μ ≤ (klDiv μ ν).toReal + log (∫ x, exp (f x) ∂ν) := by
  have h := (integral_log_le_klDiv_add_log hkl (g := fun x => exp (f x)) hfm.exp
    (fun x => (exp_pos _).le) hexp (ae_of_all _ fun x => exp_pos _) (by simpa using hfi)).2
  simpa using h

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
