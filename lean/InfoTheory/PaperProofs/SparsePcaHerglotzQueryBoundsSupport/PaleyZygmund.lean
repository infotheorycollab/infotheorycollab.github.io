import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The Paley--Zygmund inequality in the squared form `(E V - t)^2 ≤ E V^2 · P(V > t)`. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

theorem paley_zygmund {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} (hV0 : ∀ ω, 0 ≤ V ω) (hVm : Measurable V) (hi : Integrable V μ)
    (hi2 : Integrable (fun ω => V ω ^ 2) μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < ∫ ω, V ω ∂μ) :
    (∫ ω, V ω ∂μ - t) ^ 2 ≤ (∫ ω, V ω ^ 2 ∂μ) * μ.real {ω | t < V ω} := by
  set A : Set Ω := {ω | t < V ω} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hVm
  set e := ∫ ω, V ω ∂μ - t with he
  have he0 : 0 < e := by rw [he]; linarith
  set m2 := ∫ ω, V ω ^ 2 ∂μ
  set P := μ.real A
  -- `E V ≤ t + E[V 1_A]`
  have hsplit : ∫ ω, V ω ∂μ ≤ t + ∫ ω, A.indicator V ω ∂μ := by
    have h := integral_add_compl hAm hi
    have hc : ∫ ω in Aᶜ, V ω ∂μ ≤ t := by
      calc ∫ ω in Aᶜ, V ω ∂μ ≤ ∫ ω in Aᶜ, t ∂μ := by
            apply setIntegral_mono_on hi.integrableOn (integrable_const t).integrableOn hAm.compl
            intro ω hω; simpa [hA] using hω
        _ = μ.real Aᶜ * t := by simp [smul_eq_mul]
        _ ≤ 1 * t := by
            apply mul_le_mul_of_nonneg_right _ ht0
            exact measureReal_le_one
        _ = t := one_mul t
    rw [← h, integral_indicator hAm]
    linarith
  -- pointwise AM-GM: `V 1_A ≤ V^2/(2λ) + λ 1_A / 2`
  have hamgm : ∀ lam : ℝ, 0 < lam →
      ∫ ω, A.indicator V ω ∂μ ≤ m2 / (2 * lam) + lam / 2 * P := by
    intro lam hlam
    have hint1 : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hAm
    have hint : Integrable (fun ω => V ω ^ 2 / (2 * lam) + lam / 2 * A.indicator 1 ω) μ :=
      (hi2.div_const _).add (hint1.const_mul _)
    calc ∫ ω, A.indicator V ω ∂μ
        ≤ ∫ ω, (V ω ^ 2 / (2 * lam) + lam / 2 * A.indicator 1 ω) ∂μ := by
          apply integral_mono (hi.indicator hAm) hint
          intro ω
          by_cases hω : ω ∈ A
          · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
            rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (V ω - lam)]
          · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
            exact div_nonneg (sq_nonneg _) (by positivity)
      _ = m2 / (2 * lam) + lam / 2 * P := by
          rw [integral_add (hi2.div_const _) (hint1.const_mul _), integral_div,
            integral_const_mul, integral_indicator_one hAm]
  by_cases hP : P = 0
  · -- then `E[V 1_A] = 0`, contradicting `e > 0`
    exfalso
    have hzero : ∫ ω, A.indicator V ω ∂μ = 0 := by
      rw [integral_indicator hAm]
      apply setIntegral_measure_zero
      simpa [P, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hP
    linarith
  · have hP0 : 0 < P := lt_of_le_of_ne measureReal_nonneg (Ne.symm hP)
    have h := hamgm (e / P) (div_pos he0 hP0)
    have h2 : e ≤ m2 / (2 * (e / P)) + e / P / 2 * P := by linarith
    have h3 : e / P / 2 * P = e / 2 := by field_simp
    rw [h3] at h2
    have h4 : e / 2 ≤ m2 / (2 * (e / P)) := by linarith
    rw [le_div_iff₀ (by positivity)] at h4
    have : e / 2 * (2 * (e / P)) = e ^ 2 / P := by field_simp
    rw [this, div_le_iff₀ hP0] at h4
    linarith

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
