import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Joint deterministic codebook selection and the vanishing leakage budget. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem measure_above_triple_mean {C : Type*} [MeasurableSpace C]
    (μ : Measure C) (f : C → ℝ) (hf : Integrable f μ) (hn : ∀ c, 0 ≤ f c) :
    μ {c | 3 * (∫ x, f x ∂μ) < f c} ≤ ENNReal.ofReal (1 / 3) := by
  let a := ∫ x, f x ∂μ
  have ha : 0 ≤ a := integral_nonneg hn
  rcases ha.eq_or_lt with ha₀ | haPos
  · have hf₀ := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hf).mp ha₀.symm
    have hgood : ∀ᵐ c ∂μ, ¬ 3 * a < f c := by
      filter_upwards [hf₀] with c hc
      change f c = 0 at hc
      simp [ha₀.symm, hc]
    have hzero : μ {c | 3 * a < f c} = 0 := by
      simpa only [ae_iff, not_not] using hgood
    rw [hzero]
    exact bot_le
  · have hc : 0 < 3 * a := by positivity
    have hi := hf.div_const (3 * a)
    have h := hi.measure_le_integral (Eventually.of_forall fun c =>
      div_nonneg (hn c) hc.le) (s := {c | 3 * a < f c}) (fun c h =>
        (le_div_iff₀ hc).mpr ((one_mul (3 * a)).trans_le (show 3 * a < f c from h).le))
    rw [integral_div] at h
    change μ {c | 3 * a < f c} ≤ ENNReal.ofReal (a / (3 * a)) at h
    simpa only [show a / (3 * a) = 1 / 3 by field_simp [haPos.ne']] using h

/-- One deterministic codebook simultaneously achieves the two separate
three-times-ensemble-mean bounds, including zero mean in either criterion. -/
theorem exists_codebook_error_and_tv {C : Type*} [MeasurableSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ] (error tv : C → ℝ)
    (he : Integrable error μ) (ht : Integrable tv μ)
    (he₀ : ∀ c, 0 ≤ error c) (ht₀ : ∀ c, 0 ≤ tv c) :
    ∃ c, error c ≤ 3 * (∫ x, error x ∂μ) ∧ tv c ≤ 3 * (∫ x, tv x ∂μ) := by
  by_contra h
  let badError := {c | 3 * (∫ x, error x ∂μ) < error c}
  let badTV := {c | 3 * (∫ x, tv x ∂μ) < tv c}
  have hcover : badError ∪ badTV = Set.univ := by
    refine Set.eq_univ_of_forall fun c => ?_
    by_cases hc : c ∈ badError
    · exact Or.inl hc
    · exact Or.inr (lt_of_not_ge fun hgood => h ⟨c, le_of_not_gt hc, hgood⟩)
  have hmass := (measure_union_le (μ := μ) badError badTV).trans
    (add_le_add (measure_above_triple_mean μ error he he₀)
      (measure_above_triple_mean μ tv ht ht₀))
  rw [hcover, measure_univ, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hmass
  have hmass' : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 3 + 1 / 3) := by
    simpa only [ENNReal.ofReal_one] using hmass
  have hcontra := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 3 + 1 / 3)).mp hmass'
  linarith

/-- The manuscript's selected-codebook entropy budget vanishes under the
exponential TV and linear log-message-size bounds. Entropy is in nats. -/
theorem secrecy_budget_tendsto_zero (δ L : ℕ → ℝ) (β R : ℝ)
    (hβ : 0 < β)
    (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ : ∀ᶠ n in atTop, δ n ≤ 21 * Real.exp (-(n : ℝ) * β))
    (hL₀ : ∀ n, 0 ≤ L n) (hL : ∀ᶠ n in atTop, L n ≤ (n : ℝ) * R) :
    Tendsto (fun n => Real.binEntropy (δ n) + δ n * L n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hn
  have hexp : Tendsto (fun n : ℕ => (21 : ℝ) * Real.exp (-(n : ℝ) * β)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hneg.atBot_mul_const hβ)).const_mul (21 : ℝ)
    simpa using h
  have hδlim := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hexp (Eventually.of_forall hδ₀) hδ
  have hmul : Tendsto (fun n : ℕ => δ n * L n) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ =>
        (21 * R) * ((n : ℝ) * Real.exp (-(n : ℝ) * β))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β hβ).comp
        hn).const_mul (21 * R)
      simpa only [Function.comp_apply, Real.rpow_one, mul_zero, neg_mul, mul_comm β] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall fun n => mul_nonneg (hδ₀ n) (hL₀ n)
    · filter_upwards [hδ, hL] with n hd hl
      calc δ n * L n ≤ (21 * Real.exp (-(n : ℝ) * β)) * ((n : ℝ) * R) :=
            mul_le_mul hd hl (hL₀ n) (by positivity)
        _ = _ := by ring
  have hb := (Real.binEntropy_continuous.continuousAt (x := (0 : ℝ))).tendsto.comp hδlim
  simpa only [Function.comp_apply, Real.binEntropy_zero, zero_add] using hb.add hmul

open Lean in
run_cmd do
  for result in #[``exists_codebook_error_and_tv, ``secrecy_budget_tendsto_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
