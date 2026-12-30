import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Reduce a full-line inverse cosine integral to its positive band. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- The full-line cosine integral of an even spectrum supported on two
reflected bands is twice its positive-band integral. -/
theorem even_cosine_integral_eq_twice_band (φ : ℝ → ℝ) (heven : ∀ x, φ (-x) = φ x)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hzero : ∀ s : ℝ, 0 < s → s ∉ Icc l u → φ s = 0) (r : ℝ) :
    (∫ s : ℝ, φ s * cos (s*r)) = 2 * ∫ s in l..u, φ s * cos (s*r) := by
  let g : ℝ → ℝ := fun s => φ s * cos (s*r)
  have hg (s : ℝ) : g |s| = g s := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg hs]
      simp only [g, heven, neg_mul, cos_neg]
  have hfull : (∫ s : ℝ, g s) = 2 * ∫ s in Ioi (0 : ℝ), g s := by
    have he : (∫ s : ℝ, g |s|) = ∫ s : ℝ, g s :=
      integral_congr_ae (Filter.Eventually.of_forall hg)
    rw [← he, integral_comp_abs]
  have hband : (∫ s in Ioi (0 : ℝ), g s) = ∫ s in Icc l u, g s := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro s hs
      exact hl.trans_le hs.1
    · intro s hs
      simp only [g, hzero s hs.1 hs.2, zero_mul]
  rw [hfull, hband, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]

run_cmd do
  for declaration in #[``even_cosine_integral_eq_twice_band] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
