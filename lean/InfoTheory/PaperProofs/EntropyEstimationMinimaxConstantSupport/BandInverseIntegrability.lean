import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseDecay
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseEnvelope

/-! Evenness and weighted integrability of inverse cosine bands. -/

open MeasureTheory Real Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem bandInverse_even (l u : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    bandInverse l u f (-r) = bandInverse l u f r := by
  unfold bandInverse
  simp only [mul_neg, cos_neg]

/-- The existing six-derivative decay bound gives finite mass and second
moment for the actual inverse band function. -/
theorem bandInverse_weighted_integrable {l u : ℝ} (hlu : l ≤ u) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (he : ∀ j : ℕ, j < 6 → iteratedDeriv j f l = 0 ∧ iteratedDeriv j f u = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hb : ∀ j : ℕ, j ≤ 6 → ∀ x ∈ Icc l u, |iteratedDeriv j f x| ≤ ε) :
    Integrable (fun r : ℝ => (1+r^2) * |bandInverse l u f r|) := by
  let C := (u-l)*ε/π
  have hC : 0 ≤ C := by unfold C; positivity
  have hE := inverseEnvelope_integrable.const_mul C
  have hc : Continuous (fun r : ℝ => (1+r^2) * |bandInverse l u f r|) :=
    (by fun_prop : Continuous (fun r : ℝ => 1+r^2)).mul (bandInverse_continuous l u f hf.continuous).abs
  apply hE.mono' hc.aestronglyMeasurable
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1+r^2) * |bandInverse l u f r|)]
  have hd := bandInverse_decay hlu f hf he hε hb r
  calc
    (1+r^2) * |bandInverse l u f r| ≤
        (1+r^2) * (C * (if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = C * ((1+r^2)*(if |r| ≤ 1 then 1 else |r|⁻¹ ^ 6)) := by ring

run_cmd do
  for declaration in #[``bandInverse_even, ``bandInverse_weighted_integrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
