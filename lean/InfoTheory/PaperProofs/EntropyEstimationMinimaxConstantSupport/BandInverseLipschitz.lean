import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.InverseDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Explicit spatial modulus for finite lower-certificate quadrature. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A uniform bound on the spectrum and its band gives an explicit global
Lipschitz bound for its inverse cosine integral. -/
theorem bandInverse_lipschitz_bound {l u M B : ℝ} (hlu : l ≤ u)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ s ∈ Icc l u, |f s| ≤ M)
    (hradius : ∀ s ∈ Icc l u, |s| ≤ B) (r t : ℝ) :
    |bandInverse l u f r - bandInverse l u f t| ≤
      ((u-l)*M*B/π)*|r-t| := by
  have hc (z : ℝ) : Continuous (fun s : ℝ => f s * cos (s*z)) :=
    hf.mul (by fun_prop)
  unfold bandInverse
  rw [← sub_div, ← intervalIntegral.integral_sub ((hc r).intervalIntegrable _ _)
    ((hc t).intervalIntegrable _ _), abs_div, abs_of_pos pi_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := l) (b := u) (C := M*B*|r-t|)
    (f := fun s : ℝ => f s*cos (s*r) - f s*cos (s*t))
    (fun s hs => by
      rw [uIoc_of_le hlu] at hs
      have hmem := Ioc_subset_Icc_self hs
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hcos : |cos (s*r) - cos (s*t)| ≤ B*|r-t| := by
        calc
          _ ≤ |s*r-s*t| := Real.abs_cos_sub_cos_le _ _
          _ = |s| * |r-t| := by rw [← mul_sub, abs_mul]
          _ ≤ B*|r-t| := mul_le_mul_of_nonneg_right (hradius s hmem) (abs_nonneg _)
      calc
        _ ≤ M*(B*|r-t|) := mul_le_mul (hbound s hmem) hcos (abs_nonneg _) hM
        _ = M*B*|r-t| := by ring)
  have h' : |∫ s in l..u, (f s*cos (s*r) - f s*cos (s*t))| ≤
      (u-l)*(M*B*|r-t|) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlu), mul_comm] using h
  calc
    _ ≤ ((u-l)*(M*B*|r-t|))/π := div_le_div_of_nonneg_right h' pi_pos.le
    _ = _ := by ring

run_cmd do
  for declaration in #[``bandInverse_lipschitz_bound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
