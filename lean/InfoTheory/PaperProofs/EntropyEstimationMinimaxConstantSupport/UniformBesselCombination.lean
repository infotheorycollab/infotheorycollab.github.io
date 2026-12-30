import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselRemainder
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Draft: one rational Bessel series order evaluates a finite combination uniformly. -/
open Real Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_bessel_combination_uniform_precision {ι : Type*} (s : Finset ι)
    (b t : ι → ℚ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y : ℚ} (hY : 0 ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ y : ℚ, 0 ≤ y → y ≤ Y →
      |(∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ((∑ i ∈ s, b i*besselRationalPartial (t i*y) M : ℚ) : ℝ)| < ε := by
  let B : ℝ := ∑ i ∈ s, |(b i : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let d : ℝ := ε/(2*(1+B))
  have hd : 0 < d := by dsimp [d]; positivity
  have hdeq : d*(2*(1+B)) = ε := by dsimp [d]; exact div_mul_cancel₀ _ (by positivity)
  have hBd : B*d < ε := by nlinarith
  obtain ⟨M₀,hM₀⟩ := uniform_bessel_rational_remainder hY hd
  refine ⟨M₀, ?_⟩
  intro y hy hyY
  have hi (i : ι) (his : i ∈ s) :
      |besselKernel (t i : ℝ) (y : ℝ)-(besselRationalPartial (t i*y) M₀ : ℝ)| ≤ d := by
    have hnon : 0 ≤ t i*y := mul_nonneg (ht i his).1 hy
    have hle : t i*y ≤ Y := by
      calc
        t i*y ≤ 1*y := mul_le_mul_of_nonneg_right (ht i his).2 hy
        _ = y := one_mul _
        _ ≤ Y := hyY
    obtain ⟨hgeom,hrem⟩ := hM₀ M₀ le_rfl (t i*y) hnon hle
    exact (besselKernel_rational_certificate (t i) y (ht i his).1 hy hgeom).trans hrem.le
  have hsum : |∑ i ∈ s, (b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
      (besselRationalPartial (t i*y) M₀ : ℝ))| ≤ B*d := by
    calc
      _ ≤ ∑ i ∈ s, |(b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
          (besselRationalPartial (t i*y) M₀ : ℝ))| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ s, |(b i : ℝ)| * d := by
        apply Finset.sum_le_sum
        intro i his
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi i his) (abs_nonneg _)
      _ = B*d := by simp [B, Finset.sum_mul]
  have heq : (∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
      ((∑ i ∈ s, b i*besselRationalPartial (t i*y) M₀ : ℚ) : ℝ) =
      ∑ i ∈ s, (b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
        (besselRationalPartial (t i*y) M₀ : ℝ)) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq]
  exact hsum.trans_lt hBd

run_cmd do
  for declaration in #[``finite_bessel_combination_uniform_precision] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
