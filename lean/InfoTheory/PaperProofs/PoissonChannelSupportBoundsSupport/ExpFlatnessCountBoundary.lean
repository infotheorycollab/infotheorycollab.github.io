import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessNorms

/-!
# Bounds for both discarded count bands
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The difference of two expectations of a uniformly bounded function is
bounded by the sum of the total masses. -/
theorem abs_integral_difference_le_mass {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {f : ℝ → ℝ} {T M : ℝ}
    (hT : 0 ≤ T) (hM : (μ₁ univ).toReal + (μ₂ univ).toReal ≤ M)
    (hf₁ : ∀ᵐ u ∂μ₁, |f u| ≤ T) (hf₂ : ∀ᵐ u ∂μ₂, |f u| ≤ T) :
    |(∫ u, f u ∂μ₁) - (∫ u, f u ∂μ₂)| ≤ M * T := by
  have h₁ := norm_integral_le_of_norm_le_const
    (μ := μ₁) (f := f) (by simpa only [Real.norm_eq_abs] using hf₁)
  have h₂ := norm_integral_le_of_norm_le_const
    (μ := μ₂) (f := f) (by simpa only [Real.norm_eq_abs] using hf₂)
  simp only [Real.norm_eq_abs, Measure.real_def] at h₁ h₂
  calc
    _ ≤ |∫ u, f u ∂μ₁| + |∫ u, f u ∂μ₂| := abs_sub _ _
    _ ≤ T * (μ₁ univ).toReal + T * (μ₂ univ).toReal := add_le_add h₁ h₂
    _ = ((μ₁ univ).toReal + (μ₂ univ).toReal) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hM hT

/-- Both conjugated sequences have a polynomial small-count envelope and
an exponentially decaying large-count envelope. -/
theorem conjugated_count_boundary_envelopes {B d M : ℝ} {η X Y : ℕ → ℝ}
    (hηlow : ∀ y : ℕ, (y : ℝ) < d * B → η y = 1)
    (hηhigh : ∀ y : ℕ, 4 * B < (y : ℝ) → η y = Real.exp (-(y : ℝ) / 4))
    (hX : ∀ y, |X y| ≤ M)
    (hYlow : ∀ y : ℕ, (y : ℝ) < d * B → |Y y| ≤ M)
    (hYhigh : ∀ y : ℕ, 4 * B < (y : ℝ) → |Y y| ≤ M * Real.exp (-(y : ℝ) / 4)) :
    let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) * X y
    let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) * Y y
    (∀ y : ℕ, (y : ℝ) < d * B → Wm y ^ 2 ≤ M ^ 2 * ((y : ℝ) + 1) ∧
      Wp y ^ 2 ≤ M ^ 2 * ((y : ℝ) + 1)) ∧
    (∀ y : ℕ, 4 * B < (y : ℝ) →
      Wm y ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4)) ∧
      Wp y ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * Real.exp (-(y : ℝ) / 4))) := by
  intro Wm Wp
  have hsquare {x z : ℝ} (h : |x| ≤ z) : x ^ 2 ≤ z ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  constructor
  · intro y hy
    have hw := (centralBinomWeight_pos y).le
    have hwl := centralBinomWeight_le_succ y
    constructor
    · dsimp only [Wm]
      rw [hηlow y hy, one_mul, mul_pow, Real.sq_sqrt hw, mul_comm (M ^ 2)]
      exact mul_le_mul hwl (hsquare (hX y)) (sq_nonneg _) (by positivity)
    · dsimp only [Wp]
      rw [hηlow y hy, div_one, mul_pow, Real.sq_sqrt hw, mul_comm (M ^ 2)]
      exact mul_le_mul hwl (hsquare (hYlow y hy)) (sq_nonneg _) (by positivity)
  · intro y hy
    let e := Real.exp (-(y : ℝ) / 4)
    have he : 0 < e := Real.exp_pos _
    have hw := (centralBinomWeight_pos y).le
    have hwl := centralBinomWeight_le_succ y
    constructor
    · dsimp only [Wm]
      rw [hηhigh y hy]
      change (Real.sqrt (e * centralBinomWeight y) * X y) ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * e)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg he.le hw)]
      calc
        _ ≤ (e * ((y : ℝ) + 1)) * M ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwl he.le) (hsquare (hX y)) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    · dsimp only [Wp]
      rw [hηhigh y hy]
      change (Real.sqrt (centralBinomWeight y / e) * Y y) ^ 2 ≤ M ^ 2 * (((y : ℝ) + 1) * e)
      rw [mul_pow, Real.sq_sqrt (div_nonneg hw he.le)]
      calc
        _ ≤ (((y : ℝ) + 1) / e) * (M * e) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hwl he.le) (hsquare (hYhigh y hy)) (sq_nonneg _) (by positivity)
        _ = _ := by field_simp [he.ne'] <;> ring

run_cmd do
  for result in [``abs_integral_difference_le_mass, ``conjugated_count_boundary_envelopes] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
