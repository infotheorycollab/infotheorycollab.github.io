import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise Bhattacharyya inequalities for combining two binary symmetric channels. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The minus transform on the Bhattacharyya values of two BSC components. -/
noncomputable def minusBscOverlap (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2)

theorem minusBscOverlap_bounds {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (x + y - 2 * x * y) / Real.sqrt 2 ≤ minusBscOverlap x y ∧
    minusBscOverlap x y ≤ x + y - x * y := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hy₀ := hy.1
  have hy₁ := hy.2
  let r := x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2
  have hr : 0 ≤ r := by
    change 0 ≤ x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2
    have h : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
    nlinarith [mul_nonneg h (sq_nonneg y)]
  have hab₀ : 0 ≤ x * y := mul_nonneg hx₀ hy₀
  have hab₁ : x * y ≤ 1 := by
    simpa using mul_le_mul hx₁ hy₁ hy₀ zero_le_one
  have hrest : 0 ≤ 1 - x * y := sub_nonneg.mpr hab₁
  have hlinear : x + y - 2 * x * y ≤ (x + y) * (1 - x * y) := by
    have hsum : 0 ≤ 2 - x - y := by linarith
    nlinarith [mul_nonneg hab₀ hsum]
  have hfirst : (x + y - x*y)^2 - r = 2*x*y*(1-x)*(1-y) := by dsimp [r]; ring
  have hsecond : 2*r - (x+y)^2*(1-x*y) = (x-y)^2 + x*y*(x^2+y^2) := by
    dsimp [r]
    ring
  have hrestpow : ((x+y)*(1-x*y))^2 ≤ (x+y)^2 * (1-x*y) := by
    have h : 0 ≤ (1-x*y) * (x*y) := mul_nonneg hrest hab₀
    nlinarith only [mul_nonneg (sq_nonneg (x+y)) h]
  have hxySum := mul_nonneg hab₀ (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hsq : ((x+y)*(1-x*y))^2 ≤ 2 * r :=
    hrestpow.trans (by nlinarith only [hsecond, sq_nonneg (x-y), hxySum])
  have hsqrt : (x + y) * (1-x*y) ≤ Real.sqrt 2 * Real.sqrt r := by
    have hnonneg : 0 ≤ Real.sqrt 2 * Real.sqrt r := by positivity
    apply (sq_le_sq₀ (mul_nonneg (add_nonneg hx₀ hy₀) hrest) hnonneg).mp
    calc
      _ ≤ 2 * r := hsq
      _ = (Real.sqrt 2 * Real.sqrt r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), Real.sq_sqrt hr]
  constructor
  · apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
    simpa [minusBscOverlap, r, mul_comm] using hlinear.trans hsqrt
  · apply Real.sqrt_le_iff.mpr
    have hxoy : 0 ≤ x + y - x*y := by nlinarith [mul_nonneg hy₀ (sub_nonneg.mpr hx₁)]
    refine ⟨hxoy, ?_⟩
    change r ≤ (x + y - x*y)^2
    have hproduct : 0 ≤ 2*x*y*(1-x)*(1-y) := by
      have hxy : 0 ≤ 2 * (x * y) := mul_nonneg (by norm_num) hab₀
      have hm := mul_nonneg (mul_nonneg hxy (sub_nonneg.mpr hx₁)) (sub_nonneg.mpr hy₁)
      simpa only [mul_assoc] using hm
    nlinarith only [hfirst, hproduct]

theorem le_minusBscOverlap {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ minusBscOverlap x y := by
  have h : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hsq : x ^ 2 ≤ x ^ 2 + y ^ 2 - x ^ 2 * y ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg y) h]
  simpa [minusBscOverlap, Real.sqrt_sq hx.1] using Real.sqrt_le_sqrt hsq

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
