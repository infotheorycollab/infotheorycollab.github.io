import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyMultipoleRemainder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Chord separation and the entrywise error for one circular multipole block. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def circlePoint (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

private theorem circlePoint_split (θ φ : ℝ) :
    circlePoint θ - circlePoint φ = circlePoint φ * (circlePoint (θ - φ) - 1) := by
  unfold circlePoint
  rw [mul_sub, mul_one, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem circlePoint_chord (θ φ : ℝ) :
    ‖circlePoint θ - circlePoint φ‖ = |2 * Real.sin ((θ - φ) / 2)| := by
  rw [circlePoint_split, norm_mul, circlePoint, circlePoint]
  have hOne : ‖Complex.exp (Complex.I * φ)‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I φ
  rw [hOne, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

theorem circlePoint_chord_le_arc (θ φ : ℝ) : ‖circlePoint θ - circlePoint φ‖ ≤ |θ - φ| := by
  rw [circlePoint_chord, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have h : |Real.sin ((θ - φ) / 2)| ≤ |(θ - φ) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
  linarith only [h]

/-- Separation of at least three box widths gives the stated lower bound
on the chord between the two centers. -/
theorem circlePoint_well_separated {θ φ α : ℝ} (h₀ : 6 * α ≤ |θ - φ|)
    (h₁ : |θ - φ| ≤ Real.pi) :
    (12 / Real.pi) * α ≤ ‖circlePoint θ - circlePoint φ‖ := by
  have hArc : |(θ - φ) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith
  have hSin := Real.mul_abs_le_abs_sin hArc
  rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hSin
  rw [circlePoint_chord, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hΔ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 2 / Real.pi)
  linarith only [hΔ, hSin, show 12 / Real.pi * α = (2 / Real.pi) * (6 * α) by ring]

/-- The per-entry estimate for weights of norm at most 2/k, for two
well-separated boxes of width B sample positions. -/
theorem squareMultipole_well_separated_error (p : ℕ) {k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (θ φ δ η : ℝ) (w : ℂ)
    (hδ : |δ| ≤ Real.pi * B / k) (hη : |η| ≤ Real.pi * B / k)
    (hSep : 6 * (Real.pi * B / k) ≤ |θ - φ|) (hAngle : |θ - φ| ≤ Real.pi)
    (hW : ‖w‖ ≤ 2 / k) :
    let D := circlePoint θ - circlePoint φ
    let u := circlePoint (θ + δ) - circlePoint θ
    let v := circlePoint (φ + η) - circlePoint φ
    ‖w * ((D + u - v)⁻¹ - squareMultipoleKernel p D u v)‖ ≤
      5 / (12 * B) * (3 / 5 : ℝ) ^ p := by
  let D := circlePoint θ - circlePoint φ
  let u := circlePoint (θ + δ) - circlePoint θ
  let v := circlePoint (φ + η) - circlePoint φ
  let α : ℝ := Real.pi * B / k
  have hα : 0 < α := by dsimp [α]; positivity
  have hD : (12 / Real.pi) * α ≤ ‖D‖ := circlePoint_well_separated hSep hAngle
  have hD₀ : D ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (12 / Real.pi) * α).trans_le hD)
  have hu : ‖u‖ ≤ α := (circlePoint_chord_le_arc _ _).trans (by simpa [α] using hδ)
  have hv : ‖v‖ ≤ α := (circlePoint_chord_le_arc _ _).trans (by simpa [α] using hη)
  have hRatio : (‖u‖ + ‖v‖) / ‖D‖ ≤ 3 / 5 := by
    have hp : Real.pi / 6 ≤ (3 / 5 : ℝ) := by linarith [Real.pi_lt_d2]
    calc
      _ ≤ (2 * α) / ((12 / Real.pi) * α) := by
        apply div_le_div₀ (by positivity)
        · linarith
        · positivity
        · exact hD
      _ = Real.pi / 6 := by field_simp [hα.ne', Real.pi_pos.ne'] <;> ring
      _ ≤ _ := hp
  have hErr := squareMultipoleKernel_remainder p D u v hD₀ hRatio
  have hD' : 12 * B / k ≤ ‖D‖ := by
    convert hD using 1
    dsimp [α]
    field_simp [hk.ne', Real.pi_pos.ne'] <;> ring
  change ‖w * ((D + u - v)⁻¹ - squareMultipoleKernel p D u v)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ (2 / k) * ((3 / 5 : ℝ) ^ p / (‖D‖ * (2 / 5 : ℝ))) :=
      mul_le_mul hW hErr (norm_nonneg _) (by positivity)
    _ ≤ (2 / k) * ((3 / 5 : ℝ) ^ p / ((12 * B / k) * (2 / 5 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hD' (by norm_num))
    _ = _ := by field_simp [hk.ne', hB.ne'] <;> ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
