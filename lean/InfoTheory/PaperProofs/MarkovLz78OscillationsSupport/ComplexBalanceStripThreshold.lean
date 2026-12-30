import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A single explicit large-frequency threshold suffices for the complex
log shift, ball invariance and balance contraction estimates. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- With profile and derivative scales `C/(ω sqrt ω)` and `C/sqrt ω`,
a ball of radius `2s C/(ω sqrt ω)` is admissible for all sufficiently
large frequencies. -/
theorem exists_complexBalanceStrip_threshold (s : ℕ) {ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) :
    ∃ Ω : ℝ, 2 ≤ Ω ∧ ∀ ω, Ω ≤ ω →
      let B := C / (ω * Real.sqrt ω)
      let L := C / Real.sqrt ω
      let r := (s : ℝ) * 2 * B
      0 ≤ r ∧ r ≤ 1 ∧ r ≤ ε / 2 ∧ (ε / 2)⁻¹ * r < 1 / ω ∧
        0 ≤ B ∧ 0 ≤ L ∧ (s : ℝ) * (B + 2 * L * (ε / 2)⁻¹) < 1 := by
  let halfFloor := ε / 2
  let A := (s : ℝ) * C
  let J := 2 + 2 * A / halfFloor + A * (1 + 2 * halfFloor⁻¹)
  have hFloor : 0 < halfFloor := by dsimp only [halfFloor]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hJ₁ : 2 ≤ J := by
    dsimp only [J]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hFloor.le,
      mul_nonneg hA (by positivity : 0 ≤ 1 + 2 * halfFloor⁻¹)]
  have hJ : 0 ≤ J := (by norm_num : (0 : ℝ) ≤ 2).trans hJ₁
  refine ⟨J ^ 2, by nlinarith [sq_nonneg (J - 2)], fun ω hΩ => ?_⟩
  intro B L r
  have hω₂ : 2 ≤ ω := (by nlinarith [sq_nonneg (J - 2)] : 2 ≤ J ^ 2).trans hΩ
  have hω : 0 < ω := (by norm_num : (0 : ℝ) < 2).trans_le hω₂
  have hω₁ : 1 ≤ ω := (by norm_num : (1 : ℝ) ≤ 2).trans hω₂
  have hsqrt : 0 < Real.sqrt ω := Real.sqrt_pos.mpr hω
  have hJsqrt : J ≤ Real.sqrt ω := (Real.le_sqrt hJ hω.le).mpr hΩ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hR : 0 ≤ r := by dsimp only [r]; positivity
  have hJleft : 2 * A / halfFloor < J := by
    dsimp only [J]
    linarith [mul_nonneg hA (by positivity : 0 ≤ 1 + 2 * halfFloor⁻¹)]
  have hJright : A * (1 + 2 * halfFloor⁻¹) < J := by
    dsimp only [J]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA) hFloor.le]
  have hShift : halfFloor⁻¹ * r < 1 / ω := by
    apply (lt_div_iff₀ hω).mpr
    have hEq : halfFloor⁻¹ * r * ω = (2 * A / halfFloor) / Real.sqrt ω := by
      dsimp only [r, B, A]
      field_simp [hFloor.ne', hω.ne', hsqrt.ne']
    rw [hEq, div_lt_one hsqrt]
    exact hJleft.trans_le hJsqrt
  have hrFloor : r ≤ halfFloor := by
    have h := mul_lt_mul_of_pos_left hShift hFloor
    rw [← mul_assoc, mul_inv_cancel₀ hFloor.ne', one_mul, mul_one_div] at h
    exact h.le.trans (div_le_self hFloor.le hω₁)
  have hBL : B ≤ L := by
    dsimp only [B, L]
    exact div_le_div_of_nonneg_left hC hsqrt
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hω₁ hsqrt.le)
  have hContraction : (s : ℝ) * (B + 2 * L * halfFloor⁻¹) < 1 := calc
    _ ≤ (s : ℝ) * (L + 2 * L * halfFloor⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hBL le_rfl) (Nat.cast_nonneg _)
    _ = A * (1 + 2 * halfFloor⁻¹) / Real.sqrt ω := by dsimp only [A, L]; ring
    _ < _ := (div_lt_one hsqrt).mpr (hJright.trans_le hJsqrt)
  exact ⟨hR, hrFloor.trans (by dsimp only [halfFloor]; linarith), hrFloor, hShift, hB, hL, hContraction⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
