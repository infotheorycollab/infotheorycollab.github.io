import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar inequality for the Gaussian-input step of Proposition 2. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The scalar quantity `Γ` in the Gaussian-input reduction of the forwarded-noise inequality. -/
def gaussianInputObjective (a w u x : ℝ) : ℝ :=
  (a ^ 2 - 1) * Real.log (1 + w ^ 2) -
    (a ^ 2 - 1) * Real.log ((a * w + u) ^ 2 + x) + a ^ 2 * Real.log x + 1 - u ^ 2 - x

/-- The Gaussian-input objective is nonpositive on its full scalar domain. -/
theorem gaussian_input_objective_nonpos {a w u x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    gaussianInputObjective a w u x ≤ 0 := by
  let A := a ^ 2
  let B := u ^ 2 + x
  let D := (A - B) ^ 2 + 4 * A * u ^ 2
  let z := (A + B + Real.sqrt D) / 2
  let T := (a * w + u) ^ 2 + x
  let k := z / A
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
  have hDsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  have hDabs : |A - B| ≤ Real.sqrt D := (Real.le_sqrt (abs_nonneg _) hD).mpr (by
    rw [sq_abs]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
  have hAz : A ≤ z := by
    dsimp only [z]
    linarith only [hDabs, le_abs_self (A - B)]
  have hBz : B ≤ z := by
    dsimp only [z]
    linarith only [hDabs, neg_le_abs (A - B)]
  have hz : 0 < z := hA₀.trans_le hAz
  have hk : 0 < k := div_pos hz hA₀
  have hChar : (z - A) * (z - B) = A * u ^ 2 := by
    dsimp only [z]
    dsimp only [D] at hDsq
    nlinarith only [hDsq]
  have hDet : z * (A + B - z) = A * x := by
    dsimp only [B] at hChar ⊢
    nlinarith only [hChar]
  have hQuadratic : 0 ≤ (z - B) * w ^ 2 + 2 * a * u * w + (z - A) := by
    rcases (sub_nonneg.mpr hBz).eq_or_lt with hZero | hPos
    · have hu : u = 0 := by
        have he : u ^ 2 = 0 := (mul_eq_zero.mp (show A * u ^ 2 = 0 by
          rw [← hChar, ← hZero, mul_zero])).resolve_left hA₀.ne'
        exact sq_eq_zero_iff.mp he
      calc
        0 ≤ z - A := sub_nonneg.mpr hAz
        _ = _ := by rw [← hZero, hu]; ring
    · apply (mul_nonneg_iff_of_pos_left hPos).mp
      calc
        0 ≤ ((z - B) * w + a * u) ^ 2 := sq_nonneg _
        _ = (z - B) * ((z - B) * w ^ 2 + 2 * a * u * w + (z - A)) := by
          dsimp only [A] at hChar
          nlinarith only [hChar]
  have hT : 0 < T := add_pos_of_nonneg_of_pos (sq_nonneg _) hx
  have hRatio : (1 + w ^ 2) * x / T ≤ k := by
    apply (div_le_div_iff₀ hT hA₀).mpr
    have h := mul_nonneg hz.le hQuadratic
    have hIdentity : z * T - (1 + w ^ 2) * x * A =
        z * ((z - B) * w ^ 2 + 2 * a * u * w + (z - A)) := by
      have h := congrArg (fun y ↦ y * (1 + w ^ 2)) hDet
      dsimp only [T, A, B] at h ⊢
      nlinarith only [h]
    linarith only [h, hIdentity]
  have hNoise : u ^ 2 + x = A * (k - 1) + x / k := by
    change B = A * (z / A - 1) + x / (z / A)
    calc
      _ = z - A + A * x / z := by
        field_simp [hz.ne']
        nlinarith only [hDet]
      _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hA₀.ne', mul_one, div_div_eq_mul_div x z A, mul_comm x A]
  have hW : 0 < 1 + w ^ 2 := by positivity
  have hLogRatio := Real.log_le_log (div_pos (mul_pos hW hx) hT) hRatio
  rw [Real.log_div (mul_pos hW hx).ne' hT.ne', Real.log_mul hW.ne' hx.ne'] at hLogRatio
  have hLogx := Real.log_le_sub_one_of_pos (div_pos hx hk)
  rw [Real.log_div hx.ne' hk.ne'] at hLogx
  have hLogk := Real.log_le_sub_one_of_pos hk
  unfold gaussianInputObjective
  change (A - 1) * Real.log (1 + w ^ 2) - (A - 1) * Real.log T +
    A * Real.log x + 1 - u ^ 2 - x ≤ 0
  nlinarith only [mul_le_mul_of_nonneg_left hLogRatio (sub_nonneg.mpr hA.le),
    hLogx, mul_le_mul_of_nonneg_left hLogk hA₀.le, hNoise]

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
