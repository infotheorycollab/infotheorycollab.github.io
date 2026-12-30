import Mathlib
import Lean.Util.CollectAxioms

/-! Absolutely summable one-variable factors in the Channel B rational PGF. -/

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Coefficients of `(x + a) / ((a - x) * (b - x))` for `1 < a < b`. -/
def channelBFactorMass (a b : ℝ) (n : ℕ) : ℝ :=
  2 / (b - a) * a⁻¹ ^ n - (a + b) / (b * (b - a)) * b⁻¹ ^ n

theorem channel_b_factor_zero {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    channelBFactorMass a b 0 = b⁻¹ := by
  have hb : 0 < b := (by linarith : 0 < a).trans hab
  simp only [channelBFactorMass, pow_zero, mul_one]
  field_simp [hb.ne', (sub_pos.mpr hab).ne'] <;> ring

/-- The slower-decaying geometric component controls the coefficient ratio. -/
theorem channel_b_factor_ratio {a b : ℝ} (ha : 1 < a) (hab : a < b) (n : ℕ) :
    a⁻¹ * channelBFactorMass a b n ≤ channelBFactorMass a b (n + 1) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans hab
  have hInv : 0 ≤ a⁻¹ - b⁻¹ := sub_nonneg.mpr (inv_anti₀ ha₀ hab.le)
  have hcoef : 0 ≤ (a + b) / (b * (b - a)) :=
    div_nonneg (add_nonneg ha₀.le hb₀.le) (mul_nonneg hb₀.le (sub_nonneg.mpr hab.le))
  have hstep : channelBFactorMass a b (n + 1) - a⁻¹ * channelBFactorMass a b n =
      (a + b) / (b * (b - a)) * b⁻¹ ^ n * (a⁻¹ - b⁻¹) := by
    simp only [channelBFactorMass, pow_succ]
    ring
  rw [← sub_nonneg, hstep]
  exact mul_nonneg (mul_nonneg hcoef (pow_nonneg (inv_nonneg.mpr hb₀.le) _)) hInv

theorem channel_b_factor_nonneg {a b : ℝ} (ha : 1 < a) (hab : a < b) (n : ℕ) :
    0 ≤ channelBFactorMass a b n := by
  induction n with
  | zero =>
    rw [channel_b_factor_zero ha hab]
    exact inv_nonneg.mpr (by linarith)
  | succ n ih =>
    exact (mul_nonneg (inv_nonneg.mpr (by linarith)) ih).trans (channel_b_factor_ratio ha hab n)

theorem channel_b_factor_series {a b x : ℝ} (ha : 1 < a) (hab : a < b) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Summable (fun n => channelBFactorMass a b n * x ^ n) ∧
      (∑' n, channelBFactorMass a b n * x ^ n) = (x + a) / ((a - x) * (b - x)) := by
  have hb : 1 < b := ha.trans hab
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have haX : a⁻¹ * x < 1 :=
    (mul_le_of_le_one_right (inv_nonneg.mpr ha₀.le) hx₁).trans_lt (inv_lt_one_of_one_lt₀ ha)
  have hbX : b⁻¹ * x < 1 :=
    (mul_le_of_le_one_right (inv_nonneg.mpr hb₀.le) hx₁).trans_lt (inv_lt_one_of_one_lt₀ hb)
  have haX₀ : 0 ≤ a⁻¹ * x := mul_nonneg (inv_nonneg.mpr ha₀.le) hx₀
  have hbX₀ : 0 ≤ b⁻¹ * x := mul_nonneg (inv_nonneg.mpr hb₀.le) hx₀
  let A := fun n : ℕ => 2 / (b - a) * (a⁻¹ * x) ^ n
  let B := fun n : ℕ => (a + b) / (b * (b - a)) * (b⁻¹ * x) ^ n
  have hA : Summable A := (summable_geometric_of_lt_one haX₀ haX).mul_left _
  have hB : Summable B := (summable_geometric_of_lt_one hbX₀ hbX).mul_left _
  have hEq (n : ℕ) : channelBFactorMass a b n * x ^ n = A n - B n := by
    simp only [channelBFactorMass, A, B, mul_pow]
    ring
  simp_rw [hEq]
  refine ⟨hA.sub hB, ?_⟩
  rw [hA.tsum_sub hB]
  dsimp only [A, B]
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one haX₀ haX,
    tsum_geometric_of_lt_one hbX₀ hbX]
  field_simp [ha₀.ne', hb₀.ne', (sub_pos.mpr hab).ne', (sub_pos.mpr haX).ne',
    (sub_pos.mpr hbX).ne', (sub_pos.mpr (hx₁.trans_lt ha)).ne',
    (sub_pos.mpr (hx₁.trans_lt hb)).ne'] <;> ring

/-- The coefficient shift multiplies the generating function by `x`. -/
def channelBShiftFactor (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => channelBFactorMass a b n

theorem channel_b_shift_factor_series {a b x : ℝ} (ha : 1 < a) (hab : a < b) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Summable (fun n => channelBShiftFactor a b n * x ^ n) ∧
      (∑' n, channelBShiftFactor a b n * x ^ n) = x * ((x + a) / ((a - x) * (b - x))) := by
  obtain ⟨hs, hsum⟩ := channel_b_factor_series ha hab hx₀ hx₁
  have hEq (n : ℕ) : channelBShiftFactor a b (n + 1) * x ^ (n + 1) =
      x * (channelBFactorMass a b n * x ^ n) := by
    simp only [channelBShiftFactor, pow_succ]
    ring
  have htail : Summable (fun n => channelBShiftFactor a b (n + 1) * x ^ (n + 1)) := by
    simpa only [hEq] using hs.mul_left x
  have hS := (summable_nat_add_iff 1 (f := fun n => channelBShiftFactor a b n * x ^ n)).mp htail
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  simp only [channelBShiftFactor, zero_mul, zero_add, ← hEq]
  have ht : ∀ n, channelBFactorMass a b n * x ^ (n + 1) =
      x * (channelBFactorMass a b n * x ^ n) := by
    intro n
    simp only [pow_succ]
    ring
  simp_rw [ht]
  rw [tsum_mul_left, hsum]

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_factor_zero, ``channel_b_factor_ratio, ``channel_b_factor_nonneg,
      ``channel_b_factor_series, ``channel_b_shift_factor_series] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
