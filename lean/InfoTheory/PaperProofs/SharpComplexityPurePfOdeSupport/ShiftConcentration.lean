module
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

open MeasureTheory

/-- An upper bound on how far a CDF can translate while changing each threshold
probability by at most `ε`. This needs only one interval of concentrated mass. -/
theorem shift_le_of_cdf_concentration (F : ℝ → ℝ) (hmono : Monotone F)
    {a b δ ε p : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (hε : 0 ≤ ε) (hp : ε < p)
    (hconcentration : p ≤ F b - F a)
    (hshift : ∀ x, F (x + δ) - F x ≤ ε) :
    δ ≤ (b - a) * ε / (p - ε) := by
  have hag (n : ℕ) : F (a + n * δ) - F a ≤ n * ε := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx := hshift (a + n * δ)
      have hsum : a + ↑(n + 1) * δ = a + n * δ + δ := by push_cast; ring
      rw [hsum, Nat.cast_add, Nat.cast_one]
      linarith
  let z := (b - a) / δ
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab) hδ.le
  let n := ⌊z⌋₊ + 1
  have hzlt : z < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one z
  have hnle : (n : ℝ) ≤ z + 1 := by
    simpa [n] using add_le_add_right (Nat.floor_le hz) 1
  have hbn : b ≤ a + n * δ := by
    have hh := (div_lt_iff₀ hδ).mp hzlt
    linarith
  have hmass : p ≤ (z + 1) * ε :=
    hconcentration.trans ((sub_le_sub_right (hmono hbn) _).trans
      ((hag n).trans (mul_le_mul_of_nonneg_right hnle hε)))
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  have hmul := mul_le_mul_of_nonneg_right hmass hδ.le
  have hcancel : z * δ = b - a := div_mul_cancel₀ (b - a) hδ.ne'
  nlinarith only [hmul, congrArg (fun x => x * ε) hcancel]

/-- The same bound expressed for a multiplicative contraction of a nonnegative
statistic, using threshold tests at positive radii. -/
theorem neg_log_scale_le_of_threshold_concentration
    (F : ℝ → ℝ) (hmono : Monotone F) {a b s ε p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 ≤ ε) (hp : ε < p) (hconcentration : p ≤ F b - F a)
    (hshift : ∀ x > 0, F (x / s) - F x ≤ ε) :
    -Real.log s ≤ (Real.log b - Real.log a) * ε / (p - ε) := by
  let C := F ∘ Real.exp
  have hm : Monotone C := hmono.comp Real.exp_monotone
  have hpos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs hs1)
  apply shift_le_of_cdf_concentration C hm (Real.log_le_log ha hab) hpos hε hp
  · simpa [C, Real.exp_log ha, Real.exp_log (ha.trans_le hab)] using hconcentration
  · intro x
    change F (Real.exp (x + -Real.log s)) - F (Real.exp x) ≤ ε
    rw [Real.exp_add, Real.exp_neg, Real.exp_log hs, ← div_eq_mul_inv]
    exact hshift _ (Real.exp_pos x)

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
