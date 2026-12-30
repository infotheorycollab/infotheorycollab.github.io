import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateRounding
import Lean.Util.CollectAxioms

/-! Bounds on the tilted alphabet mass at small rate. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private theorem alphabet_log_error_sizes {p c x k m : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1)
    (hk : k < p * log2 (1 / x) + 2) (hm : m < k / (c * x) + 1) :
    m * x ^ 2 ≤ (p / Real.log 2 + 2) / c + 1 := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : x * Real.log (1 / x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)) hx0.le
    rw [mul_sub, mul_one, mul_one_div_cancel hx0.ne'] at h
    linarith only [h, hx0]
  have hlogx : log2 (1 / x) * x ≤ 1 / Real.log 2 := by
    unfold log2
    rw [div_mul_eq_mul_div, mul_comm (Real.log (1 / x))]
    exact div_le_div_of_nonneg_right hlx hln.le
  have hkx : k * x ≤ p / Real.log 2 + 2 := by
    calc
      k * x ≤ (p * log2 (1 / x) + 2) * x := mul_le_mul_of_nonneg_right hk.le hx0.le
      _ = p * (log2 (1 / x) * x) + 2 * x := by ring
      _ ≤ p * (1 / Real.log 2) + 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hlogx hp.le)
          (mul_le_mul_of_nonneg_left hx1.le (by norm_num))
      _ = _ := by rw [mul_one_div, mul_one]
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have hmx : m * x ^ 2 ≤ (p / Real.log 2 + 2) / c + 1 := by
    have h := mul_le_mul_of_nonneg_right hm.le (sq_nonneg x)
    have hmul : (k / (c * x) + 1) * x ^ 2 = (k * x) / c + x ^ 2 := by
      field_simp [hc.ne', hx0.ne']
      <;> ring
    rw [hmul] at h
    exact h.trans (add_le_add (div_le_div_of_nonneg_right hkx hc.le) hx2)
  exact hmx

private theorem alphabet_log_error_identity {p c x a L k m : ℝ}
    (hc : 0 < c) (hx0 : 0 < x) :
    m * L - k * Real.log 2 - p * (1 - a / (c * Real.log 2)) * Real.log x =
      m * (L - a * x) + a * x * (m - k / (c * x)) +
        (a / c - Real.log 2) * (k - p * log2 (1 / x)) := by
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcancel : a * x * (k / (c * x)) = a / c * k := by
    field_simp [hc.ne', hx0.ne']
    <;> ring
  have hDidentity :
      p * (1 - a / (c * Real.log 2)) * Real.log x =
        (a / c - Real.log 2) * (p * log2 (1 / x)) := by
    rw [log2, one_div, Real.log_inv]
    field_simp [hc.ne', hln.ne']
    <;> ring
  have hmid :
      m * L - k * Real.log 2 - p * (1 - a / (c * Real.log 2)) * Real.log x =
        m * (L - a * x) + a * x * (m - k / (c * x)) +
          (a / c - Real.log 2) * (k - p * log2 (1 / x)) := by
    rw [hDidentity, mul_sub (a * x) m (k / (c * x)), hcancel]
    ring
  exact hmid

private theorem alphabet_log_error_of_rounding {p c x a L B k m : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hL : |L - a * x| ≤ B * x ^ 2)
    (hm0 : 0 ≤ m) (hk : p * log2 (1 / x) ≤ k ∧ k < p * log2 (1 / x) + 2)
    (hm : k / (c * x) ≤ m ∧ m < k / (c * x) + 1) :
    |m * L - k * Real.log 2 - p * (1 - a / (c * Real.log 2)) * Real.log x| ≤
      B * ((p / Real.log 2 + 2) / c + 1) + a + 2 * |a / c - Real.log 2| := by
  have hmx := alphabet_log_error_sizes hp hc hx0 hx1 hk.2 hm.2
  have hfirst : |m * (L - a * x)| ≤ B * ((p / Real.log 2 + 2) / c + 1) := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact (mul_le_mul_of_nonneg_left hL hm0).trans
      (by simpa only [mul_left_comm m B] using mul_le_mul_of_nonneg_left hmx hB)
  have hsecond : |a * x * (m - k / (c * x))| ≤ a := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha hx0.le) (sub_nonneg.mpr hm.1))]
    have hdiff : m - k / (c * x) ≤ 1 := by linarith only [hm.2]
    exact (mul_le_of_le_one_right (mul_nonneg ha hx0.le) hdiff).trans
      (mul_le_of_le_one_right ha hx1.le)
  have hthird : |(a / c - Real.log 2) * (k - p * log2 (1 / x))| ≤
      2 * |a / c - Real.log 2| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hk.1), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hk.2]) (abs_nonneg _)
  rw [alphabet_log_error_identity hc hx0]
  calc
    _ ≤ |m * (L - a * x) + a * x * (m - k / (c * x))| +
        |(a / c - Real.log 2) * (k - p * log2 (1 / x))| := abs_add_le _ _
    _ ≤ |m * (L - a * x)| + |a * x * (m - k / (c * x))| +
        |(a / c - Real.log 2) * (k - p * log2 (1 / x))| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hfirst hsecond) hthird

/-- A quadratic error in the logarithm of the tilt causes only a bounded
additive error in the alphabet exponent, including both ceiling operations. -/
theorem lowRateAlphabet_log_error {p c x a L B : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hL : |L - a * x| ≤ B * x ^ 2) :
    let k := lowRateDimension p x
    let m := lowRateLength c x k
    let D := p * (1 - a / (c * Real.log 2))
    |(m : ℝ) * L - (k : ℝ) * Real.log 2 - D * Real.log x| ≤
      B * ((p / Real.log 2 + 2) / c + 1) + a + 2 * |a / c - Real.log 2| := by
  intro k m D
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hk := lowRateDimension_bounds hp hx0 hx1
  have hm : (k : ℝ) / (c * x) ≤ (m : ℝ) ∧ (m : ℝ) < (k : ℝ) / (c * x) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg hk0 (mul_pos hc hx0).le)⟩
  exact alphabet_log_error_of_rounding hp hc hx0 hx1 ha hB hL hm0 hk hm

/-- Two-sided constant-factor control of the inverse tilted alphabet mass. -/
theorem lowRateInverseMass_bounds {p c x a s B : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hx0 : 0 < x) (hx1 : x < 1) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hL : |Real.log (1 + s) - a * x| ≤ B * x ^ 2) :
    let k := lowRateDimension p x
    let m := lowRateLength c x k
    let D := p * (1 - a / (c * Real.log 2))
    let C := B * ((p / Real.log 2 + 2) / c + 1) + a + 2 * |a / c - Real.log 2|
    Real.exp (-C) * x ^ D ≤ ((2 : ℝ) ^ k * UParam m s)⁻¹ ∧
      ((2 : ℝ) ^ k * UParam m s)⁻¹ ≤ Real.exp C * x ^ D := by
  intro k m D C
  let W := ((2 : ℝ) ^ k * UParam m s)⁻¹
  have hU : 0 < UParam m s := by unfold UParam; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hWlog : Real.log W = (m : ℝ) * Real.log (1 + s) - (k : ℝ) * Real.log 2 := by
    dsimp only [W]
    rw [Real.log_inv, Real.log_mul (by positivity) hU.ne', Real.log_pow,
      UParam, Real.log_inv, Real.log_pow]
    ring
  have herror : |(m : ℝ) * Real.log (1 + s) - (k : ℝ) * Real.log 2 - D * Real.log x| ≤ C :=
    lowRateAlphabet_log_error hp hc hx0 hx1 ha hB hL
  obtain ⟨hlo, hhi⟩ := abs_le.mp herror
  change Real.exp (-C) * x ^ D ≤ W ∧ W ≤ Real.exp C * x ^ D
  constructor
  · apply (Real.log_le_log_iff (by positivity) hW).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx0 D).ne',
      Real.log_exp, Real.log_rpow hx0, hWlog]
    linarith only [hlo]
  · apply (Real.log_le_log_iff hW (by positivity)).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hx0 D).ne',
      Real.log_exp, Real.log_rpow hx0, hWlog]
    linarith only [hhi]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateAlphabet_log_error, ``lowRateInverseMass_bounds] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
