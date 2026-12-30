import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.Defs
import Lean.Util.CollectAxioms

/-! Exact rounding bounds for the low-rate alphabet and outer rate. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

noncomputable section

/-- The least even inner dimension at or above the requested logarithmic scale. -/
def lowRateDimension (p x : ℝ) : ℕ := 2 * ⌈p * log2 (1 / x) / 2⌉₊

/-- Identify the chosen Galois field additively with its binary coordinate words. -/
def binaryAlphabetCoordinates {k : ℕ} (hk : 0 < k) : GaloisField 2 k ≃+ (Fin k → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 k) (GaloisField.finrank 2 hk.ne')).equivFun.toAddEquiv

/-- The inner block length, rounded upward to retain the outer-rate identity. -/
def lowRateLength (c x : ℝ) (k : ℕ) : ℕ := ⌈(k : ℝ) / (c * x)⌉₊

theorem lowRateDimension_bounds {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1) :
    p * log2 (1 / x) ≤ (lowRateDimension p x : ℝ) ∧
      (lowRateDimension p x : ℝ) < p * log2 (1 / x) + 2 := by
  have hl : 0 < log2 (1 / x) :=
    div_pos (Real.log_pos ((one_lt_div hx0).mpr hx1)) (Real.log_pos (by norm_num))
  have hlo := Nat.le_ceil (p * log2 (1 / x) / 2)
  have hhi := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hp.le hl.le) (by norm_num : (0 : ℝ) ≤ 2))
  unfold lowRateDimension
  push_cast
  constructor <;> linarith

/-- Exact constant-factor bounds on the field size `Q = 2^k`. -/
theorem lowRateAlphabet_bounds {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1) :
    x ^ (-p) ≤ (2 : ℝ) ^ lowRateDimension p x ∧
      (2 : ℝ) ^ lowRateDimension p x < 4 * x ^ (-p) := by
  have hlog : (2 : ℝ) ^ (p * log2 (1 / x)) = x ^ (-p) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hx0]
    congr 1
    unfold log2
    rw [one_div, Real.log_inv]
    field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
    <;> ring
  have ⟨hlo, hhi⟩ := lowRateDimension_bounds hp hx0 hx1
  rw [← Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · rw [← hlog]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
  · have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hhi
    have htwo : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [Real.rpow_two]
    rw [Real.rpow_add (by norm_num), hlog, htwo] at hlt
    simpa only [mul_comm] using hlt

/-- Rounding adds an error strictly below `x²/k` to the outer rate `x/c`. -/
theorem lowRateOuterRate_bounds {c x : ℝ} {k : ℕ}
    (hc : 0 < c) (hx : 0 < x) (hk : 0 < k) :
    let m := lowRateLength c x k
    x / c ≤ x ^ 2 / ((k : ℝ) / (m : ℝ)) ∧
      x ^ 2 / ((k : ℝ) / (m : ℝ)) < x / c + x ^ 2 / (k : ℝ) := by
  let m := lowRateLength c x k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcx := mul_pos hc hx
  have hlo : (k : ℝ) / (c * x) ≤ (m : ℝ) := Nat.le_ceil _
  have hhi : (m : ℝ) < (k : ℝ) / (c * x) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hkR.le hcx.le)
  have hlower : x ^ 2 * ((k : ℝ) / (c * x)) / (k : ℝ) = x / c := by
    field_simp [hc.ne', hx.ne', hkR.ne']
  have hupper : x ^ 2 * ((k : ℝ) / (c * x) + 1) / (k : ℝ) = x / c + x ^ 2 / (k : ℝ) := by
    rw [mul_add, add_div, hlower, mul_one]
  change x / c ≤ x ^ 2 / ((k : ℝ) / (m : ℝ)) ∧
      x ^ 2 / ((k : ℝ) / (m : ℝ)) < x / c + x ^ 2 / (k : ℝ)
  rw [div_div_eq_mul_div, ← hupper, ← hlower]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (sq_nonneg x)) hkR.le,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hhi (pow_pos hx _)) hkR⟩

/-- Quadratic loss for approximating the optimal tilt. The logarithm bound
`log y ≤ y - 1` cancels the first-order terms exactly. -/
theorem Bdelta_sub_opt_le {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs0 : -1 < s) (hs1 : s < 1) :
    Bdelta δ s - Bdelta δ (1 - 2 * δ) ≤
      (s - (1 - 2 * δ)) ^ 2 / ((1 - s ^ 2) * Real.log 2) := by
  let b := 1 - 2 * δ
  have hbplus : 0 < 1 + b := by dsimp [b]; linarith
  have hbminus : 0 < 1 - b := by dsimp [b]; linarith
  have hsplus : 0 < 1 + s := by linarith
  have hsminus : 0 < 1 - s := by linarith
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsSq : 0 < 1 - s ^ 2 := by nlinarith [mul_pos hsplus hsminus]
  have hplus := Real.log_le_sub_one_of_pos (div_pos hbplus hsplus)
  have hminus := Real.log_le_sub_one_of_pos (div_pos hbminus hsminus)
  rw [Real.log_div hbplus.ne' hsplus.ne'] at hplus
  rw [Real.log_div hbminus.ne' hsminus.ne'] at hminus
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hplus (sub_nonneg.mpr hδ1.le))
    (mul_le_mul_of_nonneg_left hminus hδ0.le)
  have hcalc :
      (Bdelta δ s - Bdelta δ b) * Real.log 2 =
        (1 - δ) * (Real.log (1 + b) - Real.log (1 + s)) +
          δ * (Real.log (1 - b) - Real.log (1 - s)) := by
    unfold Bdelta log2
    field_simp [hln.ne']
    <;> ring
  have hnumerator : (1 - δ) * ((1 + b) / (1 + s) - 1) + δ * ((1 - b) / (1 - s) - 1) =
      (s - b) ^ 2 / (1 - s ^ 2) := by
    dsimp only [b]
    field_simp [hsplus.ne', hsminus.ne', hsSq.ne']
    <;> ring
  change Bdelta δ s - Bdelta δ b ≤ (s - b) ^ 2 / ((1 - s ^ 2) * Real.log 2)
  rw [← div_div]
  apply (le_div_iff₀ hln).mpr
  rwa [hcalc, ← hnumerator]

/-- The contribution of the bad inner weights is no larger than the
reciprocal of the alphabet size. -/
theorem lowRateInnerHoeffdingCorrection_le_inv (k : ℕ) :
    ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  let Q := (2 : ℝ) ^ k
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hln : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hln4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hbase : (4 : ℝ) * Real.exp (-2) ≤ 1 := by
    calc
      (4 : ℝ) * Real.exp (-2) = Real.exp (Real.log 4 - 2) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hln4, hln])
      _ = 1 := Real.exp_zero
  have hpow : Q ^ 2 = (4 : ℝ) ^ k := by
    dsimp [Q]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hexp : Real.exp (-2 * (k : ℝ)) = (Real.exp (-2)) ^ k := by
    rw [← Real.exp_nat_mul, mul_comm (k : ℝ)]
  change (Q - 1) * Real.exp (-2 * (k : ℝ)) ≤ Q⁻¹
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Real.exp_nonneg _)).trans ?_
  rw [← one_div, le_div_iff₀ hQ]
  calc
    (Q * Real.exp (-2 * (k : ℝ))) * Q = Q ^ 2 * Real.exp (-2 * (k : ℝ)) := by ring
    _ = ((4 : ℝ) * Real.exp (-2)) ^ k := by rw [hpow, hexp, mul_pow]
    _ ≤ 1 := pow_le_one₀ (by positivity) hbase

/-- The tower genus ratio is bounded by twice the inverse square root
of the polynomial alphabet lower bound. -/
theorem lowRate_genusRatio_le {Q x p : ℝ} (hQ : 4 ≤ Q) (hx : 0 < x)
    (hpoly : x ^ (-p) ≤ Q) :
    (Real.sqrt Q - 1)⁻¹ ≤ 2 * x ^ (p / 2) := by
  have hroot : 2 ≤ Real.sqrt Q := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hQ
  have hrootLower : x ^ (-(p / 2)) ≤ Real.sqrt Q := by
    calc
      x ^ (-(p / 2)) = Real.sqrt (x ^ (-p)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
        congr 1
        ring
      _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hpoly
  have hxp := Real.rpow_pos_of_pos hx (p / 2)
  have hprod := mul_le_mul_of_nonneg_left hrootLower hxp.le
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero] at hprod
  have hhalf : Real.sqrt Q / 2 ≤ Real.sqrt Q - 1 := by linarith only [hroot]
  rw [← one_div, div_le_iff₀ (show 0 < Real.sqrt Q - 1 by linarith only [hroot])]
  nlinarith only [hprod, mul_le_mul_of_nonneg_left hhalf hxp.le]

/-- The ceiling overhead contributes at most two extra logarithmic alphabet units
when the rate parameter is at most one half. -/
theorem lowRateAlphabet_log_upper {p x : ℝ} (hp : 0 < p) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    Real.log ((2 : ℝ) ^ lowRateDimension p x) ≤ (p + 2) * (-Real.log x) := by
  have hxlt : x < 1 := hx1.trans_lt (by norm_num)
  have hQ : 0 < (2 : ℝ) ^ lowRateDimension p x := by positivity
  have hbound := Real.log_le_log hQ (lowRateAlphabet_bounds hp hx0 hxlt).2.le
  have hln4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlnx := Real.log_le_log hx0 hx1
  rw [one_div, Real.log_inv] at hlnx
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', hln4,
    Real.log_rpow hx0] at hbound
  nlinarith only [hbound, hlnx]

/-- A convenient relative form of the rounded outer-rate bounds. -/
theorem lowRateOuterRate_relative_bounds {c x : ℝ} {k : ℕ}
    (hc : 0 < c) (hx : 0 < x) (hk : 0 < k) :
    let m := lowRateLength c x k
    let u := x ^ 2 / ((k : ℝ) / (m : ℝ))
    1 / c ≤ u / x ∧ u / x < 1 / c + x := by
  intro m u
  have hu : x / c ≤ u ∧ u < x / c + x ^ 2 / (k : ℝ) :=
    lowRateOuterRate_bounds hc hx hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hSquare : x ^ 2 / (k : ℝ) ≤ x ^ 2 := div_le_self (sq_nonneg x) hkR
  have hlo := div_le_div_of_nonneg_right hu.1 hx.le
  have hhi := div_lt_div_of_pos_right (hu.2.trans_le (add_le_add le_rfl hSquare)) hx
  have heq₁ : x / c / x = 1 / c := by field_simp [hx.ne', hc.ne']
  have heq₂ : (x / c + x ^ 2) / x = 1 / c + x := by
    rw [add_div, heq₁, pow_two, mul_div_cancel_right₀ _ hx.ne']
  rw [heq₁] at hlo
  rw [heq₂] at hhi
  exact ⟨hlo, hhi⟩

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``lowRateDimension, ``binaryAlphabetCoordinates, ``lowRateLength,
      ``lowRateDimension_bounds, ``lowRateAlphabet_bounds, ``lowRateOuterRate_bounds,
      ``Bdelta_sub_opt_le, ``lowRateInnerHoeffdingCorrection_le_inv,
      ``lowRate_genusRatio_le, ``lowRateAlphabet_log_upper, ``lowRateOuterRate_relative_bounds] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
