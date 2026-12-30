import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateAlgorithmTilt
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.TiltedAlphabet
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision
import Lean.Util.CollectAxioms

/-! The quantitative logarithmic parameter estimate in the low-rate regime. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Convert the leading balance coefficient in nats into the coefficient used
with the base-two alphabet logarithm. -/
theorem lowRate_balanceScale_div_log_two :
    Real.sqrt (2 * Real.log 2) / Real.log 2 = Real.sqrt (2 / Real.log 2) := by
  rw [Real.sqrt_mul (by norm_num) (Real.log 2), mul_div_assoc, Real.sqrt_div_self,
    Real.sqrt_div (by norm_num) (Real.log 2), div_eq_mul_inv]

/-- The lower bound for the inverse tilted alphabet mass also controls the
normalizer itself by the strictly positive power `p - D`. -/
theorem lowRate_tiltNormalizer_upper {p c x s D H : ℝ}
    (hp : 0 < p) (hx0 : 0 < x) (hx1 : x < 1) :
    let k := lowRateDimension p x
    let m := lowRateLength c x k
    Real.exp (-H) * x ^ D ≤ ((2 : ℝ) ^ k * UParam m s)⁻¹ →
      UParam m s ≤ Real.exp H * x ^ (p - D) := by
  intro k m hMass
  let Q := (2 : ℝ) ^ k
  let U := UParam m s
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hPoly : x ^ (-p) ≤ Q := (lowRateAlphabet_bounds hp hx0 hx1).1
  have hpositive := mul_pos (Real.exp_pos (-H)) (Real.rpow_pos_of_pos hx0 (D - p))
  have hproduct : Real.exp (-H) * x ^ (D - p) ≤ U⁻¹ := by
    calc
      Real.exp (-H) * x ^ (D - p) = x ^ (-p) * (Real.exp (-H) * x ^ D) := by
        rw [show D - p = D + -p by ring, Real.rpow_add hx0]
        ring
      _ ≤ Q * (Q * U)⁻¹ :=
        mul_le_mul hPoly hMass (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hx0.le _)) hQ.le
      _ = U⁻¹ := by rw [← div_eq_mul_inv, div_mul_cancel_left₀ hQ.ne']
  calc
    U ≤ (Real.exp (-H) * x ^ (D - p))⁻¹ := by
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le hpositive hproduct
    _ = Real.exp H * x ^ (p - D) := by
      rw [Real.exp_neg, Real.rpow_sub hx0, Real.rpow_sub hx0]
      field_simp [(Real.exp_pos H).ne', (Real.rpow_pos_of_pos hx0 D).ne',
        (Real.rpow_pos_of_pos hx0 p).ne']
      <;> ring

/-- The stated low-rate entropy parameter admits a rational tilt with
uniform cubic control of the inverse tilted alphabet mass. -/
theorem lowRate_exists_roundedTilt {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 0 < x → x ≤ 1 / 32 →
      ∃ (b : ℝ) (s : ℚ),
        0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
        (∀ xq : ℚ, (xq : ℝ) = x → s = lowRateAlgorithmTilt xq) ∧
        RGV ((1 - b) / 2) = x ^ 2 + x ^ 4 ∧
        balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) ∧
        let k := lowRateDimension p x
        let m := lowRateLength c x k
        let D := p * (1 - Real.sqrt (2 / Real.log 2) / c)
        ((2 : ℝ) ^ k * UParam m (s : ℝ))⁻¹ ≤ C * x ^ 3 ∧
          UParam m (s : ℝ) ≤ C * x ^ (p - D) := by
  let a := Real.sqrt (2 * Real.log 2)
  let H := (2 * Real.log 2 + (32 / 9 : ℝ) * Real.log 2 ^ 2) / a
  let B := (a + H + 1) ^ 2 + H + 1
  let S := B * ((p / Real.log 2 + 2) / c + 1) + a + 2 * |a / c - Real.log 2|
  let D := p * (1 - a / (c * Real.log 2))
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hDeq : D = p * (1 - Real.sqrt (2 / Real.log 2) / c) := by
    have heq : a / (c * Real.log 2) = (a / Real.log 2) / c := by
      rw [div_div, mul_comm (Real.log 2) c]
    dsimp only [D]
    rw [heq, show a / Real.log 2 = Real.sqrt (2 / Real.log 2) from
      lowRate_balanceScale_div_log_two]
  have hD' : 3 ≤ D := by rw [hDeq]; exact hD
  refine ⟨Real.exp S, Real.exp_pos _, ?_⟩
  intro x hx0 hx1
  have hxlt : x < 1 := hx1.trans_lt (by norm_num)
  have hxSmall : x ≤ 1 / 8 := hx1.trans (by norm_num)
  have hsmall : Real.log 2 * (x ^ 2 + x ^ 4) < 1 / 8 := by
    have hln1 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hpower₂ := pow_le_pow_left₀ hx0.le hxSmall 2
    have hpower₄ := pow_le_pow_left₀ hx0.le hxSmall 4
    nlinarith only [hpower₂, hpower₄,
      mul_le_mul_of_nonneg_right hln1 (show 0 ≤ x ^ 2 + x ^ 4 by positivity)]
  obtain ⟨b, hb0, hb1, hbdef⟩ := exists_balanceDeficit_parameter hx0 hsmall
  obtain ⟨s, hs0, hsb, hbs, hAlgorithm⟩ :
      ∃ s : ℚ, 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧ (∀ xq : ℚ, (xq : ℝ) = x → s = lowRateAlgorithmTilt xq) := by
    by_cases hxRat : ∃ q : ℚ, (q : ℝ) = x
    · obtain ⟨q, rfl⟩ := hxRat
      obtain ⟨hs, hUpper, hLower, _⟩ := lowRateAlgorithmTilt_spec hx0 hx1 hb0 hb1.le hbdef
      refine ⟨lowRateAlgorithmTilt q, hs, hUpper, hLower, ?_⟩
      intro xq hq
      exact congrArg lowRateAlgorithmTilt (by exact_mod_cast hq.symm)
    · obtain ⟨s, hs, _, hUpper, hLower⟩ :=
        exists_rational_rounded_tilt hx0 hb0 (hb1.trans (by norm_num))
      exact ⟨s, hs, hUpper, hLower, fun q hq => (hxRat ⟨q, hq⟩).elim⟩
  have hRate := lowRate_RGV_of_balanceDeficit hb0.le hb1.le hbdef
  have hbScale : |b - a * x| ≤ H * x ^ 3 :=
    balanceDeficit_cubic_scale hx0 hxlt.le hb0.le hb1.le hbdef
  have hsRound : |(s : ℝ) - b| ≤ x ^ 4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hsb)]
    linarith only [hbs]
  have hLog : |Real.log (1 + (s : ℝ)) - a * x| ≤ B * x ^ 2 :=
    log_tilt_quadratic_error hx0 hxlt.le hs0.le ha.le hH hbScale hsRound
  obtain ⟨hLowerMass, hUpperMass⟩ := lowRateInverseMass_bounds hp hc hx0 hxlt ha.le hs0.le hB hLog
  have hU := lowRate_tiltNormalizer_upper (c := c) (s := (s : ℝ)) (D := D) (H := S) hp hx0 hxlt hLowerMass
  refine ⟨b, s, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef, hUpperMass.trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg S)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hxlt.le hD'
  · rw [← hDeq]
    exact hU

/-- The low-rate inner-code averaging potential is below one at a rational tilt
for every sufficiently small positive rate parameter. -/
theorem lowRate_exists_innerPotential_tilt {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hD : 3 ≤ p * (1 - Real.sqrt (2 / Real.log 2) / c)) :
    ∃ x₀ M : ℝ, 0 < x₀ ∧ 0 < M ∧ ∀ {x : ℝ}, 0 < x → x ≤ x₀ →
      ∃ (b : ℝ) (s : ℚ),
        0 < b ∧ b < 1 / 2 ∧ 0 < (s : ℝ) ∧ (s : ℝ) ≤ b ∧ b ≤ (s : ℝ) + x ^ 4 ∧
        (∀ xq : ℚ, (xq : ℝ) = x → s = lowRateAlgorithmTilt xq) ∧
        RGV ((1 - b) / 2) = x ^ 2 + x ^ 4 ∧
        balanceDeficit b = Real.log 2 * (x ^ 2 + x ^ 4) ∧
        let k := lowRateDimension p x
        let m := lowRateLength c x k
        let Φ := ((2 : ℝ) ^ k * UParam m (s : ℝ))⁻¹ +
          ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ))
        Φ ≤ M * x ^ 3 ∧ Φ ≤ 1 / 2 ∧ UParam m (s : ℝ) ≤ 1 / 4 := by
  obtain ⟨C, hC, htilt⟩ := lowRate_exists_roundedTilt hp hc hD
  let D := p * (1 - Real.sqrt (2 / Real.log 2) / c)
  let y := ((1 / 4 : ℝ) / C) ^ (p - D)⁻¹
  let x₀ := min (1 / 32 : ℝ) (min (2 * (C + 1))⁻¹ y)
  have hDp : 0 < p - D := by
    have hId : p - D = p * (Real.sqrt (2 / Real.log 2) / c) := by unfold D; ring
    rw [hId]
    positivity
  have hCpos : 0 < C + 1 := by positivity
  have hC₂ : 0 < 2 * (C + 1) := by positivity
  have hp3 : 3 ≤ p := hD.trans (mul_le_of_le_one_right hp.le
    (sub_le_self _ (div_nonneg (Real.sqrt_nonneg _) hc.le)))
  refine ⟨x₀, C + 1, lt_min (by norm_num) (lt_min (inv_pos.mpr hC₂) (by dsimp only [y]; positivity)), hCpos, ?_⟩
  intro x hx0 hx1
  have hsmall : x ≤ 1 / 32 := hx1.trans (min_le_left _ _)
  have hxlt : x < 1 := hsmall.trans_lt (by norm_num)
  obtain ⟨b, s, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef, hMass, hU⟩ := htilt hx0 hsmall
  let k := lowRateDimension p x
  let Q := (2 : ℝ) ^ k
  have hLower : x ^ (-p) ≤ Q := (lowRateAlphabet_bounds hp hx0 hxlt).1
  have hInv : Q⁻¹ ≤ x ^ p := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hLower
    rwa [Real.rpow_neg hx0.le, inv_inv] at h
  have hCube : x ^ p ≤ x ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hxlt.le hp3
  have hCorrection := (lowRateInnerHoeffdingCorrection_le_inv k).trans (hInv.trans hCube)
  have hxCube : x ^ 3 ≤ x := by
    have hxSq : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hxlt.le
    rw [pow_succ _ 2]
    exact mul_le_of_le_one_left hx0.le hxSq
  have hHalf : (C + 1) * x ≤ 1 / 2 := by
    have hxBound : x ≤ (2 * (C + 1))⁻¹ := (hx1.trans (min_le_right _ _)).trans (min_le_left _ _)
    rw [← one_div, le_div_iff₀ hC₂] at hxBound
    nlinarith only [hxBound]
  have hCubic : ((2 : ℝ) ^ k * UParam (lowRateLength c x k) (s : ℝ))⁻¹ +
      ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) ≤ (C + 1) * x ^ 3 := by
    calc
      _ ≤ C * x ^ 3 + x ^ 3 := add_le_add hMass hCorrection
      _ = _ := by ring
  have hyx : x ≤ y := (hx1.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hyPower : y ^ (p - D) = (1 / 4 : ℝ) / C := by
    unfold y
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hDp.ne', Real.rpow_one]
  have hUSmall : UParam (lowRateLength c x k) (s : ℝ) ≤ 1 / 4 := by
    calc
      _ ≤ C * x ^ (p - D) := hU
      _ ≤ C * y ^ (p - D) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hyx hDp.le) hC.le
      _ = _ := by rw [hyPower, ← mul_div_assoc, mul_comm C, mul_div_cancel_right₀ _ hC.ne']
  refine ⟨b, s, hb0, hb1, hs0, hsb, hbs, hAlgorithm, hRate, hbdef, hCubic, ?_, hUSmall⟩
  exact hCubic.trans ((mul_le_mul_of_nonneg_left hxCube hCpos.le).trans hHalf)

/-- The lower bound on the inner-rate coefficient gives a strict margin
between the limiting outer rate and half the balance coefficient. -/
theorem lowRate_halfBalance_margin {c : ℝ} (hc : Real.sqrt (2 / Real.log 2) < c) :
    0 < Real.sqrt (2 * Real.log 2) / 2 - 1 / c := by
  let a := Real.sqrt (2 * Real.log 2)
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hA : a / Real.log 2 = Real.sqrt (2 / Real.log 2) := lowRate_balanceScale_div_log_two
  have hc0 : 0 < c := (Real.sqrt_pos.mpr (by positivity)).trans hc
  have hsq : a ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have hprod : a / Real.log 2 * a = 2 := by
    rw [div_mul_eq_mul_div, ← pow_two, hsq, mul_div_cancel_right₀ _ hln.ne']
  have h := mul_lt_mul_of_pos_right hc ha
  rw [← hA, hprod] at h
  apply sub_pos.mpr
  apply (div_lt_iff₀ hc0).mpr
  nlinarith only [h]

/-- A small relative genus and small parameter-rounding errors ensure that
the lower tilted deviation is uniformly positive over outer codewords. -/
theorem lowRate_degree_lt_half_balance {x c a H b u γ : ℝ}
    (hx0 : 0 < x) (hρ : 0 < a / 2 - 1 / c)
    (hu : u ≤ x / c + x ^ 2) (hb : |b - a * x| ≤ H * x ^ 3)
    (hx : x ≤ (a / 2 - 1 / c) / 4)
    (hγ : γ ≤ (a / 2 - 1 / c) * x / 4)
    (hH : H * x ^ 2 ≤ (a / 2 - 1 / c) / 2) :
    u + γ < b / 2 := by
  have hρx := mul_pos hρ hx0
  have hx₂ := mul_le_mul_of_nonneg_right hx hx0.le
  have hHx := mul_le_mul_of_nonneg_right hH hx0.le
  have hLower := (abs_le.mp hb).1
  have hcx : x / c = (1 / c) * x := by rw [one_div, inv_mul_eq_div]
  rw [hcx] at hu
  nlinarith only [hρx, hx₂, hHx, hLower, hu, hγ]

/-- A uniform three-eighths bound on the selected inner moment discharges
the strict complemented-moment inequality for every alphabet size at least two. -/
theorem lowRate_innerMoment_lt_of_normalizer {k m : ℕ} (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s Q B : ℝ} (hs : 0 < s) (hQ : 2 ≤ Q) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 2)
    (hE : EsVal G s ≤ B) (hU : UParam m s ≤ 1 / 4) :
    ZVal G s < 1 - Q⁻¹ := by
  have hU0 : 0 ≤ UParam m s := by unfold UParam; positivity
  have hZ : ZVal G s ≤ 3 / 8 := by
    rw [lemma1_walsh_Z G (by linarith)]
    have hEB : UParam m s * (1 + EsVal G s) ≤ UParam m s * (1 + B) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) hU0
    have hUB : UParam m s * (1 + B) ≤ ((1 : ℝ) / 4) * (1 + B) :=
      mul_le_mul_of_nonneg_right hU (by positivity)
    linarith only [hEB, hUB, hB]
  have hQinv : Q⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hQ
  norm_num at hQinv
  linarith only [hQinv, hZ]

/-- The rational upper tilt has a uniform cubic error on the low-rate interval. -/
theorem thetaUpper_le_linear_cubic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    thetaUpper s ≤ 2 * s + (8 / 9 : ℝ) * s ^ 3 := by
  have hsq : s ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ (1 : ℝ) / 2 + s by positivity)]
  have hden : 0 < 3 * (1 - s ^ 2) := by linarith only [hsq]
  have hfrac : 2 * s ^ 3 / (3 * (1 - s ^ 2)) ≤ (8 / 9 : ℝ) * s ^ 3 := by
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_right hsq (pow_nonneg hs0 3)]
  exact add_le_add le_rfl hfrac

/-- Under linear bounds on the tilt and pole-degree ratios, the limiting
moment order per outer coordinate is bounded by a constant times `m x²`. -/
theorem lowRate_multiplier_limit_le {x s bPlus v S B U : ℝ} (m : ℕ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hsx : s ≤ S * x)
    (hB0 : 0 ≤ bPlus) (hBx : bPlus ≤ B * x)
    (hV0 : 0 ≤ v) (hUx : v ≤ U * x) :
    thetaUpper s * (bPlus * (m : ℝ) / 2 + v * (m : ℝ) / 2) ≤
      (3 * S * (B + U) / 2) * (m : ℝ) * x ^ 2 := by
  have hθ0 : 0 ≤ thetaUpper s := by
    unfold thetaUpper
    have hsq : s ^ 2 ≤ 1 / 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ (1 : ℝ) / 2 + s by positivity)]
    exact add_nonneg (mul_nonneg (by norm_num) hs0)
      (div_nonneg (by positivity) (by linarith only [hsq]))
  have hCube : s ^ 3 ≤ s := by
    have hs01 := hs1.trans (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    simpa only [pow_succ _ 2] using
      mul_le_of_le_one_left hs0 (pow_le_one₀ hs0 hs01 : s ^ 2 ≤ 1)
  have hθx : thetaUpper s ≤ 3 * S * x := by
    nlinarith only [thetaUpper_le_linear_cubic hs0 hs1, hCube, hs0, hsx]
  have hArg : bPlus * (m : ℝ) / 2 + v * (m : ℝ) / 2 ≤
      (B * x) * (m : ℝ) / 2 + (U * x) * (m : ℝ) / 2 :=
    add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBx (Nat.cast_nonneg _)) (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUx (Nat.cast_nonneg _)) (by norm_num))
  calc
    _ ≤ (3 * S * x) * ((B * x) * (m : ℝ) / 2 + (U * x) * (m : ℝ) / 2) :=
      mul_le_mul hθx hArg (by positivity) (hθ0.trans hθx)
    _ = _ := by ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [
      ``lowRate_balanceScale_div_log_two, ``lowRate_tiltNormalizer_upper,
      ``lowRate_exists_roundedTilt, ``lowRate_exists_innerPotential_tilt,
      ``lowRate_halfBalance_margin, ``lowRate_degree_lt_half_balance,
      ``lowRate_innerMoment_lt_of_normalizer, ``thetaUpper_le_linear_cubic,
      ``lowRate_multiplier_limit_le] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
