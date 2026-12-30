import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT

/-!
# Pointwise weighted KKT remainder bounds

The algebraic estimates separate the log-ratio linearization from the
choice of the Poisson output weight.
-/

open Real

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem sqrt_div_weight_factor {η w q : ℝ} (hη : 0 ≤ η)
    (hw : 0 < w) (hq : 0 < q) :
    Real.sqrt (η / w) / q = (w * q)⁻¹ * Real.sqrt (η * w) := by
  rw [Real.sqrt_div hη, Real.sqrt_mul hη]
  have hne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hsq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  field_simp [hq.ne', hw.ne', hne]
  nlinarith only [congrArg (fun z : ℝ => Real.sqrt η * z) hsq]

/-- The weighted log-ratio remainder is controlled by the centered weighted
output and the omitted reference tail. The weight can be any nonnegative
real number. -/
theorem weighted_kkt_remainder_pointwise {η w q qA qB c : ℝ}
    (hη : 0 ≤ η) (hw : 0 < w) (hq : 0 < q) (hA : 0 < qA) (hc : 0 < c)
    (hratio : |qA / q - 1| ≤ 1 / 200) (hwq : |w * q / c - 1| ≤ 1 / 1000)
    (hBq : qB ≤ q) (htail : Real.sqrt (η / w) * ((q - qB) / q) ≤ 1 / 2) :
    let W := Real.sqrt (η * w) * (qB - qA)
    let R := Real.sqrt (η / w) * Real.log (qA / q) + c⁻¹ * W
    R ^ 2 ≤ (1 / (20 * c)) ^ 2 * W ^ 2 + 2 := by
  intro W R
  let s := Real.sqrt (η / w)
  let E := s * ((q - qB) / q)
  let T := s * (Real.log (qA / q) - (qA - q) / q)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hE : 0 ≤ E := mul_nonneg hs (div_nonneg (sub_nonneg.mpr hBq) hq.le)
  have htail' : E ≤ 1 / 2 := htail
  have hfac : s / q = (w * q)⁻¹ * Real.sqrt (η * w) :=
    sqrt_div_weight_factor hη hw hq
  have hR : R = T + (c⁻¹ - (w * q)⁻¹) * W - E := by
    have hlin : s * ((qA - q) / q) = -(w * q)⁻¹ * W - E := by
      calc s * ((qA - q) / q) = -(s / q) * (qB - qA) - E := by dsimp [E]; ring
        _ = _ := by rw [hfac]; dsimp [W]; ring
    change s * Real.log (qA / q) + c⁻¹ * W = _
    dsimp [T]
    linarith only [hlin, show s * (Real.log (qA / q) - (qA - q) / q) =
      s * Real.log (qA / q) - s * ((qA - q) / q) by ring,
      show (c⁻¹ - (w * q)⁻¹) * W = c⁻¹ * W - (w * q)⁻¹ * W by ring]
  have hT : |T| ≤ (1 / 100 : ℝ) * ((w * q)⁻¹ * |W| + E) := by
    have hre := (log_ratio_bulk_approx hA hq (hratio.trans (by norm_num))).2
    have hsmall : 2 * |qA / q - 1| * |qA - q| / q ≤
        (1 / 100 : ℝ) * (|qA - q| / q) := by
      rw [show (1 / 100 : ℝ) * (|qA - q| / q) = (2 * (1 / 200 : ℝ) * |qA - q|) / q by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num))
          (abs_nonneg _)) hq.le
    have htri : |qA - q| ≤ |qB - qA| + (q - qB) := by
      have h := abs_sub (-(qB - qA)) (q - qB)
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hBq)] at h
      convert h using 2 <;> ring
    have hwabs : s * (|qB - qA| / q) = (w * q)⁻¹ * |W| := by
      calc s * (|qB - qA| / q) = (s / q) * |qB - qA| := by ring
        _ = _ := by rw [hfac]; dsimp [W]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    rw [show T = s * (Real.log (qA / q) - (qA - q) / q) by rfl,
      abs_mul, abs_of_nonneg hs]
    calc s * |Real.log (qA / q) - (qA - q) / q| ≤
        s * ((1 / 100 : ℝ) * ((|qB - qA| + (q - qB)) / q)) :=
      mul_le_mul_of_nonneg_left ((hre.trans hsmall).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right htri hq.le) (by norm_num))) hs
    _ = _ := by rw [add_div, show s * ((1 / 100 : ℝ) * (|qB - qA| / q + (q - qB) / q)) =
          (1 / 100 : ℝ) * (s * (|qB - qA| / q) + E) by dsimp [E]; ring, hwabs]
  have hwq_pos : 0 < w * q := mul_pos hw hq
  have hlo : (999 / 1000 : ℝ) * c ≤ w * q := by
    apply (le_div_iff₀ hc).mp
    linarith only [(abs_le.mp hwq).1]
  have hinv : (w * q)⁻¹ ≤ (1000 / 999 : ℝ) * c⁻¹ := by
    rw [inv_le_comm₀ hwq_pos (by positivity)]
    rw [show ((1000 / 999 : ℝ) * c⁻¹)⁻¹ = (999 / 1000 : ℝ) * c by field_simp [hc.ne']]
    exact hlo
  have hdiff : |c⁻¹ - (w * q)⁻¹| ≤ (1 / 500 : ℝ) * c⁻¹ := by
    rw [show c⁻¹ - (w * q)⁻¹ = (w * q / c - 1) / (w * q) by
          field_simp [hw.ne', hq.ne', hc.ne'], abs_div, abs_of_pos hwq_pos]
    calc |w * q / c - 1| / (w * q) ≤ (1 / 1000 : ℝ) / (w * q) :=
      div_le_div_of_nonneg_right hwq hwq_pos.le
    _ ≤ (1 / 500 : ℝ) * c⁻¹ := by
      rw [div_eq_mul_inv]
      calc (1 / 1000 : ℝ) * (w * q)⁻¹ ≤ (1 / 1000 : ℝ) * ((1000 / 999 : ℝ) * c⁻¹) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hc.le)
  have hRabs : |R| ≤ (1 / (40 * c)) * |W| + 1 := by
    rw [hR]
    have htri := abs_sub (T + (c⁻¹ - (w * q)⁻¹) * W) E
    rw [abs_of_nonneg hE] at htri
    have htri' := abs_add_le T ((c⁻¹ - (w * q)⁻¹) * W)
    rw [abs_mul (c⁻¹ - (w * q)⁻¹) W] at htri'
    have hm := mul_le_mul_of_nonneg_right hdiff (abs_nonneg W)
    have hm' := mul_le_mul_of_nonneg_right hinv (abs_nonneg W)
    have hcoef : ((1 / 100 : ℝ) * (1000 / 999) + 1 / 500) * c⁻¹ * |W| ≤
        (1 / (40 * c)) * |W| := by
      rw [show (1 : ℝ) / (40 * c) = (1 / 40 : ℝ) * c⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr hc.le)) (abs_nonneg W)
    linarith only [htri, htri', hT, hm, hm', hcoef, htail']
  let v := (1 / (40 * c)) * |W|
  calc R ^ 2 = |R| ^ 2 := (sq_abs _).symm
    _ ≤ (v + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hRabs 2
    _ ≤ (2 * v) ^ 2 + 2 := by nlinarith only [sq_nonneg (v - 1), sq_nonneg v]
    _ = _ := by
      rw [show 2 * v = (1 / (20 * c)) * |W| by dsimp [v]; ring, mul_pow, sq_abs]

run_cmd do
  for declaration in #[``weighted_kkt_remainder_pointwise] do
    let extra := (← Lean.collectAxioms declaration).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
