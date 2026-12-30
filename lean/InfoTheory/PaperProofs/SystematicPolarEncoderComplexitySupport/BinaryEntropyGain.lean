import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CapacityDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An explicit lower bound on the binary entropy gain at the low-entropy endpoint. -/

open InfoTheory Set

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem binEntropy_le_twice_log_term {p : ℝ} (hp : 0 < p) (hsmall : p ≤ 1 / 8) :
    Real.binEntropy p ≤ 2 * p * Real.log p⁻¹ := by
  have hr : 0 < 1 - p := by linarith
  have hrest : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    calc
      _ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hr)) hr.le
      _ = _ := by field_simp; ring
  have hinv : (8 : ℝ) ≤ p⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hp).2 (by linarith)
  have hlog : 1 ≤ Real.log p⁻¹ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hinv)
  unfold Real.binEntropy
  nlinarith only [hrest, mul_le_mul_of_nonneg_left hlog hp.le]

private theorem binEntropy_deriv_lower {p x : ℝ} (hp : 0 < p) (hsmall : p ≤ 1 / 8)
    (hpx : p ≤ x) (hxp : x ≤ 2 * p) : Real.log p⁻¹ / 2 ≤ deriv Real.binEntropy x := by
  have hx : 0 < x := hp.trans_le hpx
  have hr : 0 < 1 - x := by linarith
  have hinv : (8 / 3 : ℝ) ^ 2 ≤ p⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hp).2
    nlinarith only [hsmall]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < (8 / 3) ^ 2) hinv
  rw [Real.log_pow] at hlog
  have hlead := Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 4) (show 3 / 4 ≤ 1 - x by linarith)
  have htail := Real.log_le_log hx hxp
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne'] at htail
  have hratio : Real.log (8 / 3 : ℝ) = Real.log 2 - Real.log (3 / 4) := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    norm_num
  rw [hratio] at hlog
  rw [Real.deriv_binEntropy, Real.log_inv] at *
  linarith only [hlog, hlead, htail]

theorem binaryEntropy_parity_gain_of_small {p : ℝ} (hp : 0 ≤ p) (hsmall : p ≤ 1 / 8) :
    binaryEntropy p / 8 ≤ binaryEntropy (2 * p * (1 - p)) - binaryEntropy p := by
  rcases hp.eq_or_lt with hzero | hp
  · subst p
    norm_num [binaryEntropy, negPLogP, log2]
  let q := 2 * p * (1 - p)
  have hqp : p < q := by
    change p < 2 * p * (1 - p)
    nlinarith only [mul_pos hp (show 0 < 1 - 2 * p by linarith)]
  have hq2 : q ≤ 2 * p := by dsimp [q]; nlinarith only [sq_nonneg p]
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨x, hx, hslope⟩ := exists_deriv_eq_slope Real.binEntropy hqp
    Real.binEntropy_continuous.continuousOn (fun x hx =>
      (Real.differentiableAt_binEntropy (by linarith [hx.1]) (by linarith [hx.2])).differentiableWithinAt)
  have hderiv := binEntropy_deriv_lower hp hsmall hx.1.le (hx.2.le.trans hq2)
  rw [hslope] at hderiv
  have hgain := (le_div_iff₀ (sub_pos.mpr hqp)).1 hderiv
  have hdist : p / 2 ≤ q - p := by
    dsimp [q]
    nlinarith only [mul_nonneg hp.le (show 0 ≤ 1 / 2 - 2 * p by linarith)]
  have hlog_nonneg : 0 ≤ Real.log p⁻¹ / 2 := by
    apply div_nonneg (Real.log_nonneg _) (by norm_num)
    rw [← one_div]
    apply (le_div_iff₀ hp).2
    linarith
  have hmid := mul_le_mul_of_nonneg_left hdist hlog_nonneg
  have hup := binEntropy_le_twice_log_term hp hsmall
  have hbits : Real.binEntropy p / 8 ≤ Real.binEntropy q - Real.binEntropy p := by
    linarith only [hup, hmid, hgain]
  rw [Known.binaryEntropy_eq_binEntropy hp.le (by linarith),
    Known.binaryEntropy_eq_binEntropy (hp.trans hqp).le hq1]
  rw [← sub_div, div_right_comm]
  exact div_le_div_of_nonneg_right hbits (Real.log_nonneg (by norm_num))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
