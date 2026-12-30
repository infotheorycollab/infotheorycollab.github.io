import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBCoefficientLaw
import Lean.Util.CollectAxioms

/-! Evaluation of the exact Channel B generating function on the closed complex unit bidisk. -/

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem complex_factor_sum {a b : ℝ} (ha : 1 < a) (hab : a < b)
    {x : ℂ} (hx : ‖x‖ ≤ 1) :
    HasSum (fun n => (channelBFactorMass a b n : ℂ) * x ^ n)
      ((x + a) / (((a : ℂ) - x) * ((b : ℂ) - x))) := by
  have hb := ha.trans hab
  have hsmall {c : ℝ} (hc : 1 < c) : ‖(c : ℂ)⁻¹ * x‖ < 1 := by
    have hc₀ := zero_lt_one.trans hc
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc₀.le]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hc₀.le) hx).trans_lt (inv_lt_one_of_one_lt₀ hc)
  have hsep {c : ℝ} (hc : 1 < c) : (c : ℂ) - x ≠ 0 := by
    intro he
    have hn : c ≤ 1 := by
      rw [← sub_eq_zero.mp he, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hc).le] at hx
      exact hx
    exact hc.not_ge hn
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ha).ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hb).ne'
  have hab' : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  have hA := (hasSum_geometric_of_norm_lt_one (hsmall ha)).mul_left (2 / ((b : ℂ) - a))
  have hB := (hasSum_geometric_of_norm_lt_one (hsmall hb)).mul_left
    (((a : ℂ) + b) / ((b : ℂ) * ((b : ℂ) - a)))
  convert hA.sub hB using 1
  · ext n
    push_cast [channelBFactorMass]
    rw [mul_pow, mul_pow]
    ring
  · have haX : 1 - (a : ℂ)⁻¹ * x = ((a : ℂ) - x) / a := by
      field_simp [ha']
    have hbX : 1 - (b : ℂ)⁻¹ * x = ((b : ℂ) - x) / b := by
      field_simp [hb']
    rw [haX, hbX]
    field_simp [ha', hb', hab', hsep ha, hsep hb]
    ring

private theorem complex_shift_sum {a b : ℝ} {x s : ℂ}
    (h : HasSum (fun n => (channelBFactorMass a b n : ℂ) * x ^ n) s) :
    HasSum (fun n => (channelBShiftFactor a b n : ℂ) * x ^ n) (x * s) := by
  let f (n : ℕ) := (channelBShiftFactor a b n : ℂ) * x ^ n
  have htail : HasSum (fun n => f (n + 1)) (x * s) := by
    convert h.mul_left x using 1
    ext n
    simp only [f, channelBShiftFactor, pow_succ]
    ring
  have hf : Summable f := (summable_nat_add_iff 1).mp htail.summable
  apply hf.hasSum_iff.mpr
  rw [hf.tsum_eq_zero_add, htail.tsum_eq]
  simp [f, channelBShiftFactor]

private theorem complex_factor_norm {a b : ℝ} (ha : 1 < a) (hab : a < b)
    {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Summable (fun n => ‖(channelBFactorMass a b n : ℂ) * x ^ n‖) := by
  have hnorm (n : ℕ) : ‖channelBFactorMass a b n‖ = channelBFactorMass a b n :=
    Real.norm_of_nonneg (channel_b_factor_nonneg ha hab n)
  simpa only [norm_mul, Complex.norm_real, hnorm, norm_pow] using
    (channel_b_factor_series ha hab (norm_nonneg x) hx).1

private theorem complex_shift_norm {a b : ℝ} (ha : 1 < a) (hab : a < b)
    {x : ℂ} (hx : ‖x‖ ≤ 1) :
    Summable (fun n => ‖(channelBShiftFactor a b n : ℂ) * x ^ n‖) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [channelBShiftFactor, pow_succ, ← mul_assoc, norm_mul] using
    (complex_factor_norm ha hab hx).mul_right ‖x‖

/-- Evaluate the coefficient series on the whole closed complex unit bidisk. -/
theorem channel_b_complex_pgf {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (∑' z : ℕ × ℕ, (channelBCoefficient r s z : ℂ) * (x ^ z.1 * y ^ z.2)) =
      (channelBRationalNorm r s : ℂ) *
        ((x + r) * (y + s) * ((r : ℂ) * s - x * y) /
          (((r : ℂ) - x) * ((s : ℂ) - y) * ((r : ℂ) * s - x) * ((r : ℂ) * s - y))) := by
  have hrR := lt_mul_of_one_lt_right (zero_lt_one.trans hr) hs
  have hsR := lt_mul_of_one_lt_left (zero_lt_one.trans hs) hr
  have hF := complex_factor_sum hr hrR hx
  have hG := complex_factor_sum hs hsR hy
  have hF' := (complex_shift_sum hF).tsum_eq
  have hG' := (complex_shift_sum hG).tsum_eq
  let F (n : ℕ) := (channelBFactorMass r (r*s) n : ℂ) * x ^ n
  let G (n : ℕ) := (channelBFactorMass s (r*s) n : ℂ) * y ^ n
  let F' (n : ℕ) := (channelBShiftFactor r (r*s) n : ℂ) * x ^ n
  let G' (n : ℕ) := (channelBShiftFactor s (r*s) n : ℂ) * y ^ n
  have hf : Summable (fun n => ‖F n‖) := complex_factor_norm hr hrR hx
  have hg : Summable (fun n => ‖G n‖) := complex_factor_norm hs hsR hy
  have hf' : Summable (fun n => ‖F' n‖) := complex_shift_norm hr hrR hx
  have hg' : Summable (fun n => ‖G' n‖) := complex_shift_norm hs hsR hy
  have hU := summable_mul_of_summable_norm hf hg
  have hV := summable_mul_of_summable_norm hf' hg'
  have hEq (z : ℕ × ℕ) : (channelBCoefficient r s z : ℂ) * (x ^ z.1 * y ^ z.2) =
      (channelBRationalNorm r s : ℂ) * (((r : ℂ) * s) * (F z.1 * G z.2) - F' z.1 * G' z.2) := by
    dsimp only [channelBCoefficient, F, G, F', G']
    push_cast
    ring
  have hFsum := hF.tsum_eq
  have hGsum := hG.tsum_eq
  change (∑' n, F n) = _ at hFsum
  change (∑' n, G n) = _ at hGsum
  change (∑' n, F' n) = _ at hF'
  change (∑' n, G' n) = _ at hG'
  simp_rw [hEq]
  rw [tsum_mul_left, (hU.mul_left _).tsum_sub hV, tsum_mul_left,
    ← tsum_mul_tsum_of_summable_norm hf hg, ← tsum_mul_tsum_of_summable_norm hf' hg',
    hFsum, hGsum, hF', hG']
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The normalized probability law has the same complex generating function. -/
theorem channel_b_coefficient_pmf_pgf_complex {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (∑' z : ℕ × ℕ, ((channelBCoefficientPMF r s hr hs z).toReal : ℂ) * (x ^ z.1 * y ^ z.2)) =
      (channelBRationalNorm r s : ℂ) *
        ((x + r) * (y + s) * ((r : ℂ) * s - x * y) /
          (((r : ℂ) - x) * ((s : ℂ) - y) * ((r : ℂ) * s - x) * ((r : ℂ) * s - y))) := by
  have hm (z : ℕ × ℕ) : (channelBCoefficientPMF r s hr hs z).toReal =
      channelBCoefficient r s z := ENNReal.toReal_ofReal (channel_b_coefficient_nonneg hr hs z)
  simp_rw [hm]
  exact channel_b_complex_pgf hr hs hx hy

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_complex_pgf, ``channel_b_coefficient_pmf_pgf_complex] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
