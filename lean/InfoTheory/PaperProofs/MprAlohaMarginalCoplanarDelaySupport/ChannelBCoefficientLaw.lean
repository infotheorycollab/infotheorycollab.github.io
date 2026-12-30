import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBGeometricFactors
import Mathlib.Analysis.Complex.Norm
import Lean.Util.CollectAxioms

/-! The absolutely summable coefficients of the rational Channel B PGF. -/

open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def channelBRationalNorm (r s : ℝ) : ℝ :=
  (r - 1) * (s - 1) * (r * s - 1) / ((r + 1) * (s + 1))

/-- Coefficient of the rational series with poles at `r`, `s`, and `r*s`. -/
def channelBCoefficient (r s : ℝ) (z : ℕ × ℕ) : ℝ :=
  channelBRationalNorm r s *
    ((r * s) * (channelBFactorMass r (r * s) z.1 * channelBFactorMass s (r * s) z.2) -
      channelBShiftFactor r (r * s) z.1 * channelBShiftFactor s (r * s) z.2)

def channelBRationalFunction (r s x y : ℝ) : ℝ :=
  channelBRationalNorm r s *
    ((x + r) * (y + s) * (r * s - x * y) /
      ((r - x) * (s - y) * (r * s - x) * (r * s - y)))

theorem channel_b_coefficient_nonneg {r s : ℝ} (hr : 1 < r) (hs : 1 < s) (z : ℕ × ℕ) :
    0 ≤ channelBCoefficient r s z := by
  have hr₀ := zero_lt_one.trans hr
  have hs₀ := zero_lt_one.trans hs
  have hrR : r < r * s := lt_mul_of_one_lt_right hr₀ hs
  have hsR : s < r * s := lt_mul_of_one_lt_left hs₀ hr
  have hn : 0 ≤ channelBRationalNorm r s := by
    unfold channelBRationalNorm
    have hR : 0 < r*s - 1 := sub_pos.mpr (hr.trans hrR)
    positivity
  unfold channelBCoefficient
  apply mul_nonneg hn
  apply sub_nonneg.mpr
  rcases z with ⟨i, j⟩
  cases i with
  | zero =>
    simp only [channelBShiftFactor, zero_mul]
    exact mul_nonneg (mul_nonneg hr₀.le hs₀.le)
      (mul_nonneg (channel_b_factor_nonneg hr hrR 0) (channel_b_factor_nonneg hs hsR j))
  | succ i =>
    cases j with
    | zero =>
      simp only [channelBShiftFactor, mul_zero]
      exact mul_nonneg (mul_nonneg hr₀.le hs₀.le)
        (mul_nonneg (channel_b_factor_nonneg hr hrR (i+1)) (channel_b_factor_nonneg hs hsR 0))
    | succ j =>
      have h₁ : channelBFactorMass r (r*s) i ≤ r * channelBFactorMass r (r*s) (i+1) := by
        simpa only [← mul_assoc, mul_inv_cancel₀ hr₀.ne', one_mul] using
          mul_le_mul_of_nonneg_left (channel_b_factor_ratio hr hrR i) hr₀.le
      have h₂ : channelBFactorMass s (r*s) j ≤ s * channelBFactorMass s (r*s) (j+1) := by
        simpa only [← mul_assoc, mul_inv_cancel₀ hs₀.ne', one_mul] using
          mul_le_mul_of_nonneg_left (channel_b_factor_ratio hs hsR j) hs₀.le
      have hm := mul_le_mul h₁ h₂ (channel_b_factor_nonneg hs hsR j)
        (mul_nonneg hr₀.le (channel_b_factor_nonneg hr hrR (i+1)))
      exact hm.trans_eq (by ring)

private theorem channel_b_prod_series (f g : ℕ → ℝ) (hf₀ : ∀ n, 0 ≤ f n) (hg₀ : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun z : ℕ × ℕ => f z.1 * g z.2) ∧
      (∑' z : ℕ × ℕ, f z.1 * g z.2) = (∑' n, f n) * ∑' n, g n := by
  have hs := (summable_prod_of_nonneg (f := fun z => f z.1 * g z.2)
    (fun z => mul_nonneg (hf₀ z.1) (hg₀ z.2))).2
    ⟨fun i => hg.mul_left (f i), by simp_rw [tsum_mul_left]; exact hf.mul_right _⟩
  exact ⟨hs, (hf.tsum_mul_tsum hg hs).symm⟩

/-- The generating function is the rational expression, with convergence
also at the edges of the closed unit square. -/
theorem channel_b_coefficient_series {r s x y : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    Summable (fun z : ℕ × ℕ => channelBCoefficient r s z * (x ^ z.1 * y ^ z.2)) ∧
      (∑' z : ℕ × ℕ, channelBCoefficient r s z * (x ^ z.1 * y ^ z.2)) =
      channelBRationalFunction r s x y := by
  have hrR : r < r * s := lt_mul_of_one_lt_right (zero_lt_one.trans hr) hs
  have hsR : s < r * s := lt_mul_of_one_lt_left (zero_lt_one.trans hs) hr
  obtain ⟨hF, hFsum⟩ := channel_b_factor_series hr hrR hx₀ hx₁
  obtain ⟨hG, hGsum⟩ := channel_b_factor_series hs hsR hy₀ hy₁
  obtain ⟨hFs, hFssum⟩ := channel_b_shift_factor_series hr hrR hx₀ hx₁
  obtain ⟨hGs, hGssum⟩ := channel_b_shift_factor_series hs hsR hy₀ hy₁
  let F := fun n => channelBFactorMass r (r*s) n * x ^ n
  let G := fun n => channelBFactorMass s (r*s) n * y ^ n
  let F' := fun n => channelBShiftFactor r (r*s) n * x ^ n
  let G' := fun n => channelBShiftFactor s (r*s) n * y ^ n
  have hf (n : ℕ) : 0 ≤ F n := mul_nonneg (channel_b_factor_nonneg hr hrR n) (pow_nonneg hx₀ _)
  have hg (n : ℕ) : 0 ≤ G n := mul_nonneg (channel_b_factor_nonneg hs hsR n) (pow_nonneg hy₀ _)
  have hf' (n : ℕ) : 0 ≤ F' n := by
    cases n
    · simp [F', channelBShiftFactor]
    · exact mul_nonneg (channel_b_factor_nonneg hr hrR _) (pow_nonneg hx₀ _)
  have hg' (n : ℕ) : 0 ≤ G' n := by
    cases n
    · simp [G', channelBShiftFactor]
    · exact mul_nonneg (channel_b_factor_nonneg hs hsR _) (pow_nonneg hy₀ _)
  obtain ⟨hU, hUsum⟩ := channel_b_prod_series F G hf hg hF hG
  obtain ⟨hV, hVsum⟩ := channel_b_prod_series F' G' hf' hg' hFs hGs
  have he (z : ℕ × ℕ) : channelBCoefficient r s z * (x ^ z.1 * y ^ z.2) =
      channelBRationalNorm r s * ((r*s) * (F z.1 * G z.2) - F' z.1 * G' z.2) := by
    dsimp only [channelBCoefficient, F, G, F', G']
    ring
  change (∑' n, F n) = _ at hFsum
  change (∑' n, G n) = _ at hGsum
  change (∑' n, F' n) = _ at hFssum
  change (∑' n, G' n) = _ at hGssum
  simp_rw [he]
  refine ⟨((hU.mul_left (r*s)).sub hV).mul_left _, ?_⟩
  rw [tsum_mul_left, (hU.mul_left (r*s)).tsum_sub hV, tsum_mul_left, hUsum, hVsum,
    hFsum, hGsum, hFssum, hGssum]
  unfold channelBRationalFunction
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The coefficient series converges absolutely on the entire closed
complex unit bidisk. -/
theorem channel_b_coefficient_abs_summable {r s : ℝ} (hr : 1 < r) (hs : 1 < s)
    {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Summable (fun z : ℕ × ℕ => ‖(channelBCoefficient r s z : ℂ) * (x ^ z.1 * y ^ z.2)‖) := by
  have hc := (channel_b_coefficient_series hr hs (x := 1) (y := 1)
    zero_le_one le_rfl zero_le_one le_rfl).1
  simp only [one_pow, mul_one] at hc
  apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  have hz := channel_b_coefficient_nonneg hr hs z
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz, norm_mul, norm_pow, norm_pow]
  exact mul_le_of_le_one_right hz (mul_le_one₀ (pow_le_one₀ (norm_nonneg x) hx)
    (pow_nonneg (norm_nonneg y) _) (pow_le_one₀ (norm_nonneg y) hy))

theorem channel_b_rational_normalized {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    channelBRationalFunction r s 1 1 = 1 := by
  have hR : 1 < r*s := hr.trans (lt_mul_of_one_lt_right (zero_lt_one.trans hr) hs)
  unfold channelBRationalFunction channelBRationalNorm
  field_simp [(sub_pos.mpr hr).ne', (sub_pos.mpr hs).ne', (sub_pos.mpr hR).ne',
    (show r+1 ≠ 0 by linarith), (show s+1 ≠ 0 by linarith)] <;> ring

/-- The candidate is a probability law. In particular its coefficients are
absolutely summable, which also follows directly from the geometric factors. -/
def channelBCoefficientPMF (r s : ℝ) (hr : 1 < r) (hs : 1 < s) : PMF (ℕ × ℕ) :=
  ⟨fun z => ENNReal.ofReal (channelBCoefficient r s z), ENNReal.summable.hasSum_iff.2 (by
    have h := channel_b_coefficient_series hr hs (x := 1) (y := 1) zero_le_one le_rfl zero_le_one le_rfl
    simp only [one_pow, mul_one] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (channel_b_coefficient_nonneg hr hs) h.1,
      h.2, channel_b_rational_normalized hr hs, ENNReal.ofReal_one])⟩

theorem channel_b_coefficient_pmf_pgf {r s x y : ℝ} (hr : 1 < r) (hs : 1 < s)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    (∑' z : ℕ × ℕ, (channelBCoefficientPMF r s hr hs z).toReal * (x ^ z.1 * y ^ z.2)) =
      channelBRationalFunction r s x y := by
  have he (z : ℕ × ℕ) : (channelBCoefficientPMF r s hr hs z).toReal = channelBCoefficient r s z :=
    ENNReal.toReal_ofReal (channel_b_coefficient_nonneg hr hs z)
  simp_rw [he]
  exact (channel_b_coefficient_series hr hs hx₀ hx₁ hy₀ hy₁).2

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_coefficient_nonneg, ``channel_b_coefficient_series,
      ``channel_b_coefficient_abs_summable, ``channel_b_rational_normalized,
      ``channel_b_coefficient_pmf_pgf] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
