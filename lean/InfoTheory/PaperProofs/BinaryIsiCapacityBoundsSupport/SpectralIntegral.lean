module
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.SzegoPeak
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The logarithmic spectral integral in the dicode order-one upper bound. -/

@[expose] public section
noncomputable section

open Complex Metric Set
open scoped Interval

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

private theorem circleAverage_log_linear (a b : ℝ) (hab : |b| < a) :
    Real.circleAverage (fun z : ℂ => Real.log (a - b * z.re)) 0 1 =
      Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2) := by
  let d := Real.sqrt (a ^ 2 - b ^ 2)
  let c := (a + d) / 2
  let q := b / (2 * c)
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hrad : 0 ≤ a ^ 2 - b ^ 2 := by
    have hs := (sq_lt_sq₀ (abs_nonneg b) ha.le).mpr hab
    rw [sq_abs] at hs
    linarith
  have hdsq : d ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hrad
  have hc : 0 < c := by dsimp [c]; linarith
  have hc2 : 0 < 2 * c := mul_pos (by norm_num) hc
  have hq : |q| < 1 := by
    rw [show q = b / (2 * c) from rfl, abs_div, abs_of_pos hc2, div_lt_iff₀ hc2]
    dsimp [c]
    linarith
  have hb : 2 * c * q = b := by
    dsimp [q]
    field_simp [hc.ne']
  have hpoly : c + c * q ^ 2 = a := by
    dsimp [q]
    field_simp [hc.ne']
    dsimp [c]
    nlinarith only [hdsq]
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa using hq
  let f : ℂ → ℝ := fun z => Real.log ‖z - (q : ℂ)‖
  have hfi : CircleIntegrable f 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ => z - (q : ℂ))
      (fun _ _ => by fun_prop)
  calc
    Real.circleAverage (fun z : ℂ => Real.log (a - b * z.re)) 0 1 =
        Real.circleAverage ((fun _ => Real.log c) + (fun z => (2 : ℝ) • f z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz_norm : ‖z‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
      have hze : z ≠ (q : ℂ) := by
        intro he
        rw [← he, hz_norm] at hqnorm
        exact (lt_irrefl 1 hqnorm)
      have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have hnorm_one : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, hz_norm, one_pow]
        simpa only [Complex.normSq_apply, pow_two] using hnorm_one
      have hnorm : ‖z - (q : ℂ)‖ ^ 2 = 1 - 2 * q * z.re + q ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero]
        nlinarith only [hz_sq]
      have hfactor : a - b * z.re = c * ‖z - (q : ℂ)‖ ^ 2 := by
        rw [hnorm, ← hb, ← hpoly]
        ring
      change Real.log (a - b * z.re) = Real.log c + (2 : ℝ) * Real.log ‖z - (q : ℂ)‖
      rw [hfactor, Real.log_mul hc.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hze))),
        Real.log_pow]
      norm_num
    _ = Real.log c := by
      rw [Real.circleAverage_add (circleIntegrable_const _ _ _)
          (hfi.const_fun_smul (a := (2 : ℝ))),
        Real.circleAverage_const, Real.circleAverage_fun_smul]
      have hfzero : Real.circleAverage f 0 1 = 0 :=
        circleAverage_log_norm_sub_const₀ hqnorm
      rw [hfzero, smul_zero, add_zero]

/-- The normalized logarithmic integral used in the proof of Proposition 1. -/
theorem integral_log_linear_cos (a b : ℝ) (hab : |b| < a) :
    (2 * Real.pi)⁻¹ * (∫ w in (-Real.pi)..Real.pi, Real.log (a - b * Real.cos w)) =
      Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2) := by
  have h := circleAverage_log_linear a b hab
  rw [Real.circleAverage_def] at h
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
    smul_eq_mul] at h
  let f := fun w : ℝ => Real.log (a - b * Real.cos w)
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro w
    dsimp [f]
    rw [Real.cos_periodic w]
  have hinterval : (∫ w in (-Real.pi)..Real.pi, f w) = ∫ w in (0 : ℝ)..2 * Real.pi, f w := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hf.intervalIntegral_add_eq (-Real.pi) 0
  rw [hinterval]
  exact h

/-- The dicode spectral envelope for a stationary binary chain of order one. The factor
`ν` is the symbol variance, and `lam` is the nonconstant eigenvalue of its transition matrix. -/
def orderOneSpectrum (lam ν w : ℝ) : ℝ :=
  ν * (2 * (1 - Real.cos w) * (1 - lam ^ 2)) / (1 + lam ^ 2 - 2 * lam * Real.cos w)

/-- The Gaussian log-spectral rate of that spectrum in nats per symbol. -/
def orderOneSpectralRate (lam ν s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ / 2 * (∫ w in (-Real.pi)..Real.pi,
    Real.log (1 + s ^ 2 * orderOneSpectrum lam ν w))

private theorem linear_cos_pos {a b : ℝ} (h : |b| < a) (w : ℝ) :
    0 < a - b * Real.cos w := by
  have hmul : b * Real.cos w ≤ |b| := calc
    b * Real.cos w ≤ |b * Real.cos w| := le_abs_self _
    _ ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one w)
  linarith

private theorem orderOne_denom_pos {lam : ℝ} (h : |lam| < 1) (w : ℝ) :
    0 < 1 + lam ^ 2 - 2 * lam * Real.cos w := by
  apply linear_cos_pos
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr h), sq_abs lam]

private theorem orderOneSpectralRate_one {lam s : ℝ} (h : |lam| < 1) :
    orderOneSpectralRate lam 1 s = SzegoPeak.G lam s := by
  let a := 1 + lam ^ 2 + 2 * s ^ 2 * (1 - lam ^ 2)
  let b := 2 * lam + 2 * s ^ 2 * (1 - lam ^ 2)
  let a₀ := 1 + lam ^ 2
  let b₀ := 2 * lam
  have h₀ : |b₀| < a₀ := by
    dsimp [b₀, a₀]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [sq_pos_of_pos (sub_pos.mpr h), sq_abs lam]
  have hlam_sq : lam ^ 2 < 1 := by
    simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg lam) (by norm_num : (0 : ℝ) ≤ 1)).mpr h
  have hab : |b| < a := by
    apply abs_lt.mpr
    obtain ⟨hl, hr⟩ := abs_lt.mp h₀
    have hterm : 0 ≤ 2 * s ^ 2 * (1 - lam ^ 2) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hlam_sq.le)
    dsimp [a, b]
    dsimp [a₀, b₀] at hl hr
    constructor <;> linarith
  have hfun (w : ℝ) :
      Real.log (1 + s ^ 2 * orderOneSpectrum lam 1 w) =
        Real.log (a - b * Real.cos w) - Real.log (a₀ - b₀ * Real.cos w) := by
    have hd := linear_cos_pos h₀ w
    rw [← Real.log_div (linear_cos_pos hab w).ne' hd.ne']
    congr 1
    change 1 + s ^ 2 * orderOneSpectrum lam 1 w = (a - b * Real.cos w) /
      (1 + lam ^ 2 - 2 * lam * Real.cos w)
    unfold orderOneSpectrum
    have hden := orderOne_denom_pos h w
    apply (eq_div_iff hden.ne').mpr
    rw [add_mul, one_mul, mul_assoc (s ^ 2), div_mul_cancel₀ _ hden.ne']
    dsimp [a, b]
    ring
  have hcont {u v : ℝ} (huv : |v| < u) : Continuous (fun w => Real.log (u - v * Real.cos w)) :=
    (continuous_const.sub (continuous_const.mul Real.continuous_cos)).log
      (fun w => (linear_cos_pos huv w).ne')
  have hsqrt : Real.sqrt (a₀ ^ 2 - b₀ ^ 2) = 1 - lam ^ 2 := by
    rw [show a₀ ^ 2 - b₀ ^ 2 = (1 - lam ^ 2) ^ 2 by dsimp [a₀, b₀]; ring,
      Real.sqrt_sq (sub_nonneg.mpr hlam_sq.le)]
  have hnorm : (a₀ + Real.sqrt (a₀ ^ 2 - b₀ ^ 2)) / 2 = 1 := by
    rw [hsqrt]
    dsimp [a₀]
    ring
  unfold orderOneSpectralRate
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub ((hcont hab).intervalIntegrable _ _)
      ((hcont h₀).intervalIntegrable _ _)]
  rw [div_mul_eq_mul_div, mul_sub, integral_log_linear_cos a b hab,
    integral_log_linear_cos a₀ b₀ h₀, hnorm, Real.log_one, sub_zero]
  change _ / 2 = (1 / 2) * Real.log ((a + Real.sqrt (a ^ 2 - b ^ 2)) / 2)
  ring

/-- Replacing the binary symbol variance by one gives the order-one upper bound `G`. -/
theorem orderOneSpectralRate_le {lam ν s : ℝ} (h : |lam| < 1) (hν : ν ∈ Icc (0 : ℝ) 1) :
    orderOneSpectralRate lam ν s ≤ SzegoPeak.G lam s := by
  rw [← orderOneSpectralRate_one (s := s) h]
  unfold orderOneSpectralRate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlam_sq : lam ^ 2 < 1 := by
    simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg lam) (by norm_num : (0 : ℝ) ≤ 1)).mpr h
  have hnum (w : ℝ) : 0 ≤ 2 * (1 - Real.cos w) * (1 - lam ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one w)))
      (sub_nonneg.mpr hlam_sq.le)
  have hspec (v : ℝ) (hv : 0 ≤ v) (w : ℝ) : 0 ≤ orderOneSpectrum lam v w := by
    dsimp [orderOneSpectrum]
    exact div_nonneg (mul_nonneg hv (hnum w)) (orderOne_denom_pos h w).le
  have harg (v : ℝ) (hv : 0 ≤ v) (w : ℝ) : 0 < 1 + s ^ 2 * orderOneSpectrum lam v w :=
    by linarith [mul_nonneg (sq_nonneg s) (hspec v hv w)]
  have hcont (v : ℝ) (hv : 0 ≤ v) :
      Continuous (fun w => Real.log (1 + s ^ 2 * orderOneSpectrum lam v w)) := by
    have hspec_cont : Continuous (orderOneSpectrum lam v) := by
      unfold orderOneSpectrum
      apply Continuous.div (by fun_prop) (by fun_prop)
      exact fun w => (orderOne_denom_pos h w).ne'
    exact (continuous_const.add (continuous_const.mul hspec_cont)).log (fun w => (harg v hv w).ne')
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((hcont ν hν.1).intervalIntegrable _ _) ((hcont 1 zero_le_one).intervalIntegrable _ _) ?_
  intro w _
  apply Real.log_le_log (harg ν hν.1 w)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hν.2 (hnum w))
    (orderOne_denom_pos h w).le

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
