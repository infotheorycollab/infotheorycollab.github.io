import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianCurvature

/-! A positive-term expansion of the Gaussian central probability.
The residual is an even truncated moment, so the argument needs no sign or
precision assumption about cancellation in the exponential Taylor series. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open MeasureTheory Real
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalCdf normalPdf_pos normalCdf_pos integrable_normalPdf
   integrable_normalPdf_mul hasDerivAt_normalPdf hasDerivAt_normalCdf)

noncomputable def central (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, u^(2*n) * normalPdf u

private theorem zero_cdf : normalCdf 0 = 1/2 := by
  have h := gaussianPlus_neg 0
  rw [neg_zero, gaussianPlus_eq_normalCdf] at h
  linarith

theorem central_zero (t : ℝ) : central 0 t = normalCdf t - 1/2 := by
  simp only [central, mul_zero, pow_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_normalCdf u) integrable_normalPdf.intervalIntegrable, zero_cdf]

theorem central_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ central n t ∧ central n t ≤ t^(2*n) := by
  refine ⟨intervalIntegral.integral_nonneg ht (fun u hu =>
    mul_nonneg (pow_nonneg hu.1 _) (normalPdf_pos u).le), ?_⟩
  have h := intervalIntegral.integral_mono_on ht
    (integrable_normalPdf_mul (2*n)).intervalIntegrable
    (integrable_normalPdf.const_mul (t^(2*n))).intervalIntegrable
    (fun u hu => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 _) (normalPdf_pos u).le)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_normalCdf u) integrable_normalPdf.intervalIntegrable, zero_cdf] at h
  have hq := normalCdf_pos (-t)
  rw [← gaussianPlus_eq_normalCdf, gaussianPlus_neg, gaussianPlus_eq_normalCdf] at hq
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith))

theorem central_succ (n : ℕ) (t : ℝ) :
    central (n+1) t = (2*(n:ℝ)+1) * central n t - t^(2*n+1)*normalPdf t := by
  have hd (x : ℝ) : HasDerivAt (fun z : ℝ => z^(2*n+1) * normalPdf z)
      ((2*(n:ℝ)+1)*(x^(2*n) * normalPdf x) - x^(2*(n+1)) * normalPdf x) x := by
    convert ((hasDerivAt_id' x).pow (2*n+1)).mul (hasDerivAt_normalPdf x) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.mul_add, Nat.mul_one, pow_succ, Pi.mul_apply, Pi.pow_apply]
    ring
  have h₁ := ((integrable_normalPdf_mul (2*n)).const_mul (2*(n:ℝ)+1)).intervalIntegrable
    (a := 0) (b := t)
  have h₂ := (integrable_normalPdf_mul (2*(n+1))).intervalIntegrable (a := 0) (b := t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (h₁.sub h₂)
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul,
    zero_pow (by omega : 2*n+1 ≠ 0), zero_mul, sub_zero] at h
  unfold central
  linarith

/-- Scaled numerator for the coefficient of the density at t = a/b. -/
def coeff (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*n+1)*b^2*coeff a b n + b*a^(2*n+1)

def denom (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*b^2*denom b n

theorem denom_pos {b : ℕ} (hb : 0 < b) (n : ℕ) : 0 < denom b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [denom]; positivity

theorem scaled_moment (a b n : ℕ) {t : ℝ} (ht : (b:ℝ)*t = a) :
    (denom b n : ℝ) * (normalCdf t - 1/2) =
      (coeff a b n : ℝ) * normalPdf t + (b:ℝ)^(2*n) * central n t := by
  induction n with
  | zero => simp [denom, coeff, central_zero]
  | succ n ih =>
    rw [denom, coeff, central_succ]
    push_cast
    rw [mul_assoc _ (denom b n : ℝ), ih, ← ht, mul_pow, Nat.mul_add, Nat.mul_one, pow_add]
    ring

theorem cdf_bounds (a b n : ℕ) (hb : 0 < b) {t : ℝ} (ht : (b:ℝ)*t = a) :
    (coeff a b n : ℝ)*normalPdf t ≤ (denom b n : ℝ)*(normalCdf t - 1/2) ∧
    (denom b n : ℝ)*(normalCdf t - 1/2) ≤ (coeff a b n : ℝ)*normalPdf t + (a:ℝ)^(2*n) := by
  have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right (ht.symm ▸ Nat.cast_nonneg a) (by positivity : 0 < (b:ℝ))
  rw [scaled_moment a b n ht]
  obtain ⟨hl,hu⟩ := central_bounds n ht'
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
  rw [← ht, mul_pow]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``central_zero, ``central_bounds, ``central_succ, ``denom_pos, ``scaled_moment, ``cdf_bounds] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun a => !#[``propext, ``Classical.choice, ``Quot.sound].contains a
    unless extra.isEmpty do throwError "{result} depends on non-standard axioms {extra}"
