import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianSmoothTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The sech-squared test in the Gaussian curvature comparison

The test function is the second derivative of log cosh. The existing higher
derivative bounds yield a uniform first-order Poisson expectation estimate.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma iteratedDeriv_two_function (F : ℝ → ℝ) :
    iteratedDeriv 2 F = deriv (deriv F) := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ (n := 1), iteratedDeriv_one]

private lemma iteratedDeriv_two_scaled_log_cosh (a : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => Real.log (Real.cosh (a * v))) =
      fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2 := by
  let L := fun v : ℝ => Real.log (Real.cosh (a * v))
  have hC (x : ℝ) : HasDerivAt (fun v => Real.cosh (a * v)) (Real.sinh (a * x) * a) x := by
    have h := (Real.hasDerivAt_cosh (a * x)).comp x ((hasDerivAt_id x).const_mul a)
    change HasDerivAt (fun v => Real.cosh (a * v)) (Real.sinh (a * x) * (a * 1)) x at h
    simpa only [mul_one] using h
  have hL₁ : deriv L = fun x : ℝ => a * Real.tanh (a * x) := by
    funext x
    exact ((hC x).log (Real.cosh_pos _).ne').congr_deriv
      (by rw [Real.tanh_eq_sinh_div_cosh]; ring) |>.deriv
  have htanh (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
  change iteratedDeriv 2 L = _
  rw [iteratedDeriv_two_function, hL₁]
  funext x
  have h := ((htanh (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul a
  exact (h.congr_deriv (by ring)).deriv

/-- Gaussian binary KKT curvature is one minus the smoothed scaled sech-squared test. -/
theorem symBinaryGaussDiv_second_deriv_eq (a t : ℝ) :
    deriv (deriv (symBinaryGaussDiv a)) t =
      1 - gaussSmooth (fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2) 1 t := by
  let L := fun v : ℝ => Real.log (Real.cosh (a * v))
  let q := fun v : ℝ => v ^ 2 / 2 + a ^ 2 / 2
  let S := gaussSmooth L 1
  have hEq : symBinaryGaussDiv a = q - S := by
    funext v
    simp only [symBinaryGaussDiv, q, S, gaussSmooth, one_mul, L, Pi.sub_apply]
  obtain ⟨hL, hbd⟩ := log_cosh_contDiff_bounds a
  obtain ⟨hS, hiter⟩ := gaussSmooth_contDiff_w 1 (by positivity : 0 ≤ 256 * (|a| + 1) ^ 6)
    (hL.of_le (by norm_num)) (fun j hj hj' => hbd j hj (by omega)) 1
  have hQtd : ContDiff ℝ 2 q := (((contDiff_id.pow 2).div_const 2).add contDiff_const)
  have hq' : deriv q = id := by
    funext x
    have h := (((hasDerivAt_id x).pow 2).div_const 2).add_const (a ^ 2 / 2)
    have h' : HasDerivAt q x x := by
      refine h.congr_deriv ?_
      simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one, id_eq, mul_one, Nat.cast_ofNat]
      ring
    exact h'.deriv
  have hq₂ : iteratedDeriv 2 q t = 1 := by
    rw [iteratedDeriv_two_function, hq']
    exact (hasDerivAt_id t).deriv
  rw [← iteratedDeriv_two_function, hEq,
    iteratedDeriv_sub hQtd.contDiffAt (show ContDiff ℝ 2 S from hS).contDiffAt, hq₂]
  have h := congrFun (hiter 2 (by norm_num)) t
  change iteratedDeriv 2 S t = gaussSmooth (iteratedDeriv 2 L) 1 t at h
  rw [h]
  have hL₂ : iteratedDeriv 2 L = fun v => a ^ 2 * (Real.cosh (a * v))⁻¹ ^ 2 :=
    iteratedDeriv_two_scaled_log_cosh a
  rw [hL₂]

/-- The standardized Poisson average of the scaled sech-squared test converges
uniformly on compact widths and test coordinates at rate (r^{-1}). -/
theorem poisson_gauss_scaled_sech_sq_first_order {A a t r : ℝ} (hA : 0 ≤ A)
    (ha : 0 ≤ a) (haA : a ≤ A) (ht : |t| ≤ A) (hr : 2 * A + 2 ≤ r) :
    let G := fun x : ℝ => a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 2
    |(∑' n : ℕ, poissonPmf ((r + t / 2) ^ 2) n * G (((n : ℝ) - r ^ 2) / r)) -
      gaussSmooth G 1 t| ≤ (256 * (A + 1) ^ 6 * (A ^ 2 / 4 + A + 1)) / r := by
  intro G
  let L := fun v : ℝ => Real.log (Real.cosh (a * v))
  have hL₂ : iteratedDeriv 2 L = G := iteratedDeriv_two_scaled_log_cosh a
  obtain ⟨hL, hbd⟩ := log_cosh_contDiff_bounds a
  have hLderiv : ContDiff ℝ 5 (deriv L) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((5 : ℕ) + 1) L from hL)).2.2
  have hLderiv₂ : ContDiff ℝ 4 (deriv (deriv L)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((4 : ℕ) + 1) (deriv L) from hLderiv)).2.2
  have hG : ContDiff ℝ 3 G := by
    rw [← hL₂, iteratedDeriv_two_function]
    exact hLderiv₂.of_le (by norm_num)
  have hGbd (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ 3) (x : ℝ) :
      |iteratedDeriv j G x| ≤ 256 * (A + 1) ^ 6 := by
    rw [← hL₂, iteratedDeriv_two_function, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    calc
      _ ≤ 256 * (|a| + 1) ^ 6 := hbd (j + 1 + 1) (by omega) (by omega) x
      _ ≤ _ := by rw [abs_of_nonneg ha]; gcongr
  exact poisson_gauss_smooth_test_first_order (by positivity) hA hG hGbd ht hr

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_second_deriv_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_gauss_scaled_sech_sq_first_order] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
