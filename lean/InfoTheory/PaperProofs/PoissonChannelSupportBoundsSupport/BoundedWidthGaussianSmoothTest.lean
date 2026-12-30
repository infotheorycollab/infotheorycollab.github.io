import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthExpansion

/-!
# First-order Poisson-to-Gaussian comparison for smooth test functions

Third derivatives suffice for the first-order error used to transfer the
central concavity of the binary KKT divergence.
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 600000 in
/-- A smooth test function with three bounded derivatives has a uniform
first-order Poisson-to-Gaussian expectation bound on bounded centered coordinates. -/
theorem poisson_gauss_smooth_test_first_order {F : ℝ → ℝ} {M A t r : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hF : ContDiff ℝ 3 F)
    (hbd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ x, |iteratedDeriv j F x| ≤ M)
    (ht : |t| ≤ A) (hr : 2 * A + 2 ≤ r) :
    |(∑' n : ℕ, poissonPmf ((r + t / 2) ^ 2) n * F (((n : ℝ) - r ^ 2) / r)) -
      gaussSmooth F 1 t| ≤ (M * (A ^ 2 / 4 + A + 1)) / r := by
  let u := (r + t / 2) ^ 2
  let m := t + t ^ 2 / (4 * r)
  let σ := 1 + t / (2 * r)
  have hr' : 0 < r := by linarith
  have hrt : 0 < r + t / 2 := by linarith [(abs_le.mp ht).1]
  have hu : 0 < u := sq_pos_of_pos hrt
  have hσ : Real.sqrt u / r = σ := by
    unfold u σ
    rw [Real.sqrt_sq hrt.le]
    field_simp [hr'.ne']
  have hσbd : u ≤ 2 * r ^ 2 := by
    have hrt' : r + t / 2 ≤ (5 / 4 : ℝ) * r := by linarith [(abs_le.mp ht).2]
    apply (pow_le_pow_left₀ hrt.le hrt' 2).trans
    nlinarith [sq_nonneg r]
  have harg (n : ℕ) : m + ((n : ℝ) - u) / r = ((n : ℝ) - r ^ 2) / r := by
    unfold m u
    field_simp [hr'.ne']
    ring
  have hψ₀ : poissonGaussInterp F u r m 0 = gaussSmooth F σ m := by
    unfold poissonGaussInterp
    rw [zero_mul, sub_zero, one_mul, hσ, tsum_eq_single 0 (fun n hn => by
      unfold poissonPmf
      rw [zero_pow hn, mul_zero, zero_div, zero_mul])]
    simp only [poissonPmf_zero_zero, Nat.cast_zero, sub_self, zero_div, add_zero, one_mul]
  have hψ₁ : poissonGaussInterp F u r m 1 =
      ∑' n : ℕ, poissonPmf u n * F (((n : ℝ) - r ^ 2) / r) := by
    unfold poissonGaussInterp
    simp only [one_mul, sub_self, zero_mul, Real.sqrt_zero, zero_div]
    congr 1
    funext n
    rw [harg]
    unfold gaussSmooth
    simp only [zero_mul, add_zero, integral_mul_const, integral_gaussPdf_eq_one, one_mul]
  have hStein := (stein_poisson_interp_core hM hF hbd hu hr' m).2.2 1
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [hψ₁, hψ₀, one_mul] at hStein
  have hSt : |(∑' n : ℕ, poissonPmf u n * F (((n : ℝ) - r ^ 2) / r)) - gaussSmooth F σ m| ≤ M / r := by
    apply hStein.trans
    apply (div_le_iff₀ (by positivity : 0 < 6 * r ^ 3)).2
    have hh := mul_le_mul_of_nonneg_right hσbd hM
    rw [show M / r * (6 * r ^ 3) = 6 * M * r ^ 2 by field_simp [hr'.ne']]
    nlinarith [mul_nonneg hM (sq_nonneg r)]
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hFdBd (x : ℝ) : |deriv F x| ≤ M := by simpa only [iteratedDeriv_one] using hbd 1 le_rfl (by norm_num) x
  have hFgrowth (x : ℝ) : |F x| ≤ |F 0| + M * |x| := abs_le_of_deriv_le hM hFd hFdBd x
  have hLip (x y : ℝ) : |F x - F y| ≤ M * |x - y| := by
    simpa only [Real.norm_eq_abs] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (s := univ) (C := M) (fun z _ => (hFd z).hasDerivAt.hasDerivWithinAt)
      (fun z _ => Real.norm_eq_abs _ ▸ hFdBd z) convex_univ (mem_univ y) (mem_univ x))
  have hm : |m - t| ≤ A ^ 2 / (4 * r) := by
    unfold m
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity)
  have hσ₁ : |σ - 1| ≤ A / (2 * r) := by
    unfold σ
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
    exact div_le_div_of_nonneg_right ht (by positivity)
  let J : ℝ → ℝ := fun z => A ^ 2 / (4 * r) + (A / (2 * r)) * (1 + z ^ 2)
  have hGzero : Integrable gaussPdf volume := by simpa only [sub_zero] using integrable_gaussPdf_shift 0
  have hGsq : Integrable (fun z : ℝ => z ^ 2 * gaussPdf z) volume := by
    have hq := integrable_gaussPdf_mul_quad (f := fun z => z ^ 2) 0 1 zero_le_one
      (by fun_prop : Continuous fun z : ℝ => z ^ 2).measurable
      (fun z => by rw [abs_of_nonneg (sq_nonneg z)]; nlinarith)
    exact hq.congr (Filter.Eventually.of_forall fun z => by simp [mul_comm])
  have hsplit : (fun z : ℝ => gaussPdf z * J z) = fun z =>
      (A ^ 2 / (4 * r) + A / (2 * r)) * gaussPdf z + (A / (2 * r)) * (z ^ 2 * gaussPdf z) := by
    funext z
    unfold J
    ring
  have hJ : Integrable (fun z : ℝ => gaussPdf z * J z) volume := by
    rw [hsplit]
    exact (hGzero.const_mul _).add (hGsq.const_mul _)
  have hG₁ := integrable_gaussPdf_mul_linear (abs_nonneg (F 0)) hM hFd.continuous hFgrowth σ m
  have hG₂ := integrable_gaussPdf_mul_linear (abs_nonneg (F 0)) hM hFd.continuous hFgrowth 1 t
  have hG : |gaussSmooth F σ m - gaussSmooth F 1 t| ≤ M * (A ^ 2 / 4 + A) / r := by
    unfold gaussSmooth
    rw [← integral_sub hG₁ hG₂]
    calc
      _ ≤ ∫ z : ℝ, |gaussPdf z * F (m + σ * z) - gaussPdf z * F (t + 1 * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, M * (gaussPdf z * J z) := by
        refine integral_mono (hG₁.sub hG₂).abs (hJ.const_mul M) fun z => ?_
        change |gaussPdf z * F (m + σ * z) - gaussPdf z * F (t + 1 * z)| ≤ _
        have hZ : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
        rw [← mul_sub, abs_mul, abs_of_pos (gaussPdf_pos _),
          show M * (gaussPdf z * J z) = gaussPdf z * (M * J z) by ring]
        apply mul_le_mul_of_nonneg_left _ (gaussPdf_pos _).le
        apply (hLip _ _).trans
        apply mul_le_mul_of_nonneg_left _ hM
        have hdiff : m + σ * z - (t + 1 * z) = (m - t) + (σ - 1) * z := by ring
        rw [hdiff]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        exact add_le_add hm (mul_le_mul hσ₁ hZ (abs_nonneg _) (by positivity))
      _ = _ := by
        rw [integral_const_mul, hsplit, integral_add (hGzero.const_mul _) (hGsq.const_mul _),
          integral_const_mul, integral_const_mul, integral_gaussPdf_eq_one, integral_sq_mul_gaussPdf_eq_one]
        ring
  change |(∑' n : ℕ, poissonPmf u n * F (((n : ℝ) - r ^ 2) / r)) - gaussSmooth F 1 t| ≤ _
  rw [show (M * (A ^ 2 / 4 + A + 1)) / r = M / r + M * (A ^ 2 / 4 + A) / r by ring]
  exact (abs_sub_le _ _ _).trans (add_le_add hSt hG)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_gauss_smooth_test_first_order
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
