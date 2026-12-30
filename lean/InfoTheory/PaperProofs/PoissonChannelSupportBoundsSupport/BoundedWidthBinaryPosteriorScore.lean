import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWidthDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCenteredLogOdds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthPoissonScoreIdentity

/-! # Log-odds and forward differences in the width score -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma tanh_half_eq (x : ℝ) :
    Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  have he : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [Real.tanh_eq, Real.exp_neg, he]
  field_simp [ne_of_gt (Real.exp_pos (x / 2))]

/-- The binary posterior score is the hyperbolic tangent of the half log odds. -/
theorem poissonBinaryUpperPosterior_tanh {lo P p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    2 * poissonBinaryUpperPosterior lo P p n =
      1 + Real.tanh ((-P + twoPointAlpha lo P * (n : ℝ) + Real.log (p / (1 - p))) / 2) := by
  let x := -P + twoPointAlpha lo P * (n : ℝ)
  have h₁ : 0 < 1 - p := sub_pos.mpr hp₁
  have hr : 0 < p / (1 - p) := div_pos hp₀ h₁
  have hD : 0 < 1 - p + p * Real.exp x := add_pos h₁ (mul_pos hp₀ (Real.exp_pos _))
  have hE : 0 < Real.exp x * (p / (1 - p)) + 1 := by positivity
  change 2 * (p * Real.exp x / (1 - p + p * Real.exp x)) =
    1 + Real.tanh ((x + Real.log (p / (1 - p))) / 2)
  rw [tanh_half_eq, show Real.exp (x + Real.log (p / (1 - p))) =
    Real.exp x * (p / (1 - p)) by rw [Real.exp_add, Real.exp_log hr]]
  field_simp [hD.ne', hE.ne', h₁.ne']
  ring

private lemma hasDerivAt_tanh_sech (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv ?_
  rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]

private lemma abs_sech_sq_sub_bound (x y : ℝ) :
    |(Real.cosh x)⁻¹ ^ 2 - (Real.cosh y)⁻¹ ^ 2| ≤ 2 * |x - y| := by
  have hI (z : ℝ) : (Real.cosh z)⁻¹ ^ 2 = 1 - Real.tanh z ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos z).ne']
    linarith [Real.cosh_sq_sub_sinh_sq z]
  rw [hI, hI, show (1 - Real.tanh x ^ 2) - (1 - Real.tanh y ^ 2) =
    (Real.tanh x - Real.tanh y) * (-(Real.tanh y + Real.tanh x)) by ring, abs_mul, abs_neg]
  have hsum : |Real.tanh y + Real.tanh x| ≤ 2 := (abs_add_le _ _).trans
    (by linarith [(Real.abs_tanh_lt_one y).le, (Real.abs_tanh_lt_one x).le])
  exact (mul_le_mul (tanh_abs_sub_le x y) hsum (abs_nonneg _) (by positivity)).trans_eq
    (mul_comm _ _)

/-- First-order forward difference of the posterior statistic with a quadratic
remainder that is uniform in the natural parameter. -/
theorem abs_tanh_forward_difference_error_le (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |Real.tanh (x + h) - Real.tanh x - h * (Real.cosh x)⁻¹ ^ 2| ≤ 2 * h ^ 2 := by
  let f := fun t : ℝ => Real.tanh t - t * (Real.cosh x)⁻¹ ^ 2
  let I := Icc x (x + h)
  have hd (t : ℝ) : HasDerivAt f ((Real.cosh t)⁻¹ ^ 2 - (Real.cosh x)⁻¹ ^ 2) t := by
    have hD := (hasDerivAt_tanh_sech t).sub ((hasDerivAt_id t).mul_const ((Real.cosh x)⁻¹ ^ 2))
    simp only [id_eq, one_mul] at hD
    exact hD
  have hb (t : ℝ) (ht : t ∈ I) : ‖(Real.cosh t)⁻¹ ^ 2 - (Real.cosh x)⁻¹ ^ 2‖ ≤ 2 * h := by
    rw [Real.norm_eq_abs]
    exact (abs_sech_sq_sub_bound t x).trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]) (by norm_num))
  have hx : x ∈ I := ⟨le_rfl, by linarith⟩
  have hxh : x + h ∈ I := ⟨by linarith, le_rfl⟩
  have hb' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := I) (C := 2 * h) (fun t ht => (hd t).hasDerivWithinAt)
    hb (convex_Icc _ _) hx hxh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hb'
  rw [show Real.tanh (x + h) - Real.tanh x - h * (Real.cosh x)⁻¹ ^ 2 =
    f (x + h) - f x by unfold f; ring]
  exact hb'.trans_eq (by ring)

/-- The Poisson width score is a sum of bounded posterior expectations up to
a quadratic forward-difference remainder. -/
theorem poisson_binary_posterior_score_expansion {lo P u p R : ℝ}
    (hlo : 0 < lo) (hP : 0 ≤ P) (hu : 0 ≤ u) (hR : 0 < R)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    let α := twoPointAlpha lo P
    let h := α / 2
    let w := fun n : ℕ => (-P + α * (n : ℝ) + Real.log (p / (1 - p))) / 2
    |(∑' n, poissonPmf u n *
        (2 * poissonBinaryUpperPosterior lo P p n * ((n : ℝ) - R ^ 2) / R)) -
      ((u / R) * h * (∑' n, poissonPmf u n * (Real.cosh (w n))⁻¹ ^ 2) +
        ((u - R ^ 2) / R) * (∑' n, poissonPmf u n * (1 + Real.tanh (w n))))| ≤
      (u / R) * (2 * h ^ 2) := by
  intro α h w
  have hh : 0 ≤ h := div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg hP hlo.le))) (by norm_num)
  let T := fun n => 1 + Real.tanh (w n)
  let S := fun n => (Real.cosh (w n))⁻¹ ^ 2
  let E := fun n => T (n + 1) - T n - h * S n
  have hT (n : ℕ) : |T n| ≤ 2 := (abs_add_le _ _).trans
    (by rw [abs_one]; linarith [(Real.abs_tanh_lt_one (w n)).le])
  have hS (n : ℕ) : |S n| ≤ 1 := by
    unfold S
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
      (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
  have hw (n : ℕ) : w (n + 1) = w n + h := by unfold w h; push_cast; ring
  have hE (n : ℕ) : |E n| ≤ 2 * h ^ 2 := by
    have he : E n = Real.tanh (w n + h) - Real.tanh (w n) - h * S n := by
      unfold E T
      rw [hw]
      ring
    rw [he]
    exact abs_tanh_forward_difference_error_le (w n) hh
  have hE_sum := poisson_sum_abs_le_const hu hE
  have hS_sum := poisson_sum_abs_le_const hu hS
  have hscore (n : ℕ) : poissonPmf u n *
      (2 * poissonBinaryUpperPosterior lo P p n * ((n : ℝ) - R ^ 2) / R) =
      R⁻¹ * (poissonPmf u n * (((n : ℝ) - R ^ 2) * T n)) := by
    rw [poissonBinaryUpperPosterior_tanh hp₀ hp₁ n]
    change poissonPmf u n * (T n * ((n : ℝ) - R ^ 2) / R) =
      R⁻¹ * (poissonPmf u n * (((n : ℝ) - R ^ 2) * T n))
    ring
  have hshift (n : ℕ) : poissonPmf u n * (T (n + 1) - T n) =
      poissonPmf u n * E n + h * (poissonPmf u n * S n) := by unfold E; ring
  change |(∑' n, poissonPmf u n *
        (2 * poissonBinaryUpperPosterior lo P p n * ((n : ℝ) - R ^ 2) / R)) -
      ((u / R) * h * (∑' n, poissonPmf u n * S n) +
        ((u - R ^ 2) / R) * (∑' n, poissonPmf u n * T n))| ≤ _
  simp_rw [hscore]
  rw [tsum_mul_left, poissonPmf_bounded_score_shift (m := R ^ 2) hu hT]
  simp_rw [hshift]
  rw [Summable.tsum_add hE_sum.1 (hS_sum.1.mul_left _), tsum_mul_left]
  have hc : R⁻¹ * (u * ((∑' n, poissonPmf u n * E n) +
      h * (∑' n, poissonPmf u n * S n)) + (u - R ^ 2) * (∑' n, poissonPmf u n * T n)) -
      (u / R * h * (∑' n, poissonPmf u n * S n) +
        (u - R ^ 2) / R * (∑' n, poissonPmf u n * T n)) =
      (u / R) * (∑' n, poissonPmf u n * E n) := by ring
  rw [hc, abs_mul, abs_of_nonneg (div_nonneg hu hR.le)]
  exact mul_le_mul_of_nonneg_left hE_sum.2 (div_nonneg hu hR.le)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonBinaryUpperPosterior_tanh,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.abs_tanh_forward_difference_error_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_binary_posterior_score_expansion] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
