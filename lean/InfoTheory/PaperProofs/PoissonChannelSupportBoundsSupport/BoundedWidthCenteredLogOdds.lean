import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthCentralOddMoment
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.TwoPointOptimality

/-!
# Centered Poisson endpoint log odds

At the central Poisson row the Gaussian leading term in the endpoint log odds is
odd. A uniform affine likelihood error preserves cancellation to first order.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Half the upper-to-lower endpoint log likelihood ratio at count `y`. -/
noncomputable def centeredPoissonHalfLogOdds (r a : ℝ) (y : ℕ) : ℝ :=
  (y : ℝ) * (Real.log (1 + a / (2 * r)) - Real.log (1 - a / (2 * r))) - r * a

private lemma centeredPoisson_binaryAlpha_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let r := b + a / 2
    twoPointAlpha (b ^ 2) (2 * b * a + a ^ 2) =
      2 * (Real.log (1 + a / (2 * r)) - Real.log (1 - a / (2 * r))) := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hbr : r - a / 2 = b := by unfold r; ring
  have har : r + a / 2 = b + a := by unfold r; ring
  have hratio : 1 + (2 * b * a + a ^ 2) / b ^ 2 = ((b + a) / b) ^ 2 := by
    field_simp [hb.ne']
    ring
  have hplus : 1 + a / (2 * r) = (b + a) / r := by
    rw [← har]
    field_simp [hr.ne']
  have hminus : 1 - a / (2 * r) = b / r := by
    rw [← hbr]
    field_simp [hr.ne']
  unfold twoPointAlpha
  rw [hratio, hplus, hminus, Real.log_pow, Real.log_div (add_pos_of_pos_of_nonneg hb ha).ne' hb.ne',
    Real.log_div (add_pos_of_pos_of_nonneg hb ha).ne' hr.ne', Real.log_div hb.ne' hr.ne']
  ring

/-- Exact identification of the centered log odds with the binary KKT log ratio. -/
theorem centeredPoissonHalfLogOdds_eq_binaryAlpha {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (y : ℕ) :
    let A := 2 * b * a + a ^ 2
    let r := b + a / 2
    0 - A + twoPointAlpha (b ^ 2) A * (y : ℝ) = 2 * centeredPoissonHalfLogOdds r a y := by
  intro A r
  have h := centeredPoisson_binaryAlpha_eq ha hb
  change twoPointAlpha (b ^ 2) A =
    2 * (Real.log (1 + a / (2 * r)) - Real.log (1 - a / (2 * r))) at h
  rw [h]
  unfold centeredPoissonHalfLogOdds A r
  ring

/-- The mean log-ratio slope and the exact log-ratio at the center differ only at second order. -/
theorem centeredPoisson_binaryAlpha_log_offset_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a ≤ b) :
    let r := b + a / 2
    |Real.log (r ^ 2 / b ^ 2) - twoPointAlpha (b ^ 2) (2 * b * a + a ^ 2) / 2| ≤
      a ^ 2 / (2 * r ^ 2) := by
  intro r
  let s := a / (2 * r)
  have hr : 0 < r := by unfold r; positivity
  have hs0 : 0 ≤ s := by unfold s; positivity
  have hs : s ≤ 1 / 2 := (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr
    (by unfold r; linarith)
  have hminus : 1 - s = b / r := by
    unfold s
    field_simp [hr.ne']
    unfold r
    ring
  have hq : r ^ 2 / b ^ 2 = (1 - s)⁻¹ ^ 2 := by
    rw [hminus, inv_div, div_pow]
  have hplus : 0 < 1 + s := by linarith
  have hminusPos : 0 < 1 - s := by linarith
  have hα := centeredPoisson_binaryAlpha_eq ha hb
  change twoPointAlpha (b ^ 2) (2 * b * a + a ^ 2) = 2 * (Real.log (1 + s) - Real.log (1 - s)) at hα
  have heq : Real.log (r ^ 2 / b ^ 2) - twoPointAlpha (b ^ 2) (2 * b * a + a ^ 2) / 2 =
      -Real.log (1 - s ^ 2) := by
    rw [hq, hα, Real.log_pow, Real.log_inv, show 1 - s ^ 2 = (1 + s) * (1 - s) by ring,
      Real.log_mul hplus.ne' hminusPos.ne']
    ring
  have hs₂ : s ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs)]
  have harg : |-(s ^ 2)| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; exact hs₂
  have h := abs_log_one_add_sub_quad_le harg
  have hsmall : |Real.log (1 - s ^ 2)| ≤ 2 * s ^ 2 := by
    have he : Real.log (1 - s ^ 2) =
        (Real.log (1 + -(s ^ 2)) - (-(s ^ 2) - (-(s ^ 2)) ^ 2 / 2)) +
          (-(s ^ 2) - (-(s ^ 2)) ^ 2 / 2) := by rw [← sub_eq_add_neg]; ring
    nth_rw 1 [he]
    have hpow : |-(s ^ 2)| ^ 3 ≤ (s ^ 2) ^ 2 / 2 := by
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg (sq_nonneg (s ^ 2)) (sub_nonneg.mpr hs₂)]
    have hpoly : |-(s ^ 2) - (-(s ^ 2)) ^ 2 / 2| = s ^ 2 + (s ^ 2) ^ 2 / 2 := by
      rw [abs_of_nonpos (by nlinarith [sq_nonneg s, sq_nonneg (-(s ^ 2))]), neg_sq]
      ring
    exact (abs_add_le _ _).trans (by
      rw [hpoly]
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs₂)])
  rw [heq, abs_neg]
  refine hsmall.trans_eq ?_
  unfold s
  field_simp [hr.ne']

/-- The hyperbolic tangent is 1-Lipschitz on the real line. -/
lemma tanh_abs_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv (z : ℝ) : HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) (Real.cosh_pos z).ne').congr_deriv ?_
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
  have habs (z : ℝ) : ‖(Real.cosh z)⁻¹ ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos z).le) (inv_le_one_of_one_le₀ (Real.one_le_cosh z))
  simpa only [Real.norm_eq_abs, one_mul] using
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.tanh) (s := univ) (C := 1) (fun z _ => (hderiv z).hasDerivWithinAt) (fun z _ => habs z)
      convex_univ (mem_univ y) (mem_univ x))

/-- First-order bound on the affine log-odds error at every output count. -/
theorem halfLogOdds_first_order {A a r : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (haA : a ≤ A) (hr : 2 * A + 2 ≤ r) (y : ℕ) :
    |centeredPoissonHalfLogOdds r a y - a * (((y : ℝ) - r ^ 2) / r)| ≤
      ((A ^ 4 + A ^ 3) + A ^ 3 / 12) * (1 + |((y : ℝ) - r ^ 2) / r|) / r := by
  let v := ((y : ℝ) - r ^ 2) / r
  have hr' : 0 < r := by linarith
  have hY : r ^ 2 + r * v = (y : ℝ) := by unfold v; field_simp [hr'.ne']; ring
  have hrep : centeredPoissonHalfLogOdds r a y =
      (poissonStdLLR r a v - poissonStdLLR r (-a) v) / 2 := by
    unfold centeredPoissonHalfLogOdds poissonStdLLR
    rw [hY, show (1 + -a / (2 * r)) = 1 - a / (2 * r) by ring]
    ring
  have h₁ := poissonStdLLR_expansion hA (show |a| ≤ A by rwa [abs_of_nonneg ha]) hr v
  have h₂ := poissonStdLLR_expansion hA (show |-a| ≤ A by rwa [abs_neg, abs_of_nonneg ha]) hr v
  let P := fun t : ℝ => (t * v - t ^ 2 / 2) + r⁻¹ * (t ^ 3 / 12 - t ^ 2 * v / 4)
  have hpoint : centeredPoissonHalfLogOdds r a y - a * v =
      ((poissonStdLLR r a v - P a) - (poissonStdLLR r (-a) v - P (-a))) / 2 + a ^ 3 / (12 * r) := by
    rw [hrep]
    unfold P
    field_simp [hr'.ne']
    ring
  change |centeredPoissonHalfLogOdds r a y - a * v| ≤ _
  rw [hpoint]
  have hpair : |((poissonStdLLR r a v - P a) - (poissonStdLLR r (-a) v - P (-a))) / 2| ≤
      (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h₁' : |poissonStdLLR r a v - P a| ≤ (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := h₁
    have h₂' : |poissonStdLLR r (-a) v - P (-a)| ≤ (A ^ 4 + A ^ 3) * (1 + |v|) / r ^ 2 := h₂
    exact (abs_sub _ _).trans (by linarith)
  have hr₂ : r ≤ r ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ r - 1 by linarith) hr'.le]
  have hpair' := hpair.trans (div_le_div_of_nonneg_left (by positivity) hr' hr₂)
  have hpow : a ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ ha haA 3
  have hcubic : |a ^ 3 / (12 * r)| ≤ (A ^ 3 / 12) * (1 + |v|) / r := by
    rw [abs_of_nonneg (by positivity)]
    have heq : a ^ 3 / (12 * r) = (a ^ 3 / 12) / r := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (pow_nonneg hA 3) (abs_nonneg v)]) hr'.le
  exact (abs_add_le _ _).trans (by
    have heq : ((A ^ 4 + A ^ 3) + A ^ 3 / 12) * (1 + |v|) / r =
        (A ^ 4 + A ^ 3) * (1 + |v|) / r + (A ^ 3 / 12) * (1 + |v|) / r := by ring
    rw [heq]
    exact add_le_add hpair' hcubic)

private lemma poisson_standardized_square_hasSum {r : ℝ} (hr : 0 < r) :
    HasSum (fun y : ℕ => poissonPmf (r ^ 2) y * (((y : ℝ) - r ^ 2) / r) ^ 2) 1 := by
  have h₀ := poissonPmf_hasSum_one (sq_nonneg r)
  have h₁ := poissonPmf_hasSum_mean (sq_nonneg r)
  have h₂ := poissonPmf_hasSum_second (sq_nonneg r)
  have h := ((h₂.sub (h₁.mul_right (2 * r ^ 2))).add (h₀.mul_right ((r ^ 2) ^ 2))).mul_left
    (1 / r ^ 2)
  have hconst : (1 / r ^ 2) * (((r ^ 2) ^ 2 + r ^ 2) - r ^ 2 * (2 * r ^ 2) + 1 * (r ^ 2) ^ 2) = 1 := by
    field_simp [hr.ne']
    ring
  rw [hconst] at h
  refine h.congr_fun fun n => ?_
  field_simp [hr.ne']
  ring

/-- The centered Poisson expectation of the endpoint skew is uniformly small after scaling
by the width. The bound remains valid as the width tends to zero. -/
theorem poisson_centered_endpoint_skew_expectation_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a r : ℝ}, 0 ≤ a → a ≤ A → 2 * A + 2 ≤ r →
      |∑' y : ℕ, poissonPmf (r ^ 2) y * (a * Real.tanh (centeredPoissonHalfLogOdds r a y))| ≤
        C / r := by
  let B := (A ^ 4 + A ^ 3) + A ^ 3 / 12
  let M := 256 * (A + 1) ^ 6
  refine ⟨3 * A * B + M / 6, by dsimp [B, M]; positivity, fun {a r} ha haA hr => ?_⟩
  have hr₀ : 0 < r := by linarith
  let u := poissonPmf (r ^ 2)
  let v := fun y : ℕ => ((y : ℝ) - r ^ 2) / r
  let f := fun y : ℕ => u y * (a * Real.tanh (centeredPoissonHalfLogOdds r a y))
  let g := fun y : ℕ => u y * (a * Real.tanh (a * v y))
  have hU : HasSum u 1 := poissonPmf_hasSum_one (sq_nonneg r)
  have hV : HasSum (fun y => u y * v y ^ 2) 1 := poisson_standardized_square_hasSum hr₀
  have hsum (w : ℕ → ℝ) : Summable (fun y => u y * (a * Real.tanh (w y))) := by
    refine (hU.summable.mul_right a).of_norm_bounded fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg (poissonPmf_nonneg (sq_nonneg r) y)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one (w y)).le ha)
      (poissonPmf_nonneg (sq_nonneg r) y)
  have hf : Summable f := hsum _
  have hg : Summable g := hsum _
  have hpoint (y : ℕ) : |f y - g y| ≤ (A * B / r) * (2 * u y + u y * v y ^ 2) := by
    have hu₀ : 0 ≤ u y := poissonPmf_nonneg (sq_nonneg r) y
    have hv : |v y| ≤ 1 + v y ^ 2 := by nlinarith [sq_nonneg (|v y| - 1 / 2), sq_abs (v y)]
    have hlog : |centeredPoissonHalfLogOdds r a y - a * v y| ≤ (B / r) * (2 + v y ^ 2) := by
      change |centeredPoissonHalfLogOdds r a y - a * v y| ≤ _
      refine (halfLogOdds_first_order hA ha haA hr y).trans ?_
      change B * (1 + |v y|) / r ≤ _
      rw [mul_comm B, mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hv]) (by unfold B; positivity)
    have hrew : f y - g y =
        u y * a * (Real.tanh (centeredPoissonHalfLogOdds r a y) - Real.tanh (a * v y)) := by
      unfold f g
      ring
    rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hu₀ ha)]
    calc
      _ ≤ u y * a * ((B / r) * (2 + v y ^ 2)) := mul_le_mul_of_nonneg_left
        ((tanh_abs_sub_le _ _).trans hlog) (mul_nonneg hu₀ ha)
      _ ≤ u y * A * ((B / r) * (2 + v y ^ 2)) := by gcongr
      _ = _ := by ring
  have hmajor := ((hU.mul_left 2).add hV).mul_left (A * B / r)
  have hclose : |(∑' y, f y) - (∑' y, g y)| ≤ 3 * A * B / r := by
    rw [← hf.tsum_sub hg]
    calc
      _ ≤ ∑' n, |f n - g n| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hf.sub hg).norm
      _ ≤ ∑' n, (A * B / r) * (2 * u n + u n * v n ^ 2) :=
        Summable.tsum_le_tsum hpoint (hf.sub hg).abs hmajor.summable
      _ = _ := by rw [hmajor.tsum_eq]; ring
  have hGauss : |∑' y, g y| ≤ (M / 6) / r := by
    have h := poisson_centered_scaled_tanh_expectation_le a hr₀
    change |∑' y, g y| ≤ _ at h
    rw [abs_of_nonneg ha] at h
    rw [show (M / 6) / r = M / (6 * r) by ring]
    exact h.trans (div_le_div_of_nonneg_right
      (by unfold M; gcongr) (by positivity))
  change |∑' y, f y| ≤ _
  have hsplit : (∑' y, f y) = ((∑' y, f y) - (∑' y, g y)) + (∑' y, g y) := by ring
  rw [hsplit, add_div]
  exact (abs_add_le _ _).trans (add_le_add hclose hGauss)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poisson_centered_endpoint_skew_expectation_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.tanh_abs_sub_le,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.halfLogOdds_first_order,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoissonHalfLogOdds_eq_binaryAlpha,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centeredPoisson_binaryAlpha_log_offset_le] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
