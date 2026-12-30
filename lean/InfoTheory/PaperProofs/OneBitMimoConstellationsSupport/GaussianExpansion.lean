import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianCurvature
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-! The fourth-order Gaussian information expansion in Lemma 2. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Asymptotics Filter Real Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalPdf normalCdf normalPdf_formula normalPdf_pos hasDerivAt_normalCdf)
open scoped Topology

private theorem abs_residual_le {f f' : ℝ → ℝ} {x M : ℝ} {k : ℕ}
    (h0 : f 0 = 0) (hM : 0 ≤ M)
    (hderiv : ∀ s, |s| ≤ |x| → HasDerivAt f (f' s) s)
    (hbound : ∀ s, |s| ≤ |x| → |f' s| ≤ M * |s| ^ k) :
    |f x| ≤ M * |x| ^ (k + 1) := by
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s (abs_le.mpr hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact (hbound s (abs_le.mpr hs)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) k) hM))
    (show (0 : ℝ) ∈ Icc (-|x|) |x| from ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
    (abs_le.mp (le_refl |x|))
  simpa only [h0, sub_zero, Real.norm_eq_abs, pow_succ, mul_assoc] using h

private theorem logOdds_cubic_error {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |logOdds s - (s + s ^ 3 / 3)| ≤ 2 * |s| ^ 5 := by
  refine abs_residual_le (f := fun t => logOdds t - (t + t ^ 3 / 3))
    (f' := fun t => t ^ 4 / (1 - t ^ 2)) (x := s) (M := 2) (k := 4) ?_ ?_ ?_ ?_
  · simp [logOdds]
  · norm_num
  · intro t ht
    have ht' := abs_le.mp (ht.trans hs)
    have hpoly : HasDerivAt (fun x : ℝ => x + x ^ 3 / 3) (1 + t ^ 2) t := by
      have hc : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      convert (hasDerivAt_id t).add (hc.div_const 3) using 1 <;> first | rfl | ring
    convert (logOdds_hasDerivAt (s := t) (by linarith) (by linarith)).sub hpoly using 1
    have hprod := mul_nonneg (sub_nonneg.mpr ht'.2) (show 0 ≤ 1 / 2 + t by linarith)
    have hd : 1 - t ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    field_simp [hd]
    ring
  · intro t ht
    have ht' := abs_le.mp (ht.trans hs)
    have hp : (1 : ℝ) / 2 ≤ 1 - t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (show 0 ≤ 1 / 2 + t by linarith)]
    have hd : 0 < 1 - t ^ 2 := by linarith
    rw [abs_of_nonneg (div_nonneg (by positivity) hd.le), ← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ t ^ 4 by positivity)]

private theorem bitBiasDivergence_quartic_error {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |bitBiasDivergence s - (s ^ 2 / 2 + s ^ 4 / 12)| ≤ 2 * |s| ^ 6 := by
  refine abs_residual_le (f := fun t => bitBiasDivergence t - (t ^ 2 / 2 + t ^ 4 / 12))
    (f' := fun t => logOdds t - (t + t ^ 3 / 3)) (x := s) (M := 2) (k := 5) ?_ ?_ ?_ ?_
  · unfold bitBiasDivergence
    rw [show (1 + 0) / 2 = (2 : ℝ)⁻¹ by norm_num, binEntropy_two_inv]
    norm_num
  · norm_num
  · intro t ht
    have ht' := abs_le.mp (ht.trans hs)
    have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / 12) (t + t ^ 3 / 3) t := by
      convert (((hasDerivAt_pow 2 t).div_const 2).add ((hasDerivAt_pow 4 t).div_const 12)) using 1
      ring
    exact (bitBiasDivergence_hasDerivAt (by linarith) (by linarith)).sub hpoly
  · exact fun t ht => logOdds_cubic_error (ht.trans hs)

private noncomputable def signMean (t : ℝ) : ℝ := 2 * gaussianPlus t - 1

private theorem signMean_zero : signMean 0 = 0 := by
  have h := gaussianPlus_neg 0
  rw [neg_zero] at h
  unfold signMean
  linarith

private theorem signMean_hasDerivAt (t : ℝ) : HasDerivAt signMean (2 * normalPdf t) t := by
  have hfun : signMean = fun t => 2 * normalCdf t - 1 := by ext t; simp [signMean, gaussianPlus_eq_normalCdf]
  rw [hfun]
  exact ((hasDerivAt_normalCdf t).const_mul 2).sub_const 1

private theorem normalPdf_eq_at_zero_mul_exp (t : ℝ) :
    normalPdf t = normalPdf 0 * exp (-(t ^ 2 / 2)) := by
  rw [normalPdf_formula t, normalPdf_formula 0,
    show -(1 / 2 : ℝ) * t ^ 2 = -(t ^ 2 / 2) by ring]
  simp

private theorem signMean_cubic_error {t : ℝ} (ht : |t| ≤ 1) :
    |signMean t - 2 * normalPdf 0 * (t - t ^ 3 / 6)| ≤ normalPdf 0 * |t| ^ 5 := by
  refine abs_residual_le (f := fun s => signMean s - 2 * normalPdf 0 * (s - s ^ 3 / 6))
    (f' := fun s => 2 * normalPdf 0 * (exp (-(s ^ 2 / 2)) - 1 + s ^ 2 / 2))
    (x := t) (M := normalPdf 0) (k := 4) ?_ ?_ ?_ ?_
  · simp [signMean_zero]
  · exact (normalPdf_pos 0).le
  · intro s _
    have hp : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - s ^ 2 / 2) s := by
      have hc : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
      convert (hasDerivAt_id s).sub (hc.div_const 6) using 1 <;> first | rfl | ring
    convert (signMean_hasDerivAt s).sub (hp.const_mul (2 * normalPdf 0)) using 1
    rw [normalPdf_eq_at_zero_mul_exp s]
    ring
  · intro s hs
    have hb : |-(s ^ 2 / 2)| ≤ 1 := by
      have hs' := pow_le_pow_left₀ (abs_nonneg s) (hs.trans ht) 2
      rw [one_pow, sq_abs] at hs'
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
      linarith
    have he := abs_exp_sub_one_sub_id_le hb
    rw [sub_neg_eq_add] at he
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (normalPdf_pos 0)), ← abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (normalPdf_pos 0).le)).trans ?_
    nlinarith [mul_nonneg (normalPdf_pos 0).le (show 0 ≤ s ^ 4 by positivity)]

private theorem bigO_power_at_zero {a b : ℕ} (hab : a ≤ b) :
    (fun t : ℝ => t ^ b) =O[𝓝 0] (fun t => t ^ a) := by
  apply IsBigO.of_bound'
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg t) ht.le hab

private theorem signMean_cubic_order :
    (fun t => signMean t - 2 * normalPdf 0 * (t - t ^ 3 / 6)) =O[𝓝 0] (fun t => t ^ 5) := by
  apply IsBigO.of_bound (normalPdf 0)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simpa only [Real.norm_eq_abs, abs_pow] using signMean_cubic_error ht.le

private theorem bitBiasDivergence_quartic_order :
    (fun s => bitBiasDivergence s - (s ^ 2 / 2 + s ^ 4 / 12)) =O[𝓝 0] (fun s => s ^ 6) := by
  apply IsBigO.of_bound 2
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  simpa only [Real.norm_eq_abs, abs_pow] using bitBiasDivergence_quartic_error hs.le

private theorem gaussianDivergence_eq_bitBiasDivergence (t : ℝ) :
    gaussianDivergence t = bitBiasDivergence (signMean t) := by
  unfold gaussianDivergence bitBiasDivergence signMean
  rw [gaussianPlus_neg, binEntropy_one_sub, show (1 + (2 * gaussianPlus t - 1)) / 2 = gaussianPlus t by ring]

/-- The fourth-order coefficient and a sixth-order remainder at zero from Lemma 2. -/
theorem gaussianDivergence_quartic_order :
    (fun t => gaussianDivergence t - (t ^ 2 / π - (π - 1) / (3 * π ^ 2) * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
  let a := 2 * normalPdf 0
  let p := fun t : ℝ => a * (t - t ^ 3 / 6)
  have h5 : (fun t => signMean t - p t) =O[𝓝 0] (fun t => t ^ 5) := signMean_cubic_order
  have hl : (fun t : ℝ => a * t) =O[𝓝 0] (fun t => t) :=
    (isBigO_refl (fun t : ℝ => t) (𝓝 0)).const_mul_left a
  have hc : (fun t : ℝ => (a / 6) * t ^ 3) =O[𝓝 0] (fun t => t ^ 3) :=
    (isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)).const_mul_left (a / 6)
  have hd3 : (fun t => signMean t - a * t) =O[𝓝 0] (fun t => t ^ 3) := by
    exact ((h5.trans (bigO_power_at_zero (by decide : 3 ≤ 5))).sub hc).congr_left
      (fun t => by dsimp [p]; ring)
  have h31 : (fun t : ℝ => t ^ 3) =O[𝓝 0] (fun t => t) :=
    (bigO_power_at_zero (by decide : 1 ≤ 3)).congr_right pow_one
  have hm : signMean =O[𝓝 0] (fun t => t) :=
    ((hd3.trans h31).add hl).congr_left fun t => by ring
  have hp : p =O[𝓝 0] (fun t => t) :=
    (hl.sub (hc.trans h31)).congr_left
      (fun t => by dsimp [p]; ring)
  have hs2 : (fun t => signMean t ^ 2 - p t ^ 2) =O[𝓝 0] (fun t => t ^ 6) := by
    exact (h5.mul (hm.add hp)).congr (fun t => by ring) (fun t => by ring)
  have hsq : (fun t => signMean t ^ 2 - (a ^ 2 * t ^ 2 - a ^ 2 / 3 * t ^ 4))
      =O[𝓝 0] (fun t => t ^ 6) := by
    have hremainder := (isBigO_refl (fun t : ℝ => t ^ 6) (𝓝 0)).const_mul_left (a ^ 2 / 36)
    exact (hs2.add hremainder).congr_left (fun t => by dsimp [p]; ring)
  have hs2' : (fun t => signMean t ^ 2 - (a * t) ^ 2) =O[𝓝 0] (fun t => t ^ 4) := by
    exact (hd3.mul (hm.add hl)).congr (fun t => by ring) (fun t => by ring)
  have hfour : (fun t => signMean t ^ 4 - a ^ 4 * t ^ 4) =O[𝓝 0] (fun t => t ^ 6) := by
    exact (hs2'.mul ((hm.pow 2).add (hl.pow 2))).congr (fun t => by ring) (fun t => by ring)
  have htend : Tendsto signMean (𝓝 0) (𝓝 0) := by
    have h : Tendsto signMean (𝓝 0) (𝓝 (signMean 0)) := (signMean_hasDerivAt 0).continuousAt
    rwa [signMean_zero] at h
  have hcomp := (bitBiasDivergence_quartic_order.comp_tendsto htend).trans (hm.pow 6)
  have ha : a ^ 2 = 2 / π := by
    dsimp [a]
    rw [normalPdf_formula 0]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, exp_zero, mul_one,
      mul_pow, inv_pow, sq_sqrt (by positivity : 0 ≤ 2 * π)]
    field_simp [pi_ne_zero]
  have hcoeff : -(a ^ 2 / 6) + a ^ 4 / 12 = -(π - 1) / (3 * π ^ 2) := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
    field_simp [pi_ne_zero]
    ring
  refine ((hcomp.add (hsq.const_mul_left (1 / 2))).add (hfour.const_mul_left (1 / 12))).congr_left ?_
  intro t
  rw [gaussianDivergence_eq_bitBiasDivergence]
  simp only [Function.comp_apply]
  linear_combination -(ha * t ^ 2) / 2 - hcoeff * t ^ 4

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``gaussianDivergence_quartic_order
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
