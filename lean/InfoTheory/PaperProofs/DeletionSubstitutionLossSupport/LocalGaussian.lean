import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianShiftBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TriangleClip
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open ScalarIntegral
variable {m : ℕ} {s x : ℝ}

theorem decay_scaled (v : ℝ≥0) (c : ℝ) :
    (∫ t, decay c t ∂gaussianReal 0 v) =
      ∫ y, exp (-(c * √(v:ℝ)) * |y|) ∂gaussianReal 0 1 := by
  have hv : (gaussianReal 0 1).map (√(v:ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (sq_sqrt v.2)
  rw [← hv,integral_map (by fun_prop)
    (show Measurable (decay c) by unfold decay; fun_prop).aestronglyMeasurable]
  simp only [decay,abs_mul,abs_of_nonneg (sqrt_nonneg _),neg_mul,mul_assoc]

theorem local_scale (P : Cell m) (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) 1)
    {v : ℝ≥0} (hv : 2*(7/5)*x*(1-x) ≤ (v:ℝ)) :
    clip s P * (3 * √(x*(1-x))/√2) ≤ (7/5 * intensity s P / 2) * √(v:ℝ) := by
  have hi := (intensity_range hs P).1
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right 1 (intensity s P * scale / 3))
    (by positivity : 0 ≤ 3 * √(x*(1-x))/√2)) ?_
  have h := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  unfold scale
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 7^3/5^3),sq_sqrt h,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    sq_sqrt (show 0 ≤ (v:ℝ) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg (intensity s P))]

theorem decay_clip {c q e : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (h : q*e ≤ c) :
    exp (-c) ≤ 1-q*(1-exp (-e)) := by
  have h1 := convexOn_exp.2 (Set.mem_univ (-e)) (Set.mem_univ (0:ℝ)) hq.1
    (sub_nonneg.mpr hq.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,mul_neg] at h1
  linarith [exp_le_exp.mpr (neg_le_neg h)]

theorem local_gaussian (P : Cell m) (hs : 0 < s) (hx : x ∈ Set.Icc (0:ℝ) 1)
    {v : ℝ≥0} (hv : 2*(7/5)*x*(1-x) ≤ (v:ℝ)) (a : ℝ) :
    (∫ t, decay (7/5 * intensity s P / 2) (a-t) ∂gaussianReal 0 v) ≤
      1-clip s P * psi x := by
  have hi := (intensity_range hs P).1
  let c := 7/5 * intensity s P / 2
  have hc : 0 ≤ c := by unfold c; positivity
  refine le_trans (shifted_decay hc a v) ?_
  rw [decay_scaled]
  have he : Integrable (fun y => exp (-(c * √(v:ℝ)) * |y|)) (gaussianReal 0 1) := by
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_exp]
    exact (decay_range (show 0 ≤ c*√(v:ℝ) by positivity) y).2
  have hd : Integrable (fun y => 1-clip s P * integrand x y) (gaussianReal 0 1) :=
    (integrable_const _).sub ((integrand_int x).const_mul _)
  refine le_trans (integral_mono he hd ?_) ?_
  · intro y
    dsimp only
    rw [neg_mul,integrand]
    apply decay_clip (clip_bound hs P)
    unfold exponent normalized c
    convert mul_le_mul_of_nonneg_right (local_scale P hs hx hv) (abs_nonneg y) using 1
    ring
  rw [integral_sub (integrable_const _) ((integrand_int x).const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,psi]

run_cmd do
  for result in #[``decay_scaled, ``local_scale, ``decay_clip, ``local_gaussian] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
