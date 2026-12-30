import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second-moment tail of a Gaussian

For `Z ~ N(0, 1)` and `a > 0`, `E[Z² 1{|Z| ≥ a}] = 2 (Φ̄(a) + a φ(a)) ≤ 2 φ(a) (a + 1/a)`.
Consequently, if `T ~ N(0, V)` then `E[T² 1{|T| ≥ a √V}] ≤ 2 V φ(a) (a + 1/a)`.
(The two tail moments are obtained by the fundamental theorem of calculus on `(a, ∞)`.)
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Standard normal density. -/
def stdPdf (x : ℝ) : ℝ := (√(2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2)

lemma stdPdf_eq (x : ℝ) : gaussianPDFReal 0 1 x = stdPdf x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, stdPdf]
  congr 2; ring

lemma stdPdf_nonneg (x : ℝ) : 0 ≤ stdPdf x := by unfold stdPdf; positivity

lemma stdPdf_deriv (x : ℝ) : HasDerivAt stdPdf (-x * stdPdf x) x := by
  have hd := (((hasDerivAt_id x).pow 2).const_mul (-(1 / 2) : ℝ)).exp.const_mul
    ((√(2 * Real.pi))⁻¹)
  convert hd using 1
  · funext y; simp [stdPdf]
  · simp only [stdPdf, id_eq, Pi.pow_apply]; ring

lemma stdPdf_tendsto : Tendsto stdPdf atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1 / 2 : ℝ)) (by norm_num) 0).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1 / 2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2 * Real.pi))⁻¹) using 1
  · funext x; simp only [stdPdf, Real.rpow_zero, one_mul]
  · simp

lemma mul_stdPdf_tendsto : Tendsto (fun x => x * stdPdf x) atTop (𝓝 0) := by
  have hh := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
    (b := (1 / 2 : ℝ)) (by norm_num) 1).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (show -(1 / 2 : ℝ) < 0 by norm_num)))
  convert hh.const_mul ((√(2 * Real.pi))⁻¹) using 1
  · funext x; simp only [stdPdf, Real.rpow_one]; ring_nf
  · simp

lemma stdPdf_integrable : Integrable stdPdf := by
  have := integrable_gaussianPDFReal 0 1
  exact this.congr (Eventually.of_forall stdPdf_eq)

lemma mul_stdPdf_integrable : Integrable (fun x => x * stdPdf x) := by
  convert (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
    ((√(2 * Real.pi))⁻¹) using 1
  funext x; simp only [stdPdf]; ring_nf

lemma sq_stdPdf_integrable : Integrable (fun x => x ^ 2 * stdPdf x) := by
  have hh := (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (s := 2)
    (by norm_num) (by norm_num)).const_mul ((√(2 * Real.pi))⁻¹)
  convert hh using 1
  funext x; simp only [stdPdf, Real.rpow_two]; ring_nf

lemma tail_first (a : ℝ) : (∫ x in Ioi a, x * stdPdf x) = stdPdf a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -stdPdf x) (f' := fun x => x * stdPdf x) (m := 0)
    (fun x _ => by convert (stdPdf_deriv x).neg using 1; ring)
    mul_stdPdf_integrable.integrableOn (by convert stdPdf_tendsto.neg using 1; simp)
  simpa using hh

lemma tail_second (a : ℝ) :
    (∫ x in Ioi a, x ^ 2 * stdPdf x) = (∫ x in Ioi a, stdPdf x) + a * stdPdf a := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := fun x => -(x * stdPdf x)) (f' := fun x => x ^ 2 * stdPdf x - stdPdf x) (m := 0)
    (fun x _ => by
      have hd := ((hasDerivAt_id x).mul (stdPdf_deriv x)).neg
      change HasDerivAt (fun y => -(y * stdPdf y)) _ x at hd
      convert hd using 1
      simp only [id_eq]; ring)
    (sq_stdPdf_integrable.sub stdPdf_integrable).integrableOn
    (by convert mul_stdPdf_tendsto.neg using 1; simp)
  rw [integral_sub sq_stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn] at hh
  linarith only [hh]

/-- `Φ̄(a) ≤ φ(a)/a` for `a > 0`. -/
lemma tail_le (a : ℝ) (ha : 0 < a) : (∫ x in Ioi a, stdPdf x) ≤ stdPdf a / a := by
  have h := setIntegral_mono_on (s := Ioi a) stdPdf_integrable.integrableOn
    ((mul_stdPdf_integrable.const_mul (1 / a)).integrableOn) measurableSet_Ioi
    (fun x hx => by
      have hx' : a < x := hx
      have := stdPdf_nonneg x
      show stdPdf x ≤ 1 / a * (x * stdPdf x)
      rw [← mul_assoc, show 1 / a * x = x / a by ring]
      have : 1 ≤ x / a := by rw [le_div_iff₀ ha]; linarith
      nlinarith)
  rw [integral_const_mul, tail_first] at h
  calc _ ≤ 1 / a * stdPdf a := h
    _ = stdPdf a / a := by ring

/-- `∫_{a}^{∞} x² φ ≤ φ(a)(a + 1/a)`. -/
lemma tail_second_le (a : ℝ) (ha : 0 < a) :
    (∫ x in Ioi a, x ^ 2 * stdPdf x) ≤ stdPdf a * (a + 1 / a) := by
  rw [tail_second]; have := tail_le a ha
  have e : stdPdf a * (a + 1 / a) = stdPdf a / a + a * stdPdf a := by ring
  linarith

/-- `E[Z² 1{|Z| ≥ a}] ≤ 2 φ(a)(a + 1/a)` for a standard normal `Z`. -/
theorem std_sq_tail_le_exact (a : ℝ) (ha : 0 < a) :
    ∫ z, z ^ 2 * (if a ≤ |z| then 1 else 0) ∂(gaussianReal 0 1) ≤
      2 * (a * stdPdf a + ∫ x in Ioi a, stdPdf x) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  set k : ℝ → ℝ := (Ici a).indicator fun x => x ^ 2 * stdPdf x
  have hk : Integrable k := sq_stdPdf_integrable.indicator measurableSet_Ici
  have heven : ∀ z, stdPdf (-z) = stdPdf z := fun z => by simp [stdPdf]
  have hbound : ∀ z, gaussianPDFReal 0 1 z • (z ^ 2 * (if a ≤ |z| then 1 else 0)) ≤
      k z + k (-z) := by
    intro z
    rw [smul_eq_mul, stdPdf_eq]
    have h0 := stdPdf_nonneg z
    have hkz : 0 ≤ k z := Set.indicator_nonneg (fun x _ => by have := stdPdf_nonneg x; positivity) z
    have hkz' : 0 ≤ k (-z) :=
      Set.indicator_nonneg (fun x _ => by have := stdPdf_nonneg x; positivity) (-z)
    split_ifs with hz
    · rcases le_or_gt 0 z with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hz
        have : k z = z ^ 2 * stdPdf z := Set.indicator_of_mem (Set.mem_Ici.mpr hz) _
        rw [this]; linarith
      · rw [abs_of_neg hz0] at hz
        have : k (-z) = (-z) ^ 2 * stdPdf (-z) := Set.indicator_of_mem (Set.mem_Ici.mpr hz) _
        rw [this, heven, neg_sq]; linarith
    · simp only [mul_zero]; linarith
  have hint_lhs : Integrable fun z => gaussianPDFReal 0 1 z • (z ^ 2 * (if a ≤ |z| then 1 else 0)) := by
    refine Integrable.mono' sq_stdPdf_integrable ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      refine (measurable_gaussianPDFReal 0 1).smul ?_
      refine (by fun_prop : Measurable fun z : ℝ => z ^ 2).mul ?_
      exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
        measurable_const measurable_const
    · refine Eventually.of_forall fun z => ?_
      rw [smul_eq_mul, stdPdf_eq, Real.norm_eq_abs]
      have := stdPdf_nonneg z
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; linarith
      · simp; positivity
  calc _ ≤ ∫ z, (k z + k (-z)) := integral_mono hint_lhs (hk.add hk.comp_neg) hbound
    _ = 2 * ∫ z, k z := by
        rw [integral_add hk hk.comp_neg, integral_neg_eq_self (fun z => k z) volume]; ring
    _ = 2 * (a * stdPdf a + ∫ x in Ioi a, stdPdf x) := by
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, tail_second]
        ring

/-- `E[Z² 1{|Z| ≥ a}] ≤ 2 φ(a)(a + 1/a)` for a standard normal `Z`. -/
theorem std_sq_tail_le (a : ℝ) (ha : 0 < a) :
    ∫ z, z ^ 2 * (if a ≤ |z| then 1 else 0) ∂(gaussianReal 0 1) ≤
      2 * (stdPdf a * (a + 1 / a)) := by
  have h := std_sq_tail_le_exact a ha
  have := tail_le a ha
  have e : stdPdf a * (a + 1 / a) = a * stdPdf a + stdPdf a / a := by ring
  linarith

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
