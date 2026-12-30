import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Elementary estimates for the integral operator with kernel `(p0 y + p1 x)^{-1/2}`. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory Set intervalIntegral

/-- The integral of `(a y + s)^{-1/2}` over an interval on which `a y + s ≥ 0`. -/
lemma ker_integral {a s u v : ℝ} (ha : 0 < a) (huv : u ≤ v) (hs : 0 ≤ a * u + s) :
    IntervalIntegrable (fun y => (Real.sqrt (a * y + s))⁻¹) volume u v ∧
      ∫ y in u..v, (Real.sqrt (a * y + s))⁻¹ =
        2 / a * (Real.sqrt (a * v + s) - Real.sqrt (a * u + s)) := by
  have hc : ContinuousOn (fun y => 2 / a * Real.sqrt (a * y + s)) (Icc u v) := by fun_prop
  have hd : ∀ y ∈ Ioo u v,
      HasDerivAt (fun y => 2 / a * Real.sqrt (a * y + s)) (Real.sqrt (a * y + s))⁻¹ y := by
    intro y hy
    have hpos : 0 < a * y + s := by nlinarith [hy.1]
    have h1 : HasDerivAt (fun y => a * y + s) a y := by
      simpa using ((hasDerivAt_id y).const_mul a).add_const s
    refine ((h1.sqrt hpos.ne').const_mul (2 / a)).congr_deriv ?_
    have := Real.sqrt_pos.mpr hpos
    field_simp
  have hi : IntervalIntegrable (fun y => (Real.sqrt (a * y + s))⁻¹) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    exact integrableOn_deriv_of_nonneg hc hd fun y _ => by positivity
  refine ⟨hi, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le huv hc hd hi]; ring

variable {p0 p1 : ℝ}

lemma ker_unit (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun y => (Real.sqrt (p0 * y + p1 * x))⁻¹) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, (Real.sqrt (p0 * y + p1 * x))⁻¹ =
        2 / p0 * (Real.sqrt (p0 + p1 * x) - Real.sqrt (p1 * x)) := by
  simpa using ker_integral (s := p1 * x) h0 zero_le_one (by simpa using mul_nonneg h1 hx)

/-- The kernel against a bounded measurable function is integrable. -/
lemma ker_mul_integrable (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) :
    IntervalIntegrable (fun y => (Real.sqrt (p0 * y + p1 * x))⁻¹ * f y) volume 0 1 := by
  have h := (ker_unit h0 h1 hx).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  exact Integrable.mul_bdd (c := B) h hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun y hy => hB y ⟨hy.1.le, hy.2⟩))

lemma Kop_mono (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ} (hx : 0 ≤ x) {f g : ℝ → ℝ} {B B' : ℝ}
    (hf : Measurable f) (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B)
    (hg : Measurable g) (hB' : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B')
    (hfg : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y) : Kop p0 p1 f x ≤ Kop p0 p1 g x :=
  integral_mono_on zero_le_one (ker_mul_integrable h0 h1 hx hf hB)
    (ker_mul_integrable h0 h1 hx hg hB') fun y hy =>
      mul_le_mul_of_nonneg_left (hfg y hy) (by positivity)

lemma Kop_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    Kop p0 p1 (fun y => c * f y) x = c * Kop p0 p1 f x := by
  unfold Kop
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

lemma Kop_sub (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ} (hx : 0 ≤ x) {f g : ℝ → ℝ} {B B' : ℝ}
    (hf : Measurable f) (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B)
    (hg : Measurable g) (hB' : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B') :
    Kop p0 p1 (fun y => f y - g y) x = Kop p0 p1 f x - Kop p0 p1 g x := by
  unfold Kop
  rw [← intervalIntegral.integral_sub (ker_mul_integrable h0 h1 hx hf hB)
    (ker_mul_integrable h0 h1 hx hg hB')]
  congr 1; ext y; ring

lemma Kop_one (h0 : 0 < p0) (h1 : 0 ≤ p1) {x : ℝ} (hx : 0 ≤ x) :
    Kop p0 p1 (fun _ => 1) x = 2 / p0 * (Real.sqrt (p0 + p1 * x) - Real.sqrt (p1 * x)) := by
  simpa [Kop] using (ker_unit h0 h1 hx).2

/-- The image of a bounded function is Hölder continuous with exponent `1/2`. -/
lemma Kop_holder (h0 : 0 < p0) (h1 : 0 ≤ p1) {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    |Kop p0 p1 f x - Kop p0 p1 f x'| ≤ B * (2 / p0) * Real.sqrt (p1 * |x - x'|) := by
  wlog hxx : x ≤ x' generalizing x x'
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hx' hx (le_of_not_ge hxx)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨i1, e1⟩ := ker_unit h0 h1 hx
  obtain ⟨i2, e2⟩ := ker_unit h0 h1 hx'
  have hs : p1 * x ≤ p1 * x' := mul_le_mul_of_nonneg_left hxx h1
  have hdiff : Kop p0 p1 f x - Kop p0 p1 f x' = ∫ y in (0 : ℝ)..1,
      ((Real.sqrt (p0 * y + p1 * x))⁻¹ - (Real.sqrt (p0 * y + p1 * x'))⁻¹) * f y := by
    unfold Kop
    rw [← intervalIntegral.integral_sub (ker_mul_integrable h0 h1 hx hf hB)
      (ker_mul_integrable h0 h1 hx' hf hB)]
    congr 1; ext y; ring
  have hbound : |Kop p0 p1 f x - Kop p0 p1 f x'| ≤ ∫ y in (0 : ℝ)..1,
      B * ((Real.sqrt (p0 * y + p1 * x))⁻¹ - (Real.sqrt (p0 * y + p1 * x'))⁻¹) := by
    rw [hdiff, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun y hy => ?_) ((i1.sub i2).const_mul B)
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hpos : 0 < p0 * y + p1 * x := by nlinarith [mul_pos h0 hy.1, mul_nonneg h1 hx]
    have hk : (Real.sqrt (p0 * y + p1 * x'))⁻¹ ≤ (Real.sqrt (p0 * y + p1 * x))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt (by linarith))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy') (sub_nonneg.mpr hk)
  refine hbound.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i2, e1, e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm : Real.sqrt (p0 + p1 * x) ≤ Real.sqrt (p0 + p1 * x') := Real.sqrt_le_sqrt (by linarith)
  have hd : Real.sqrt (p1 * x') ≤ Real.sqrt (p1 * x) + Real.sqrt (p1 * |x - x'|) := by
    have e : p1 * x' = p1 * x + p1 * |x - x'| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxx)]; ring
    conv_lhs => rw [e]
    have h2 : 0 ≤ p1 * |x - x'| := mul_nonneg h1 (abs_nonneg _)
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (mul_nonneg h1 hx),
      Real.sq_sqrt h2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (p1 * x)) (Real.sqrt_nonneg (p1 * |x - x'|))]
  linarith

/-- The kernel is at least `(p0 + p1)^{-1/2}`, so nonzero functions have positive images. -/
lemma Kop_lower (h0 : 0 < p0) (h1 : 0 ≤ p1) {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) (hf0 : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (Real.sqrt (p0 + p1))⁻¹ * ∫ y in (0 : ℝ)..1, f y ≤ Kop p0 p1 f x := by
  have hfi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact Integrable.of_bound hf.aestronglyMeasurable B
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun y hy => hB y ⟨hy.1.le, hy.2⟩))
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on_of_le_Ioo zero_le_one (hfi.const_mul _)
    (ker_mul_integrable h0 h1 hx.1 hf hB) fun y hy => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf0 y ⟨hy.1.le, hy.2.le⟩)
  have hpos : 0 < p0 * y + p1 * x := by nlinarith [mul_pos h0 hy.1, mul_nonneg h1 hx.1]
  refine inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt ?_)
  nlinarith [mul_le_mul_of_nonneg_left hy.2.le h0.le, mul_le_mul_of_nonneg_left hx.2 h1]

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
