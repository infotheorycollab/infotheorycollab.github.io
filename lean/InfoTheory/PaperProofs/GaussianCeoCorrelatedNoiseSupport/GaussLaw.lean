import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.GaussTail
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The jointly Gaussian pair `(A, B)` and the law of `T = A - c B`

`abLaw r` is the law of `(Z₁, r Z₁ + √(1 - r²) Z₂)` for independent standard normals `Z₁, Z₂`:
unit variances and correlation `r`.  Under it `T = A - c B ~ N(0, V)` with
`V = 1 + c² - 2 r c = (1 - r c)² + c² (1 - r²)`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- Law of the unit-variance Gaussian pair with correlation `r`. -/
def abLaw (r : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
    (fun z => (z.1, r * z.1 + Real.sqrt (1 - r ^ 2) * z.2))

instance (r : ℝ) : IsProbabilityMeasure (abLaw r) := by
  unfold abLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun z : ℝ × ℝ => (z.1, r * z.1 + Real.sqrt (1 - r ^ 2) * z.2))).aemeasurable).mpr
    inferInstance

/-- `V = 1 + c² - 2 r c` as a nonnegative real (meaningful for `r² ≤ 1`). -/
def varT (r c : ℝ) : ℝ≥0 := (1 + c ^ 2 - 2 * r * c).toNNReal

lemma varT_coe {r : ℝ} (hr : r ^ 2 ≤ 1) (c : ℝ) : (varT r c : ℝ) = 1 + c ^ 2 - 2 * r * c := by
  unfold varT
  rw [Real.coe_toNNReal _ (by nlinarith [sq_nonneg (c - r)])]

/-- `T = A - c B` is `N(0, V)` under `abLaw r`. -/
theorem abLaw_map_T {r : ℝ} (hr : r ^ 2 ≤ 1) (c : ℝ) :
    (abLaw r).map (fun ω => ω.1 - c * ω.2) = gaussianReal 0 (varT r c) := by
  set G := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hα : 0 ≤ 1 - r ^ 2 := by linarith
  unfold abLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  set s := Real.sqrt (1 - r ^ 2)
  have e : ((fun ω : ℝ × ℝ => ω.1 - c * ω.2) ∘ fun z : ℝ × ℝ => (z.1, r * z.1 + s * z.2)) =
      (fun z : ℝ × ℝ => (1 - r * c) * z.1) + (fun z : ℝ × ℝ => (-(c * s)) * z.2) := by
    funext z; simp only [Function.comp, Pi.add_apply]; ring
  rw [e]
  have hind : IndepFun (fun z : ℝ × ℝ => (1 - r * c) * z.1) (fun z : ℝ × ℝ => (-(c * s)) * z.2) G :=
    indepFun_prod (X := fun x : ℝ => (1 - r * c) * x) (Y := fun y : ℝ => (-(c * s)) * y)
      (by fun_prop) (by fun_prop)
  have hX : HasLaw (fun z : ℝ × ℝ => (1 - r * c) * z.1)
      (gaussianReal 0 (⟨(1 - r * c) ^ 2, sq_nonneg _⟩ * 1)) G := by
    refine ⟨by fun_prop, ?_⟩
    have : (fun z : ℝ × ℝ => (1 - r * c) * z.1) = (fun x => (1 - r * c) * x) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, gaussianReal_map_const_mul, mul_zero]
    try rfl
  have hY : HasLaw (fun z : ℝ × ℝ => (-(c * s)) * z.2)
      (gaussianReal 0 (⟨(-(c * s)) ^ 2, sq_nonneg _⟩ * 1)) G := by
    refine ⟨by fun_prop, ?_⟩
    have : (fun z : ℝ × ℝ => (-(c * s)) * z.2) = (fun y => (-(c * s)) * y) ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, gaussianReal_map_const_mul, mul_zero]
    try rfl
  rw [gaussianReal_add_gaussianReal_of_indepFun hind hX hY, add_zero]
  congr 1
  ext
  rw [varT_coe hr]
  change (1 - r * c) ^ 2 * 1 + (-(c * s)) ^ 2 * 1 = 1 + c ^ 2 - 2 * r * c
  rw [neg_sq, mul_pow, Real.sq_sqrt hα]
  ring

/-- Under `N(0, V)`, `x²` is integrable and `∫ x² = V`. -/
lemma integral_sq_gaussianReal (V : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 V) ∧
      ∫ x, x ^ 2 ∂(gaussianReal 0 V) = V := by
  have hm : MemLp id 2 (gaussianReal 0 V) := memLp_id_gaussianReal 2
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 V) := by
    simpa using hm.integrable_sq
  refine ⟨hint, ?_⟩
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := V)
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable (by
    simpa using integral_id_gaussianReal (μ := (0 : ℝ)) (v := V))] at hv
  simpa using hv

/-- `E[T² 1{|T| ≥ a √V}] ≤ 2 V φ(a)(a + 1/a)` for `T ~ N(0, V)`. -/
theorem gauss_sq_tail_le (V : ℝ≥0) (hV : 0 < (V : ℝ)) (a : ℝ) (ha : 0 < a) :
    ∫ x, x ^ 2 * (if a * Real.sqrt V ≤ |x| then 1 else 0) ∂(gaussianReal 0 V) ≤
      2 * V * (a * stdPdf a + ∫ x in Set.Ioi a, stdPdf x) := by
  set sV := Real.sqrt (V : ℝ)
  have hs : 0 < sV := Real.sqrt_pos.mpr hV
  have hmap : (gaussianReal 0 1).map (sV * ·) = gaussianReal 0 V := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; simp [sV, Real.sq_sqrt hV.le]
  rw [← hmap, integral_map (by fun_prop)]
  · have e : (fun z : ℝ => (sV * z) ^ 2 * (if a * sV ≤ |sV * z| then 1 else 0)) =
        fun z => (V : ℝ) * (z ^ 2 * (if a ≤ |z| then 1 else 0)) := by
      funext z
      rw [abs_mul, abs_of_pos hs, mul_pow, Real.sq_sqrt hV.le]
      have : a * sV ≤ sV * |z| ↔ a ≤ |z| := by
        rw [mul_comm a]; exact mul_le_mul_iff_of_pos_left hs
      by_cases h : a ≤ |z| <;> simp [h, this] <;> ring
    rw [e, integral_const_mul]
    have := std_sq_tail_le_exact a ha
    nlinarith
  · refine Measurable.aestronglyMeasurable ?_
    refine (by fun_prop : Measurable fun x : ℝ => x ^ 2).mul ?_
    exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      measurable_const measurable_const

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
