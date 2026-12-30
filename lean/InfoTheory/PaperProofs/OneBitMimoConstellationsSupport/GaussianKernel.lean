import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianCurvature
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The finite-output Gaussian sign kernel and its mutual information over Borel input laws. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter MeasureTheory ProbabilityTheory Set
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  (normalCdf_pos hasDerivAt_normalCdf)
open scoped BigOperators Topology

variable {n r : ℕ}

/-- Conditional mass of a sign word under independent unit-variance Gaussian noise. -/
noncomputable def gaussianMimoMass (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ)
    (y : Fin r → Bool) : ℝ :=
  ∏ i, gaussianPlus (if y i then rowReadout (H i) x else -rowReadout (H i) x)

theorem gaussianMimoMass_pos (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin r → Bool) :
    0 < gaussianMimoMass H x y :=
  Finset.prod_pos fun i _ => by rw [gaussianPlus_eq_normalCdf]; exact normalCdf_pos _

theorem gaussianMimoMass_sum (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ y : Fin r → Bool, gaussianMimoMass H x y = 1 := by
  unfold gaussianMimoMass
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    gaussianPlus (if b then rowReadout (H i) x else -rowReadout (H i) x))]
  simp [gaussianPlus_neg]

private theorem gaussianMimoMass_le_one (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ)
    (y : Fin r → Bool) : gaussianMimoMass H x y ≤ 1 := by
  rw [← gaussianMimoMass_sum H x]
  exact Finset.single_le_sum (fun y _ => (gaussianMimoMass_pos H x y).le) (Finset.mem_univ y)

theorem continuous_gaussianMimoMass (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) :
    Continuous (fun x => gaussianMimoMass H x y) := by
  have hcont : Continuous gaussianPlus := by
    have he : gaussianPlus = InfoTheory.PaperProofs.OpticalIntensityPeakPlateau.normalCdf :=
      funext gaussianPlus_eq_normalCdf
    rw [he]
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_normalCdf t).continuousAt
  unfold gaussianMimoMass
  refine continuous_finsetProd _ ?_
  intro i _
  have hi : Continuous (rowReadout (H i)) := by unfold rowReadout; fun_prop
  cases hy : y i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hcont.comp hi.neg
  · exact hcont.comp hi

private def boundedOfNonneg {Ω : Type*} [TopologicalSpace Ω] (f : Ω → ℝ) (hf : Continuous f)
    (B : ℝ) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ B) : BoundedContinuousFunction Ω ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ B fun x y => by
    change dist (f x) (f y) ≤ B
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩

/-- Output law of the Gaussian sign channel after averaging over the input. -/
noncomputable def gaussianMimoOutputMass (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) : ℝ :=
  ∫ x, gaussianMimoMass H x y ∂(μ : Measure (Fin n → ℝ))

private theorem continuous_gaussianMimoOutputMass (H : Fin r → Fin n → ℝ) (y : Fin r → Bool) :
    Continuous (fun μ => gaussianMimoOutputMass H μ y) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (boundedOfNonneg _ (continuous_gaussianMimoMass H y) 1
      (fun x => ⟨(gaussianMimoMass_pos H x y).le, gaussianMimoMass_le_one H x y⟩))

theorem gaussianMimoMass_integrable (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    Integrable (fun x => gaussianMimoMass H x y) (μ : Measure (Fin n → ℝ)) := by
  refine Integrable.of_bound (continuous_gaussianMimoMass H y).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gaussianMimoMass_pos H x y)]
  exact gaussianMimoMass_le_one H x y

theorem gaussianMimoOutputMass_pos (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) (y : Fin r → Bool) :
    0 < gaussianMimoOutputMass H μ y := by
  unfold gaussianMimoOutputMass
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (gaussianMimoMass_pos H x y).le)
    (gaussianMimoMass_integrable H μ y)]
  rw [show Function.support _ = univ from Set.eq_univ_of_forall fun x =>
    (gaussianMimoMass_pos H x y).ne', measure_univ]
  exact zero_lt_one

theorem gaussianMimoOutputMass_sum (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : ∑ y, gaussianMimoOutputMass H μ y = 1 := by
  unfold gaussianMimoOutputMass
  rw [← integral_finsetSum Finset.univ (fun y _ => gaussianMimoMass_integrable H μ y)]
  simp_rw [gaussianMimoMass_sum]
  simp

noncomputable def conditionalSignEntropy (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ y : Fin r → Bool, Real.negMulLog (gaussianMimoMass H x y)

private theorem conditionalSignEntropy_bounds (H : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    0 ≤ conditionalSignEntropy H x ∧ conditionalSignEntropy H x ≤ Fintype.card (Fin r → Bool) := by
  unfold conditionalSignEntropy
  constructor
  · exact Finset.sum_nonneg fun y _ => Real.negMulLog_nonneg (gaussianMimoMass_pos H x y).le
      (gaussianMimoMass_le_one H x y)
  · calc
      _ ≤ ∑ _y : Fin r → Bool, (1 : ℝ) := Finset.sum_le_sum fun y _ =>
        (Real.negMulLog_le_one_sub_self (gaussianMimoMass_pos H x y).le).trans (sub_le_self _ (gaussianMimoMass_pos H x y).le)
      _ = _ := by simp

theorem continuous_conditionalSignEntropy (H : Fin r → Fin n → ℝ) :
    Continuous (conditionalSignEntropy H) :=
  continuous_finsetSum _ (fun y _ => Real.continuous_negMulLog.comp (continuous_gaussianMimoMass H y))

theorem conditionalSignEntropy_integrable (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : Integrable (conditionalSignEntropy H) μ.toMeasure := by
  refine Integrable.of_bound (continuous_conditionalSignEntropy H).aestronglyMeasurable
    (Fintype.card (Fin r → Bool)) (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (conditionalSignEntropy_bounds H x).1] using
    (conditionalSignEntropy_bounds H x).2

/-- The mutual information in nats of the Gaussian sign channel. -/
noncomputable def gaussianMimoInformation (H : Fin r → Fin n → ℝ)
    (μ : ProbabilityMeasure (Fin n → ℝ)) : ℝ :=
  (∑ y, Real.negMulLog (gaussianMimoOutputMass H μ y)) -
    ∫ x, conditionalSignEntropy H x ∂(μ : Measure (Fin n → ℝ))

theorem continuous_gaussianMimoInformation (H : Fin r → Fin n → ℝ) :
    Continuous (gaussianMimoInformation H) := by
  unfold gaussianMimoInformation
  refine (continuous_finsetSum _ (fun y _ => Real.continuous_negMulLog.comp
    (continuous_gaussianMimoOutputMass H y))).sub ?_
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (boundedOfNonneg _ (continuous_conditionalSignEntropy H)
      (Fintype.card (Fin r → Bool)) (conditionalSignEntropy_bounds H))

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoMass_pos, ``gaussianMimoMass_sum, ``gaussianMimoOutputMass_pos,
      ``gaussianMimoOutputMass_sum, ``continuous_gaussianMimoInformation] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
