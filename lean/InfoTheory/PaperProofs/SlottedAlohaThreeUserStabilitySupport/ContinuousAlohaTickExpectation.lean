import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaHarrisStep
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Lean.Util.CollectAxioms

/-! Bounded tick expectations under an invariant finite-mark queue law. -/

open MeasureTheory Filter Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Integrating a test under a countable PMF mixture averages its
conditional integrals. -/
theorem aloha_ct_integral_pmf_bind {Z X : Type*} [MeasurableSpace X]
    (P : PMF Z) (K : Z → PMF X) (f : X → ℝ) (hf : Integrable f (P.bind K).toMeasure) :
    (∫ y, f y ∂(P.bind K).toMeasure) = ∑' z, (P z).toReal * ∫ y, f y ∂(K z).toMeasure := by
  have hsum : (P.bind K).toMeasure = Measure.sum (fun z => P z • (K z).toMeasure) := by
    ext S hS
    rw [PMF.toMeasure_bind_apply _ _ _ hS, Measure.sum_apply _ hS]
    rfl
  rw [hsum] at hf ⊢
  rw [integral_sum_measure hf]
  simp only [integral_smul_measure, smul_eq_mul]

/-- The expectation operator of one actual finite mark preserves the
integral of every bounded test under an invariant queue PMF. -/
theorem aloha_ct_mark_integral_invariant {Z X : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : ProbabilityMeasure X) (D : PMF Z) (U : X → Z → X)
    (hinv : let P := (ν : Measure X).toPMF; P.bind (fun x => D.map (U x)) = P)
    (g : X → ℝ) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    (∫ x, harrisMarkStep (fun z => (D z).toReal) U g x ∂(ν : Measure X)) = ∫ x, g x ∂(ν : Measure X) := by
  let μ := (ν : Measure X)
  let P := μ.toPMF
  let K := fun x => D.map (U x)
  let H := harrisMarkStep (fun z => (D z).toReal) U g
  have hStep (x : X) : H x = ∫ y, g y ∂(K x).toMeasure := by
    have hU : Measurable (U x) := Measurable.of_discrete
    have hMap : D.toMeasure.map (U x) = (K x).toMeasure := PMF.toMeasure_map (U x) D hU
    rw [← hMap, integral_map_of_stronglyMeasurable hU Measurable.of_discrete.stronglyMeasurable,
      PMF.integral_eq_sum]
    rfl
  have hH : Integrable H P.toMeasure :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, hStep]
      calc
        _ ≤ ∫ y, |g y| ∂(K x).toMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ _y, B ∂(K x).toMeasure := integral_mono_of_nonneg
          (Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _) (Eventually.of_forall hB)
        _ = _ := by simp only [integral_const, probReal_univ, one_smul])
  have hg : Integrable g (P.bind K).toMeasure :=
    Integrable.of_bound AEStronglyMeasurable.of_discrete B (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hB x)
  have hP : P.toMeasure = μ := Measure.toPMF_toMeasure μ
  change (∫ x, H x ∂μ) = ∫ x, g x ∂μ
  calc
    _ = ∫ x, H x ∂P.toMeasure := by rw [hP]
    _ = ∑' x, (P x).toReal * ∫ y, g y ∂(K x).toMeasure := by
      rw [PMF.integral_eq_tsum _ _ hH]
      simp only [hStep, smul_eq_mul]
    _ = ∫ y, g y ∂(P.bind K).toMeasure := (aloha_ct_integral_pmf_bind P K g hg).symm
    _ = _ := by
      change P.bind K = P at hinv
      rw [hinv, hP]

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_integral_pmf_bind, ``aloha_ct_mark_integral_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
