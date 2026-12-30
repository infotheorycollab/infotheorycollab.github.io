import InfoTheory.External.ProbabilityApproximation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingGaussian
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord

/-! Closed-CDF finite product form of the independent-row Berry–Esseen
bound. The normalized summands need not have the same law. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open ProbabilityTheory Set

universe u

theorem multiPetrov_independent : PetrovIndependentRows.{u} 30 := by
  intro A _ n P f d V T hV t
  letI : MeasurableSpace A := ⊤
  let μ := Measure.pi fun i => toMeasure (P i)
  let σ := √V
  have hs : 0 < σ := Real.sqrt_pos.mpr hV
  have hsq : σ^2 = V := Real.sq_sqrt hV.le
  let F := fun i a => (f i a - d i) / σ
  let X := fun (i : Fin n) (w : Fin n → A) => F i (w i)
  have hX (i) : Measurable (X i) := (measurable_of_finite (F i)).comp (measurable_pi_apply i)
  have hi : iIndepFun X μ :=
    iIndepFun_pi (μ := fun i => toMeasure (P i)) (X := F)
      (fun i => (measurable_of_finite (F i)).aemeasurable)
  have he (i : Fin n) (v : A → ℝ) :
      (∫ w, v (w i) ∂μ) = ∑ a, (P i).pmf a * v a := by
    have hmap : μ.map (fun w => w i) = toMeasure (P i) :=
      (measurePreserving_eval (fun j => toMeasure (P j)) i).map_eq
    rw [← integral_map (f := v) (measurable_of_finite (fun w : Fin n → A => w i)).aemeasurable
      (measurable_of_finite v).aestronglyMeasurable,hmap,integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [measureReal_def,(P i).nonneg a,smul_eq_mul]
  have hm (i) : (∫ w, X i w ∂μ) = 0 := by
    rw [show (∫ w, X i w ∂μ) = _ from he i (F i)]
    simp only [F,← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,(P i).sum_one,one_mul,d,sub_self,zero_div]
  have hv : ∑ i, variance (X i) μ = 1 := by
    have hv' (i) : variance (X i) μ =
        (∑ a, (P i).pmf a * (f i a - d i)^2) / V := by
      rw [variance_eq_integral (hX i).aemeasurable,hm]
      simp only [sub_zero]
      rw [show (∫ w, X i w ^ 2 ∂μ) = _ from he i (fun a => F i a ^ 2)]
      simp only [F,div_pow,hsq,← mul_div_assoc,← Finset.sum_div]
    simp only [hv',← Finset.sum_div]
    exact div_self hV.ne'
  have h3 : thirdMomentSum X μ = T / σ^3 := by
    unfold thirdMomentSum T
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∫ w, |X i w| ^ 3 ∂μ) = _ from he i (fun a => |F i a| ^ 3)]
    simp only [F,abs_div,abs_of_pos hs,div_pow,← mul_div_assoc,← Finset.sum_div]
  have h2 (i) : MemLp (X i) 2 μ :=
    (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).mpr Integrable.of_finite
  have h := uniformBerryEsseen_thirdMoment h2 hX hi hm hv (fun _ => Integrable.of_finite) t
  rw [h3,cdf_eq_real,cdf_eq_real,multiTesting_cdf_real] at h
  have hμ : μ = toMeasure (trueWordLaw P) := by
    apply Measure.ext_of_singleton
    intro w
    unfold μ
    rw [Measure.pi_singleton,toMeasure_singleton]
    simp only [toMeasure_singleton,trueWordLaw]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (P i).nonneg (w i)).symm
  have hc : (μ.map (fun w => ∑ i, X i w)).real (Iic t) =
      ∑ w : Fin n → A, if (∑ i, f i (w i)) ≤ (∑ i, d i) + σ*t
        then (trueWordLaw P).pmf w else 0 := by
    have hsum : Measurable (fun w => ∑ i, X i w) := Finset.measurable_fun_sum _ fun i _ => hX i
    rw [hμ,← integral_indicator_one measurableSet_Iic,
      integral_map (f := (Iic t).indicator (1 : ℝ → ℝ)) hsum.aemeasurable
        ((measurable_const.indicator measurableSet_Iic).aestronglyMeasurable),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : (∑ i, X i w) ≤ t ↔ (∑ i, f i (w i)) ≤ (∑ i, d i) + σ*t := by
      simp only [X,F,← Finset.sum_div,Finset.sum_sub_distrib,div_le_iff₀ hs]
      constructor <;> intro h' <;> linarith only [h']
    simp only [Set.indicator,mem_Iic,hw,Pi.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp [measureReal_def,(trueWordLaw P).nonneg w]
  rw [hc,thirdMomentBerryEsseenConstant,← mul_div_assoc] at h
  exact h

end
open Lean in
run_cmd do
  for decl in [``multiPetrov_independent] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

