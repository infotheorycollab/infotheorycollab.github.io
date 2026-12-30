import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.MomentMatrix
import Mathlib.Probability.Moments.CovarianceBilin
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} [IsProbabilityMeasure Q]
open Weak CR

theorem moments_of_inner (hQ : MemLp id 2 Q) (C : E →L[ℝ] E)
    (hC : ∀ v w : E, (∫ x, ⟪v,x⟫ * ⟪w,x⟫ ∂Q) = ⟪v,C w⟫) :
    Moments Q C := by
  intro A
  let b := stdOrthonormalBasis ℝ E
  have he (x : E) : ⟪A x,x⟫ = ∑ i, ⟪b i,x⟫ * ⟪A.adjoint (b i),x⟫ := by
    calc
      _ = ⟪x,A x⟫ := real_inner_comm x (A x)
      _ = ∑ i, ⟪x,b i⟫ * ⟪b i,A x⟫ := (b.sum_inner_mul_inner x (A x)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [A.adjoint_inner_left, real_inner_comm (b i) x]
  have hi (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => ⟪b i,x⟫ * ⟪A.adjoint (b i),x⟫) Q :=
    memLp_one_iff_integrable.mp ((hQ.const_inner (b i)).mul (hQ.const_inner (A.adjoint (b i))))
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hC]
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i,C (A.adjoint (b i))⟫ = ⟪b i,A (C (b i))⟫
  rw [← A.adjoint_inner_left, ← hC, ← hC]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem canonical_moments (hQ : MemLp id 2 Q) :
    Moments Q (covarianceOperator Q) := by
  refine moments_of_inner hQ _ fun v w => ?_
  rw [real_inner_comm (covarianceOperator Q w) v, covarianceOperator_inner hQ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem fisher_exists_of_score {b : E → E} (h : Score Q b) :
    ∃ J : E →ₗ[ℝ] E, Moments (Q.map b) J.toContinuousLinearMap ∧ fisherMatrix Q J := by
  haveI : IsProbabilityMeasure (Q.map b) :=
    (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have he : MemLp b 2 Q :=
    (memLp_two_iff_integrable_sq_norm h.measurable.aestronglyMeasurable).mpr h.finite
  have hp : MemLp id 2 (Q.map b) :=
    (memLp_map_measure_iff aestronglyMeasurable_id h.measurable.aemeasurable).mpr he
  let J := covarianceOperator (Q.map b)
  have hm : Moments (Q.map b) J.toLinearMap.toContinuousLinearMap := canonical_moments hp
  exact ⟨J.toLinearMap,hm,b,h,hm⟩

theorem equiv_of_strict_positive {J : E →ₗ[ℝ] E}
    (h : ∀ v : E, v ≠ 0 → 0 < ⟪v,J v⟫) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap = J := by
  have hinj : Function.Injective J := by
    intro x y hxy
    by_contra hne
    have hz := h (x-y) (sub_ne_zero.mpr hne)
    rw [map_sub, hxy, sub_self, inner_zero_right] at hz
    exact (lt_irrefl _ hz)
  exact ⟨LinearEquiv.ofBijective J ⟨hinj,LinearMap.surjective_of_injective hinj⟩,rfl⟩

open Lean in
run_cmd do
  for n in #[``moments_of_inner, ``canonical_moments, ``fisher_exists_of_score, ``equiv_of_strict_positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
