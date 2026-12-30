import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakScore
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open scoped ContDiff RealInnerProductSpace
namespace CR
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P]

variable {P} {b : E → E}

theorem second_positive (hb : Score P b) (h : Integrable (fun x : E => ‖x‖^2) P)
    (a : E) {v : E} (hv : v ≠ 0) : 0 < second P v a := by
  by_contra! hn
  have hp := real_inner_self_pos.mpr hv
  let t := (info P b v + 1) / (2 * ⟪v,v⟫)
  have hq := score_bound hb h a v (t • v)
  have ht : second P (t • v) a = t^2 * second P v a := by
    unfold second
    simp_rw [real_inner_smul_left,mul_pow,integral_const_mul]
  have he : 2 * (t * ⟪v,v⟫) = info P b v + 1 := by
    unfold t
    field_simp
  rw [ht,real_inner_smul_left,he] at hq
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]

/-- Operator form. The covariance operator is specified by its quadratic
form. Its invertibility follows from the weak score identity itself. -/
theorem matrix_cramer_rao (hb : Score P b) (h : Integrable (fun x : E => ‖x‖^2) P)
    (cov : E →ₗ[ℝ] E)
    (hc : ∀ w, ⟪w, cov w⟫ = second P w (∫ x, x ∂P)) :
    ∃ A : E ≃ₗ[ℝ] E, A.toLinearMap = cov ∧
      (∀ v, v ≠ 0 → 0 < ⟪v,A.symm v⟫) ∧
      ∀ v, ⟪v,A.symm v⟫ ≤ info P b v := by
  let a := ∫ x, x ∂P
  have hi : Function.Injective cov := by
    intro x y hxy
    by_contra hne
    have ht := second_positive hb h a (sub_ne_zero.mpr hne)
    change 0 < second P (x-y) (∫ x, x ∂P) at ht
    rw [← hc,map_sub,hxy,sub_self,inner_zero_right] at ht
    exact lt_irrefl _ ht
  let A := LinearEquiv.ofBijective cov ⟨hi,LinearMap.surjective_of_injective hi⟩
  have he (v : E) : ⟪v,A.symm v⟫ = second P (A.symm v) a := by
    rw [real_inner_comm]
    exact (congrArg (fun z => ⟪A.symm v,z⟫) (A.apply_symm_apply v)).symm.trans (hc _)
  refine ⟨A,rfl,?_,?_⟩
  · intro v hv
    rw [he]
    exact second_positive hb h a (fun hz => hv (A.symm.injective (hz.trans (map_zero A.symm).symm)))
  intro v
  have hl := score_bound hb h a v (A.symm v)
  rw [real_inner_comm,he] at hl
  rw [he]
  linarith

end CR

open Lean in
run_cmd do
  for n in #[``CR.second_positive, ``CR.matrix_cramer_rao] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
