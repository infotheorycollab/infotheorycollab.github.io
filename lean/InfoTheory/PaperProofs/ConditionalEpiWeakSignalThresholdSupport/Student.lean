import Mathlib.Analysis.Calculus.Deriv.Inv
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DensityTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

/-- The additive normalizing constant absorbs the log of the scale. -/
def student (ν a c : ℝ) (x : E) := c + a * log (ν + ‖x‖^2)

variable {ν a : ℝ} (c : ℝ)

theorem student_smooth (hn : 0 < ν) : ContDiff ℝ 2 (student ν a c : E → ℝ) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))).log
    (fun x => by change ν + ‖x‖^2 ≠ 0;positivity)))

theorem student_slope (hn : 0 < ν) (v : E) :
    slope (student ν a c) v = fun x => a * ((ν + ‖x‖^2)⁻¹ * (2 * ⟪v,x⟫)) := by
  ext x
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add ν).log (by dsimp; positivity)
  rw [slope,show fderiv ℝ (student ν a c) x = _ from ((hd.const_mul a).const_add c).fderiv]
  simp [real_inner_comm v,two_smul]
  <;> ring

theorem student_upper (hn : 0 < ν) (ha : 0 ≤ a) :
    Upper (student ν a c : E → ℝ) ((2*a/ν) • ContinuousLinearMap.id ℝ E) := by
  intro v
  have he : ⟪((2*a/ν) • ContinuousLinearMap.id ℝ E) v,v⟫ = (2*a/ν) * ‖v‖^2 := by
    simp [real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [he]
  refine ⟨by positivity,fun x => ?_⟩
  have hd := (hasDerivAt_inv (by positivity : ν + ‖x‖^2 ≠ 0)).comp_hasFDerivAt x
    ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add ν)
  have hh := (hd.mul ((innerSL ℝ v).hasFDerivAt.const_mul 2)).const_mul a
  rw [student_slope c hn,slope]
  erw [hh.fderiv]
  have hle : (ν+‖x‖^2)⁻¹ ≤ ν⁻¹ := by
    simpa using one_div_le_one_div_of_le hn (le_add_of_nonneg_right (sq_nonneg ‖x‖))
  simp [real_inner_comm v x,real_inner_self_eq_norm_sq,two_smul,div_eq_mul_inv]
  nlinarith [mul_nonneg ha (mul_nonneg (sq_nonneg (⟪v,x⟫)) (inv_nonneg.mpr (sq_nonneg (ν+‖x‖^2)))),
    mul_le_mul_of_nonneg_left hle (mul_nonneg ha (sq_nonneg ‖v‖))]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.student_smooth, ``Potential.student_slope, ``Potential.student_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
