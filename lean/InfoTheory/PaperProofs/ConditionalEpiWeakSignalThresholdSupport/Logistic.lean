import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerBounds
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

def logisticV (c x : ℝ) := c - x + 2 * log (1 + exp x)

theorem logistic_smooth (c : ℝ) : ContDiff ℝ 2 (logisticV c) :=
  (contDiff_const.sub contDiff_id).add (contDiff_const.mul
    ((contDiff_const.add contDiff_id.exp).log (fun x => by change 1 + exp x ≠ 0; positivity)))

theorem logistic_upper (c : ℝ) :
    Upper (logisticV c) ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  have hd (x : ℝ) : HasDerivAt (logisticV c) (1 - 2/(1+exp x)) x := by
    have h := ((hasDerivAt_id' x).const_sub c).add ((((Real.hasDerivAt_exp x).const_add 1).log
      (by dsimp; positivity)).const_mul 2)
    convert h using 1
    · rfl
    field_simp
    ring
  have hh (x : ℝ) : HasDerivAt (fun y => 1 - 2/(1+exp y)) (2*exp x/(1+exp x)^2) x := by
    have h := ((hasDerivAt_const x (2:ℝ)).div ((Real.hasDerivAt_exp x).const_add 1)
      (by dsimp;positivity)).const_sub 1
    convert h using 1 <;> first | rfl | ring
  intro v
  have he : ⟪((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ) v,v⟫ = (1/2:ℝ) * v^2 := by
    simp <;> ring
  rw [he]
  refine ⟨by positivity,fun x => ?_⟩
  rw [scalar_hess hd hh]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (exp x-1)]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.logistic_smooth, ``Potential.logistic_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
