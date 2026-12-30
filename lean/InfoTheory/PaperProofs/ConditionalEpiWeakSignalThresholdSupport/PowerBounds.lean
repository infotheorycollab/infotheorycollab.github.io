import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerPotential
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

theorem second_compare {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (α ≤ 2 → second α x ≤ α) ∧ (2 ≤ α → α ≤ second α x) := by
  have hp : 0 < 1+x^2 := by positivity
  have hx : 1 ≤ 1+x^2 := le_add_of_nonneg_right (sq_nonneg x)
  have he : α*(1+x^2)^(α/2-2)*(1+x^2) = α*(1+x^2)^(α/2-1) := by
    rw [mul_assoc,← rpow_add_one hp.ne',show α/2-2+1 = α/2-1 by ring]
  unfold second
  constructor
  · intro ha
    have hc : 1+(α-1)*x^2 ≤ 1+x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ α*(1+x^2)^(α/2-2))).trans ?_
    rw [he]
    exact mul_le_of_le_one_right hα.le (rpow_le_one_of_one_le_of_nonpos hx (by linarith))
  intro ha
  have hc : 1+x^2 ≤ 1+(α-1)*x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ α*(1+x^2)^(α/2-2)))
  rw [he]
  exact le_mul_of_one_le_right hα.le (Real.one_le_rpow hx (by linarith))

theorem scalar_hess {g g' g'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hh : ∀ x, HasDerivAt g' (g'' x) x) (x v : ℝ) :
    slope (slope g v) v x = g'' x * v^2 := by
  have he : slope g v = fun y => v * g' y := by
    ext y
    rw [slope,(hd y).hasFDerivAt.fderiv]
    simp
  rw [he,slope,((hh x).const_mul v).hasFDerivAt.fderiv]
  simp
  <;> ring

theorem power_upper {α : ℝ} (hα : 0 < α) (hu : α ≤ 2) (c : ℝ) :
    Upper (powerV α c) (α • ContinuousLinearMap.id ℝ ℝ) := by
  intro v
  have he : ⟪(α • ContinuousLinearMap.id ℝ ℝ) v,v⟫ = α * v^2 := by
    simp <;> ring
  rw [he]
  refine ⟨by positivity,fun x => ?_⟩
  rw [scalar_hess (first_deriv α c) (second_deriv α)]
  exact mul_le_mul_of_nonneg_right ((second_compare hα x).1 hu) (sq_nonneg _)

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.second_compare, ``Potential.scalar_hess, ``Potential.power_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
