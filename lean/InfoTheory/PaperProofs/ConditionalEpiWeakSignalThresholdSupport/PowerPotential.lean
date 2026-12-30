import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DensityTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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

def powerV (α c x : ℝ) := c + (1+x^2)^(α/2)
def first (α x : ℝ) := α*x*(1+x^2)^(α/2-1)
def second (α x : ℝ) := α*(1+x^2)^(α/2-2)*(1+(α-1)*x^2)

theorem power_smooth (α c : ℝ) : ContDiff ℝ 2 (powerV α c) :=
  contDiff_const.add ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
    fun x => by change (1:ℝ)+x^2 ≠ 0;positivity)

theorem first_deriv (α c x : ℝ) : HasDerivAt (powerV α c) (first α x) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using (((hasDerivAt_id' x).pow 2).const_add 1)
  convert (h.rpow_const (p := α/2) (.inl (by dsimp; positivity))).const_add c using 1
  · rfl
  unfold first
  ring

theorem second_deriv (α x : ℝ) : HasDerivAt (first α) (second α x) x := by
  have h : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
    simpa using (((hasDerivAt_id' x).pow 2).const_add 1)
  have hx : HasDerivAt (fun y : ℝ => α*y) α x := by
    simpa using (hasDerivAt_id' x).const_mul α
  have hs : (1+x^2)^(α/2-1) = (1+x^2)^(α/2-2)*(1+x^2) := by
    rw [← Real.rpow_add_one (by positivity : 1+x^2 ≠ 0)]
    ring_nf
  convert hx.mul (h.rpow_const (p := α/2-1) (.inl (by dsimp; positivity))) using 1
  · rfl
  unfold second
  rw [hs,show α/2-1-1 = α/2-2 by ring]
  ring

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.power_smooth, ``Potential.first_deriv, ``Potential.second_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
