import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PowerMoments
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RareSignal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open Set
namespace Rare
variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Potential

theorem power_analytic (α c x : ℝ) : AnalyticAt ℝ (dens (powerV α c)) x := by
  have he : powerV α c = fun y => c + exp (log (1+y^2) * (α/2)) := by
    ext y
    rw [powerV,Real.rpow_def_of_pos (by positivity : 0 < 1+y^2)]
  rw [he]
  have hd : AnalyticAt ℝ (fun y : ℝ => 1+y^2) x :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact (analyticAt_const.add (((hd.log (by positivity)).mul analyticAt_const).rexp)).neg.rexp

theorem power_fisher {α c : ℝ} (ha : 2 < α) (h : Law (powerV α c) Q) :
    Integrable (fun x => Potential.slope (powerV α c) 1 x ^ 2) Q := by
  have he : Potential.slope (powerV α c) 1 = first α := by
    ext x
    rw [Potential.slope,(first_deriv α c x).hasFDerivAt.fderiv]
    simp
  rw [he]
  have hh : Continuous (first α) := continuous_iff_continuousAt.mpr fun x => (second_deriv α x).continuousAt
  refine ((energy_moment ha h 2).const_mul (α^2)).mono'
    (hh.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hx : 0 < 1+x^2 := by positivity
  have hs : (1+x^2)^(α/2-1) = energy α x / (1+x^2) := by
    rw [eq_div_iff hx.ne',← Real.rpow_add_one hx.ne',sub_add_cancel]
    rfl
  rw [first,hs,show α*x*(energy α x/(1+x^2)) = (α*energy α x)*(x/(1+x^2)) by ring,
    mul_pow,mul_pow]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_pow,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x^2)]

theorem power_divergence {α c : ℝ} (ha : 2 < α) (h : Law (powerV α c) Q) :
    limsup (Weak.scaled mixture Q) (𝓝[>] 0) = ∞ :=
  mixture_diverges ha h.reference.2.1 (tail_exp ha h)

end Rare

open Lean in
run_cmd do
  for n in #[``Rare.power_analytic, ``Rare.power_fisher, ``Rare.power_divergence] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
