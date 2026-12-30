import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialTest
import Mathlib.Analysis.Calculus.Taylor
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

theorem along {f : E → ℝ} (hd : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (slope f v (x + t • v)) t := by
  have hg : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t hg

theorem Law.taylor (h : Law V Q) (x v : E) {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Set.Ioo 0 ε, V (x + ε • v) - V x - ε * slope V v x =
      slope (slope V v) v (x + t • v) * ε^2 / 2 := by
  let f (s : ℝ) := V (x + s • v)
  have hc : ContDiff ℝ 2 f := h.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd := along (h.smooth.differentiable (by norm_num)) x v
  have h₁ : _root_.deriv f = fun s => slope V v (x + s • v) := funext fun t => (hd t).deriv
  have h₂ := along ((h.slope_smooth v).differentiable (by norm_num)) x v
  obtain ⟨t,ht,hh⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := 1) he.ne (by norm_num; exact hc.contDiffOn)
  rw [Set.uIoo_of_lt he] at ht
  refine ⟨t,ht,?_⟩
  have h₀ := (hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc he.ne 0 Set.left_mem_uIcc)
  rw [taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,
    show derivWithin f (Set.uIcc 0 ε) 0 = _ from h₀,
    iteratedDeriv_succ,iteratedDeriv_one,h₁,(h₂ t).deriv] at hh
  norm_num [f, Nat.factorial] at hh
  linarith

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.along, ``Potential.Law.taylor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
