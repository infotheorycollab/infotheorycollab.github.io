import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.TaylorStep
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.JointHessian
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.PotentialCost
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

def rem (V : E → ℝ) (ε : ℝ) (z : E × E) :=
  2 / ε^2 * (changeV V ε z - ε * lin V z)

def envelope (V : E → ℝ) (ε : ℝ) (z : E × E) := max (hess V z) (rem V ε z)

theorem Law.rem_eq (h : Law V Q) {ε : ℝ} (he : 0 < ε) (z : E × E) :
    ∃ t ∈ Set.Ioo 0 ε, rem V ε z = hess V (z.1 + t • z.2,z.2) := by
  obtain ⟨t,ht,hh⟩ := h.taylor z.1 z.2 he
  refine ⟨t,ht,?_⟩
  change 2 / ε^2 * (V (z.1 + ε • z.2) - V z.1 - ε * slope V z.2 z.1) =
    slope (slope V z.2) z.2 (z.1 + t • z.2)
  rw [hh]
  field_simp

theorem Law.envelope_le (h : Law V Q) {A : E →L[ℝ] E} (ha : Upper V A)
    {ε : ℝ} (he : 0 < ε) (z : E × E) : envelope V ε z ≤ quad A z.2 := by
  obtain ⟨t,_,ht⟩ := h.rem_eq he z
  rw [envelope,ht]
  exact max_le ((ha z.2).2 _) ((ha z.2).2 _)

theorem Law.envelope_cont (h : Law V Q) (ε : ℝ) : Continuous (envelope V ε) := by
  exact h.hess_cont.max (continuous_const.mul
    (((h.smooth.continuous.comp (continuous_fst.add (continuous_const.smul continuous_snd))).sub
      (h.smooth.continuous.comp continuous_fst)).sub (continuous_const.mul h.lin_cont)))

theorem Law.envelope_limit (h : Law V Q) (z : E × E) :
    Tendsto (fun ε => envelope V ε z) (𝓝[>] 0) (𝓝 (hess V z)) := by
  have hl : Tendsto (fun t : ℝ => hess V (z.1 + t • z.2,z.2)) (𝓝 0) (𝓝 (hess V z)) := by
    have hc : Continuous (fun t : ℝ => hess V (z.1 + t • z.2,z.2)) :=
      h.hess_cont.comp (by fun_prop)
    simpa using hc.tendsto 0
  have hr : Tendsto (fun ε => rem V ε z) (𝓝[>] 0) (𝓝 (hess V z)) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    obtain ⟨r,hr,hh⟩ := Metric.tendsto_nhds_nhds.mp hl δ hd
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hr)] with ε he hu
    obtain ⟨t,ht,heq⟩ := h.rem_eq (show 0 < ε from he) z
    rw [heq]
    exact hh (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1];exact ht.2.trans hu)
  simpa [envelope] using (tendsto_const_nhds (x := hess V z)).max hr

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.rem_eq, ``Potential.Law.envelope_le, ``Potential.Law.envelope_cont, ``Potential.Law.envelope_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
