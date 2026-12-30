import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeakScore
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.L2Space
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

open scoped ContDiff
open CR
variable [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {b F : E → E}

theorem dense_l2_tests (hb : MemLp b 2 Q) {ε : ℝ} (he : 0 < ε) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∫ x, ‖b x - F x‖^2 ∂Q) ≤ ε^2 := by
  obtain ⟨G,hc,hg,hd⟩ := MemLp.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hb he
  have hf := hb.sub (hg.continuous.memLp_of_hasCompactSupport hc)
  refine ⟨G,hg,hc,?_⟩
  have hn : ‖hf.toLp (b-G)‖ ≤ ε := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal he.le)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  rfl

theorem dense_tests (h : Score Q b) {ε : ℝ} (he : 0 < ε) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∫ x, ‖b x - F x‖^2 ∂Q) ≤ ε^2 :=
  dense_l2_tests
    ((memLp_two_iff_integrable_sq_norm h.measurable.aestronglyMeasurable).mpr h.finite) he

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.dense_l2_tests, ``Reverse.dense_tests] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
