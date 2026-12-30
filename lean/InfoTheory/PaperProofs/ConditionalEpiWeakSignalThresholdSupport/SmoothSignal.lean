import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EnvelopeCost
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreFisher
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.UniformSignal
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

open Weak
variable {P : Measure E} [IsProbabilityMeasure P] {A C : E →L[ℝ] E}

theorem Law.signal_bound (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) (hc : Moments (center P) C)
    {ε : ℝ} (he : 0 < ε) :
    pairInfo (signal P Q ε) ≤ ENNReal.ofReal (ε^2 / 2 *
      LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)) := by
  have hp := center_second P hi
  refine (restore_signal P ε Q).trans ((h.upper ha hp he).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  refine (integral_mono (h.envelope_int ha hp he) ((quad_int A hp).comp_snd Q)
    (h.envelope_le ha he)).trans ?_
  rw [integral_fun_snd,probReal_univ,one_smul]
  exact (hc A).le

theorem Law.signal_limit (h : Law V Q) (ha : Upper V A)
    (hi : Integrable (fun w => ‖w‖^2) P) (hc : Moments (center P) C) :
    Tendsto (scaled P Q) (𝓝[>] 0) (𝓝 (CR.fisher Q C)) ∧
    CR.fisher Q C = ENNReal.ofReal (∫ x, ⟪C (gradV V x),gradV V x⟫ ∂Q) := by
  have hp := center_second P hi
  have ht := h.expected_limit ha hp
  rw [h.hess_mean ha hp hc] at ht
  have hl := universal_lower P Q hi hc
  have hu : limsup (scaled P Q) (𝓝[>] 0) ≤
      ENNReal.ofReal (∫ x, ⟪C (gradV V x),gradV V x⟫ ∂Q) := by
    refine le_trans (limsup_le_limsup ?_) ((ENNReal.continuous_ofReal.tendsto _).comp ht).limsup_eq.le
    filter_upwards [self_mem_nhdsWithin] with ε he
    have he' : 0 < ε := he
    have hh := (restore_signal P ε Q).trans (h.upper ha hp he')
    refine (mul_le_mul_right hh (ENNReal.ofReal (2 / ε^2))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp)
  have hf := h.fisher_le_test ha C
  exact ⟨tendsto_of_le_liminf_of_limsup_le hl (hu.trans hf),
    le_antisymm (hl.trans (le_trans liminf_le_limsup hu)) hf⟩

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.Law.signal_bound, ``Potential.Law.signal_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
