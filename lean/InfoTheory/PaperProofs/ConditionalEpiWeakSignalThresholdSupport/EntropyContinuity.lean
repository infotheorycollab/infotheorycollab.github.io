import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseIdentity
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SmallMoment
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SmallTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped RealInnerProductSpace
namespace Ent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

open Weak

theorem real_lower {a : ℝ≥0∞} {u : ℕ → ℝ≥0∞} (h : a ≤ liminf u atTop)
    (hf : ∀ n, u n ≠ ∞) {b : ℝ} (hb : b < a.toReal) :
    ∀ᶠ n in atTop, b < (u n).toReal := by
  by_cases h0 : 0 ≤ b
  · have hl : ENNReal.ofReal b < a := by
      by_contra! hn
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      rw [ENNReal.toReal_ofReal h0] at hh
      exact hb.not_ge hh
    filter_upwards [eventually_lt_of_lt_liminf (hl.trans_le h)] with n hn
    by_contra! he
    have hh := ENNReal.ofReal_le_ofReal he
    rw [ENNReal.ofReal_toReal (hf n)] at hh
    exact hn.not_ge hh
  exact Eventually.of_forall fun _ => (lt_of_not_ge h0).trans_le ENNReal.toReal_nonneg

theorem entropy_continuous (h : Regular volume Q) (hq : Integrable (fun x => ‖x‖^2) Q)
    (W : ℕ → Measure E) [∀ n, IsProbabilityMeasure (W n)]
    (hs : ∀ n, Integrable (fun z => ‖z‖^2) (W n))
    (ht : Tendsto (fun n => ∫ z, ‖z‖^2 ∂W n) atTop (𝓝 0)) :
    Tendsto (fun n => diffEntropy volume (signal (W n) Q 1).snd)
      atTop (𝓝 (diffEntropy volume Q)) := by
  obtain ⟨G,c,hG,hr⟩ := reference_exists E
  have hq' := entropy_cost hr h hq
  have hi n := (output_moment hq (hs n) 1).1
  have hw n := noise_identity h hq (hs n) 1
  have hk n := entropy_cost hr (hw n).1 (hi n)
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (hw n).2.2.2,fun b hb => ?_⟩
  let δ := (b - diffEntropy volume Q)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hl := real_lower (noise_lower h.1 W hs ht hq'.1) (fun n => (hk n).1)
    (sub_lt_self _ hd)
  filter_upwards [hl,noise_moment hq W hs ht δ hd] with n hn hm
  rw [hq'.2,(hk n).2] at hn
  unfold cost at hn
  rw [integral_add (integrable_const _) hq, integral_add (integrable_const _) (hi n)] at hn
  simp only [integral_const,probReal_univ,one_smul] at hn
  unfold δ at hn hm
  linarith

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.real_lower, ``Ent.entropy_continuous] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
