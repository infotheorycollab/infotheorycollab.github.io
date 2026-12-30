import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ShiftTest
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SmallNoise
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.LowerKL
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
variable [V.IsAddHaarMeasure] {F : E → ℝ} {B : ℝ}

def observe (Q : Measure E) (F : E → ℝ) (a : E) := ∫ u, F (u+a) ∂Q

theorem observe_bound (Q : Measure E) [IsProbabilityMeasure Q] (hb : ∀ z, |F z| ≤ B) (a : E) :
    ‖observe Q F a‖ ≤ B := by
  simpa [observe] using norm_integral_le_of_norm_le (μ := Q) (f := fun u => F (u+a))
    (integrable_const B) (Eventually.of_forall fun u => hb (u+a))

theorem observe_int (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hm : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    Integrable (observe Q F) P ∧
    (∫ z, F z ∂(signal P Q 1).snd) = ∫ w, observe Q F w ∂P := by
  have hi : Integrable (fun x : E × E => F (x.1+x.2)) (Q.prod P) :=
    (integrable_const B).mono' (hm.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun x => hb _)
  refine ⟨hi.integral_prod_right,?_⟩
  have ht : Integrable F (signal P Q 1).snd :=
    (integrable_const B).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  rw [(output_average P Q hm ht).2]
  simpa [avg,observe] using (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)

theorem output_tests (ha : Q ≪ V) (W : ℕ → Measure E) [∀ n, IsProbabilityMeasure (W n)]
    (hs : ∀ n, Integrable (fun z => ‖z‖^2) (W n))
    (ht : Tendsto (fun n => ∫ z, ‖z‖^2 ∂W n) atTop (𝓝 0))
    (hm : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    Tendsto (fun n => ∫ z, F z ∂(signal (W n) Q 1).snd) atTop (𝓝 (∫ z, F z ∂Q)) := by
  have hc : ContinuousAt (observe Q F) 0 := by
    change Tendsto (fun a => ∫ z, F (z+a) ∂Q) (𝓝 0) (𝓝 (∫ z, F (z+0) ∂Q))
    simpa using shift_test ha hm hb
  have he (n : ℕ) := observe_int (W n) Q hm hb
  simp_rw [fun n => (he n).2]
  simpa [observe] using small_average W hc (observe_bound Q hb) (fun n => (he n).1) hs ht

theorem noise_lower (ha : Q ≪ V) (W : ℕ → Measure E) [∀ n, IsProbabilityMeasure (W n)]
    (hs : ∀ n, Integrable (fun z => ‖z‖^2) (W n))
    (ht : Tendsto (fun n => ∫ z, ‖z‖^2 ∂W n) atTop (𝓝 0)) (hd : klDiv Q P ≠ ∞) :
    klDiv Q P ≤ liminf (fun n => klDiv (signal (W n) Q 1).snd P) atTop :=
  lower_kl _ hd (fun _ hm _ hb => output_tests ha W hs ht hm hb)

end Ent

open Lean in
run_cmd do
  for n in #[``Ent.observe_bound, ``Ent.observe_int, ``Ent.output_tests, ``Ent.noise_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
