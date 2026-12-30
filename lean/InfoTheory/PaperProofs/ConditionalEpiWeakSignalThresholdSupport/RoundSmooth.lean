import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundEnergy
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ScoreFisher
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.NoiseDensity
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.FisherConvolution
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

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent

open Potential
variable {m c : ℝ}

theorem round_smooth (P : Measure E) [IsProbabilityMeasure P]
    (hm : 0 < m) (h : Law (gaussV (roundOp m) c) Q) :
    ∃ V : E → ℝ, Law V (P ∗ Q) ∧ Upper V (roundOp m) := by
  let f := Potential.conv P (dens (gaussV (roundOp m) c))
  have hb : ∀ x : E, m * ‖x‖^2 ≤ quad (roundOp m) x := fun x => (round_quad m x).ge
  have ha : Admissible (roundOp m) f := gaussian_conv c P hm hb (round_symm m)
  have hd := from_density ha (fun x => by rw [round_quad];positivity)
  refine ⟨fun x => -log (f x),⟨hd.1,?_⟩,hd.2⟩
  have he : dens (fun x => -log (f x)) = f := by ext x; simp [dens,exp_log (ha.2.1 x)]
  rw [he,Measure.conv_comm,← snd_one]
  exact Rare.noisy_density (gauss_bounded c hm hb (round_symm m)).1
    (fun _ => (exp_pos _).le) h.density P

theorem round_classical (hq : finiteLaw Q) {G : Measure E} [IsProbabilityMeasure G]
    (hm : 0 < m) (h : Law (gaussV (roundOp m) c) G) {a : ℝ} (ha : 0 ≤ a)
    (hx : CR.fisher Q (ContinuousLinearMap.id ℝ E) ≤ ENNReal.ofReal a) :
    finiteLaw (Q ∗ G) ∧ ∃ V : E → ℝ, Law V (Q ∗ G) ∧
      Integrable (fun x => ‖gradV V x‖^2) (Q ∗ G) ∧ (∫ x, ‖gradV V x‖^2 ∂(Q ∗ G)) ≤ a := by
  obtain ⟨V,hv,hu⟩ := round_smooth Q hm h
  have hi := (round_energy hm h).1
  have he := (hv.fisher_le_test hu (ContinuousLinearMap.id ℝ E)).trans (conv_upper Q G ha hx)
  simp only [ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq] at he
  refine ⟨?_,V,hv,(hv.score hu).finite,(ENNReal.ofReal_le_ofReal_iff ha).mp he⟩
  rw [← snd_one]
  exact ⟨(noise_identity hq.1 hq.2 hi 1).1,(output_moment hq.2 hi 1).1⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.round_smooth, ``Reverse.round_classical] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
