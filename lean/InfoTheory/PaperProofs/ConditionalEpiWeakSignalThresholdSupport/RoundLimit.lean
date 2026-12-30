import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundEnergy
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EntropyContinuity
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

theorem power_conv_le (hq : finiteLaw Q) (hp : Integrable (fun w => ‖w‖^2) P) :
    power Q ≤ power (Q ∗ P) := by
  rw [← snd_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (noise_identity hq.1 hq.2 hp 1).2.2.2 (by positivity))) (by positivity)

theorem power_double (hq : finiteLaw Q) (hp : finiteLaw P)
    {G : Measure E} [IsProbabilityMeasure G] (hg : Integrable (fun w => ‖w‖^2) G) :
    power (Q ∗ P) ≤ power ((Q ∗ G) ∗ (P ∗ G)) := by
  have hs : finiteLaw ((Q ∗ P) ∗ G) := by
    rw [← snd_one]
    have hf := hq.conv hp
    exact ⟨(noise_identity hf.1 hf.2 hg 1).1,(output_moment hf.2 hg 1).1⟩
  have he : (Q ∗ G) ∗ (P ∗ G) = ((Q ∗ P) ∗ G) ∗ G := by
    rw [← Measure.conv_assoc,Measure.conv_assoc Q G P,Measure.conv_comm G P,
      ← Measure.conv_assoc]
  rw [he]
  exact (power_conv_le (hq.conv hp) hg).trans (power_conv_le hs hg)

theorem power_limit (hq : finiteLaw Q)
    (G : ℕ → Measure E) [∀ i, IsProbabilityMeasure (G i)] {c : ℕ → ℝ}
    (h : ∀ n : ℕ, Law (gaussV (roundOp (n+1 : ℝ)) (c n)) (G n)) :
    Tendsto (fun n => power (Q ∗ G n)) atTop (𝓝 (power Q)) := by
  have hh := fun n : ℕ => round_energy (by positivity) (h n)
  have ht : Tendsto (fun n => ∫ x, ‖x‖^2 ∂G n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => (hh n).2) ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
  have he := entropy_continuous hq.1 hq.2 G (fun n => (hh n).1) ht
  simp only [snd_one] at he
  exact ((he.const_mul _).rexp).const_mul _

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.power_conv_le, ``Reverse.power_double, ``Reverse.power_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
