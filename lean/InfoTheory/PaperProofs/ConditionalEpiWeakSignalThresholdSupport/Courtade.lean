import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundSmooth
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundLimit
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Rescale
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

/-- Courtade (2018), Theorem 4, equation (11), restricted to positive
C² densities written exp(-V). The Fisher integral uses the ordinary gradient
of V and the powers are defined using natural logarithms. -/
def courtade (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ∀ (X Y : Measure E) [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (U V : E → ℝ), finiteLaw X → finiteLaw Y → Law U X → Law V Y →
    Integrable (fun x => ‖gradV U x‖^2) X → Integrable (fun y => ‖gradV V y‖^2) Y →
    power (X ∗ Y) ≤ power X * power Y *
      (((∫ x, ‖gradV U x‖^2 ∂X) + (∫ y, ‖gradV V y‖^2 ∂Y)) / finrank ℝ E)

theorem extend_scalar (hc : courtade E) : isotropic E := by
  intro X Y hX hY hx hy a b ha hb hu hv
  choose G d hg hd using fun n : ℕ => round_exists E (by positivity : 0 < (n:ℝ)+1)
  letI : ∀ n, IsProbabilityMeasure (G n) := hg
  have ht := ((power_limit hx G hd).mul (power_limit hy G hd)).mul_const
    ((a+b) / finrank ℝ E)
  refine ge_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hm : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨hf,U,h₁,hi,hu'⟩ := round_classical hx hm (hd n) ha hu
  obtain ⟨hf',V,h₂,hj,hv'⟩ := round_classical hy hm (hd n) hb hv
  refine (power_double hx hy (round_energy hm (hd n)).1).trans
    ((hc _ _ U V hf hf' h₁ h₂ hi hj).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hu' hv') (by positivity))
    (mul_nonneg (power_pos _).le (power_pos _).le)

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.extend_scalar] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
