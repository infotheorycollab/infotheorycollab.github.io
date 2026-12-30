import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SignalConvolution
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ExplicitCutoff
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.SignalRate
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

theorem real_lower_of_scaled {W Z : Measure E} [IsProbabilityMeasure W] [IsProbabilityMeasure Z]
    (hz : finiteLaw Z) (hw : Integrable (fun x => ‖x‖^2) W) {t L : ℝ}
    (h : ENNReal.ofReal L ≤ scaled W Z t) : L ≤ (scaled W Z t).toReal := by
  have ht : scaled W Z t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (noise_identity hz.1 hz.2 hw t).2.1
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mp h

/-- Quantitative gap with the finite weak-signal bounds for the two
outer laws supplied explicitly. -/
theorem effective_gap {W : Measure E} [IsProbabilityMeasure W]
    (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : Integrable (fun x => ‖x‖^2) W)
    {t p τ a b A B D F : ℝ} (ht : 0 < t) (hτ : 0 ≤ τ)
    (htτ : τ/(finrank ℝ E : ℝ)*t^2 ≤ 1)
    (h : pairInfo (signal W Q t) ≤ ENNReal.ofReal (t^2*τ/2))
    (hx : ENNReal.ofReal (a-A*t^(p-2)-B*t) ≤ scaled W Q t)
    (hy : ENNReal.ofReal (b-D*t^(p-2)-F*t) ≤ scaled W P t) :
    power Q * power P * ((a+b) / finrank ℝ E) - power W * power (Q ∗ P) -
      power Q * power P / finrank ℝ E * ((A+D)*t^(p-2)+(B+F)*t) -
      2*τ/(finrank ℝ E : ℝ)*(power W * power (Q ∗ P))*t^2 ≤ commonGap Q P W t := by
  have hN := (convolved_power_upper hq hp hw h hτ).trans
    (mul_le_mul_of_nonneg_left (exp_linear (by positivity) htτ) (power_pos _).le)
  have hX := real_lower_of_scaled hq hw hx
  have hY := real_lower_of_scaled hp hw hy
  have hJ := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add hX hY) (by positivity : 0 ≤ (finrank ℝ E : ℝ)))
    (mul_nonneg (power_pos Q).le (power_pos P).le)
  have hW := mul_le_mul_of_nonneg_left hN (power_pos W).le
  refine le_trans ?_ (common_lower hq hp hw ht)
  have hh := sub_le_sub hJ hW
  convert hh using 1 <;> ring

theorem positive_cutoff {W : Measure E} [IsProbabilityMeasure W]
    (hq : finiteLaw Q) (hp : finiteLaw P)
    (hw : Integrable (fun x => ‖x‖^2) W)
    {p τ a b A B D F : ℝ} (hτ : 0 < τ) (hA : 0 < A+D) (hB : 0 < B+F) (hp₀ : 2 < p)
    (h : ∀ t > 0, pairInfo (signal W Q t) ≤ ENNReal.ofReal (t^2*τ/2))
    (hx : ∀ t > 0, ENNReal.ofReal (a-A*t^(p-2)-B*t) ≤ scaled W Q t)
    (hy : ∀ t > 0, ENNReal.ofReal (b-D*t^(p-2)-F*t) ≤ scaled W P t) :
    let δ := power Q * power P * ((a+b) / finrank ℝ E) - power W * power (Q ∗ P)
    let t₀ := cutoff (finrank ℝ E) τ (power Q * power P) (power W * power (Q ∗ P)) (A+D) (B+F) p δ
    0 < δ → 0 < t₀ ∧ ∀ t > 0, t ≤ t₀ → δ/4 ≤ commonGap Q P W t := by
  dsimp only
  intro hd
  have hn : (0:ℝ) < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hc := cutoff_bounds hn hτ (mul_pos (power_pos Q) (power_pos P))
    (mul_pos (power_pos W) (power_pos (Q ∗ P))) hA hB hp₀ hd
  refine ⟨hc.1,fun t ht hl => ?_⟩
  obtain ⟨h₁,h₂⟩ := hc.2 t ht hl
  exact h₂.trans (effective_gap hq hp hw ht hτ.le h₁ (h t ht) (hx t ht) (hy t ht))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.real_lower_of_scaled, ``Reverse.effective_gap, ``Reverse.positive_cutoff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
