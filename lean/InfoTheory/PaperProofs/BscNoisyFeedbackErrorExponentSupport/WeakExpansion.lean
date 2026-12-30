import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WeakConverse
import Mathlib.Analysis.Asymptotics.Lemmas

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology Asymptotics

/-- Expansion in Corollary 1. The estimate actually holds on both
sides of zero. -/
theorem weak_fourth_order (a : ℝ) :
    (fun r : ℝ => weakExcess a r - (a^2*r^2/8 + a^2*(2+a)^2*r^4/32))
      =O[𝓝 0] (fun r : ℝ => r^6) := by
  let D := fun r : ℝ => 1-(r+a*r/2)^2
  let H := fun r => (a^2*(2+a)^4/128) / D r
  have hd : ContinuousAt D 0 := by unfold D; fun_prop
  have hne : D 0 ≠ 0 := by simp [D]
  have hh : ContinuousAt H 0 := continuousAt_const.div hd hne
  have ho := (hh.tendsto.isBigO_one ℝ).mul (isBigO_refl (fun r : ℝ => r^6) (𝓝 0))
  have he : (fun r : ℝ => weakExcess a r - (a^2*r^2/8 + a^2*(2+a)^2*r^4/32))
      =ᶠ[𝓝 0] (fun r => H r * r^6) := by
    filter_upwards [hd.eventually_ne hne] with r hr
    change (a^2*r^2/8) / D r - _ = (a^2*(2+a)^4/128) / D r * r^6
    field_simp
    unfold D
    ring
  exact (he.isBigO.trans (by simpa using ho : (fun r => H r*r^6) =O[𝓝 0] (fun r : ℝ => r^6)))

theorem fourth_coefficient_ratio {a : ℝ} (ha : 0 < a ∧ a < 1) :
    (a^2*(2+a)^2/32)/(a^2*(4+3*a^2)/64) = (8+8*a+2*a^2)/(4+3*a^2) ∧
    2 < (8+8*a+2*a^2)/(4+3*a^2) := by
  obtain ⟨h₀,h₁⟩ := ha
  have hd : 0 < 4+3*a^2 := by positivity
  constructor
  · field_simp
    ring
  · rw [lt_div_iff₀ hd]
    nlinarith

open Lean Elab Command in
run_cmd do
  for result in #[``weak_fourth_order, ``fourth_coefficient_ratio] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
