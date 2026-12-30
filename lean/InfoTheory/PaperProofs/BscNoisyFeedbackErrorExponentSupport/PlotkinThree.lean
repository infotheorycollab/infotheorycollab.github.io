import Mathlib.Tactic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

/-- The exact three-message Plotkin bound for arbitrary independent echo
input means, not merely deterministic signs. -/
theorem three_message_disagreement_bound {x y z : ℝ}
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) (hz : -1 ≤ z ∧ z ≤ 1) :
    ((1-x*y)/2 + (1-x*z)/2 + (1-y*z)/2)/3 ≤ 2/3 := by
  have hp : 0 ≤ (1+x)*(1+y)*(1+z) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hm : 0 ≤ (1-x)*(1-y)*(1-z) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  nlinarith [hp,hm]

/-- The sharp constant is attained by two identical inputs and one opposite. -/
theorem three_message_disagreement_sharp :
    ((1-(1:ℝ)*1)/2 + (1-1*(-1))/2 + (1-1*(-1))/2)/3 = 2/3 := by norm_num

open Lean Elab Command in
run_cmd do
  for result in #[``three_message_disagreement_bound, ``three_message_disagreement_sharp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
