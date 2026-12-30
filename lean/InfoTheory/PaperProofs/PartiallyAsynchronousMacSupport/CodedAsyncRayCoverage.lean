import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedAsyncRayTolerance
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalChannelCoverage

/-! The coded asynchronous-ray solver covers all rational normalized channel tables. -/

open InfoTheory
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Encode the transition table, then use the same primitive-recursive solver
    for any positive rational weights and tolerance given by their codes. -/
theorem codedAsyncRaySolve_rational_correct {k₁ k₂ kY : ℕ} [NeZero k₁] [NeZero k₂] [NeZero kY]
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY))
    (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (hp : ∀ x y, (p x y : ℝ) = W.trans x y)
    {w₁ w₂ tol : ℕ} (h₁ : 0 < (decodeBudgetRational w₁ : ℝ))
    (h₂ : 0 < (decodeBudgetRational w₂ : ℝ)) (htol : 0 < (decodeBudgetRational tol : ℝ)) :
    let result := codedAsyncRaySolve (encodeCodedAsyncRayInput (rationalTransitionWeights p) w₁ w₂) tol
    let c := cAsyncRay W (decodeBudgetRational w₁) (decodeBudgetRational w₂)
    (decodeBudgetRational result.1 : ℝ) ≤ c ∧ c ≤ (decodeBudgetRational result.2 : ℝ) ∧
      (decodeBudgetRational result.2 : ℝ) - (decodeBudgetRational result.1 : ℝ) <
        (decodeBudgetRational tol : ℝ) := by
  have h := codedAsyncRaySolve_correct (rationalTransitionWeights p)
    (rationalTransitionWeights_pos W p hp) h₁ h₂ htol
  rwa [macOfWeights_rationalTransitionWeights_eq W p hp] at h

open Lean in
run_cmd do
  let decl := ``codedAsyncRaySolve_rational_correct
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
