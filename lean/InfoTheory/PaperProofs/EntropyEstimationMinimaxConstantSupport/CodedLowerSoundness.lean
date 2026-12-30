import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLowerAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedObjectiveLower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableRationalLower

/-! Every accepted coded lower candidate is sound for its named budget. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem coded_lower_acceptance_sound {A : ℝ} (hA : 0 ≤ A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m)
    (cs : List ℕ) (l u R N n k m : ℕ)
    (haccept : lowerCandidateAccept name (cs,(l,(u,(R,(N,(n,(k,m))))))) = true) :
    (decodeBudgetRational (codedObjectiveLower (cs,(l,(u,N)))) : ℝ) ≤ entropyApproximationConstant A := by
  obtain ⟨hl,hlu,hR,hN,hk,hb0,hb2⟩ := (lowerCandidateAccept_correct name cs l u R N n k m).mp haccept
  rw [decode_codedObjectiveLower]
  apply executable_rational_lower_certificate hA hl hlu.le hR _ hN n k (by omega)
  · exact_mod_cast hb0.le
  · have hb2r : (executableBudgetUpper (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational R) (cs.map decodeBudgetRational) N n k 2 : ℝ) <
        4*(rationalBudgetLower name m : ℝ) := by exact_mod_cast hb2
    have hlow := rationalBudgetLower_le name hfast m
    linarith

run_cmd do
  for declaration in #[``coded_lower_acceptance_sound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
