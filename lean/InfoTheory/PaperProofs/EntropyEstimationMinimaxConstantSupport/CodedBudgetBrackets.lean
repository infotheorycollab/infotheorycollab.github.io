import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAddition
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.DyadicRationalCode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetUpper
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetLower

/-! The upper and lower terms of a fast budget name have computable raw codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def codedBudgetUpper (name : ℕ → ℕ) (m : ℕ) : ℕ :=
  addRationalCode (name m, dyadicRationalCode m)

def codedBudgetLower (name : ℕ → ℕ) (m : ℕ) : ℕ :=
  addRationalCode (name m, negateRationalCode (dyadicRationalCode m))

theorem codedBudgetUpper_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (codedBudgetUpper name) := by
  exact addRationalCode_primrec.to_comp.comp
    (hname.pair dyadicRationalCode_primrec.to_comp)

theorem codedBudgetLower_computable {name : ℕ → ℕ} (hname : Computable name) :
    Computable (codedBudgetLower name) := by
  exact addRationalCode_primrec.to_comp.comp
    (hname.pair (negateRationalCode_primrec.to_comp.comp dyadicRationalCode_primrec.to_comp))

theorem decode_codedBudgetUpper (name : ℕ → ℕ) (m : ℕ) :
    decodeBudgetRational (codedBudgetUpper name m) = rationalBudgetUpper name m := by
  simp [codedBudgetUpper, rationalBudgetUpper, decode_addRationalCode, decode_dyadicRationalCode]

theorem decode_codedBudgetLower (name : ℕ → ℕ) (m : ℕ) :
    decodeBudgetRational (codedBudgetLower name m) = rationalBudgetLower name m := by
  simp [codedBudgetLower, rationalBudgetLower, decode_addRationalCode,
    decode_negateRationalCode, decode_dyadicRationalCode, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedBudgetUpper_computable, ``codedBudgetLower_computable,
      ``decode_codedBudgetUpper, ``decode_codedBudgetLower] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
