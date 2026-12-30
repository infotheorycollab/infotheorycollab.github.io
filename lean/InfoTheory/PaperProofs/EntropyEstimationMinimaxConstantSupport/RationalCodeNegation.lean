import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Primitive-recursive sign change for the redundant rational code. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def negateRationalCode (n : ℕ) : ℕ :=
  Nat.pair (Nat.unpair n).1.succ (Nat.unpair n).2

theorem negateRationalCode_primrec : Primrec negateRationalCode := by
  unfold negateRationalCode
  exact Primrec₂.pair.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    (Primrec.snd.comp Primrec.unpair)

theorem decode_negateRationalCode (n : ℕ) :
    decodeBudgetRational (negateRationalCode n) = -decodeBudgetRational n := by
  unfold negateRationalCode decodeBudgetRational
  simp only [Nat.unpair_pair]
  split <;> split <;> simp_all <;> omega

run_cmd do
  for declaration in #[``negateRationalCode, ``negateRationalCode_primrec,
      ``decode_negateRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
