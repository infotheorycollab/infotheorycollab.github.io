import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Absolute value of a signed rational code is primitive recursive. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def absRationalCode (n : ℕ) : ℕ := Nat.pair 0 (Nat.unpair n).2

theorem absRationalCode_primrec : Primrec absRationalCode :=
  Primrec₂.natPair.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)

theorem decode_absRationalCode (n : ℕ) :
    decodeBudgetRational (absRationalCode n) = |decodeBudgetRational n| := by
  rcases e1 : Nat.unpair n with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  have h : (0 : ℚ) ≤ (a : ℚ)/((b : ℚ)+1) := by positivity
  simp only [absRationalCode, decodeBudgetRational, e1, e2, Nat.unpair_pair,
    Nat.zero_mod, if_true]
  split <;> simp_all [abs_of_nonneg h, abs_of_nonpos (neg_nonpos.mpr h)]

run_cmd do
  for declaration in #[``absRationalCode_primrec, ``decode_absRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
