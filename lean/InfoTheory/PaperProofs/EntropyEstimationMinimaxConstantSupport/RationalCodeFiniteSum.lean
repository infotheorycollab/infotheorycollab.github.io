import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAddition
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Finite sums of rational codes are primitive recursive and exact. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def natRationalCode (n : ℕ) : ℕ := Nat.pair 0 (Nat.pair n 0)

theorem natRationalCode_primrec : Primrec natRationalCode :=
  Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec₂.natPair.comp Primrec.id (Primrec.const 0))

theorem decode_natRationalCode (n : ℕ) :
    decodeBudgetRational (natRationalCode n) = (n : ℚ) := by
  simp [natRationalCode, decodeBudgetRational, Nat.unpair_pair]

def sumRationalCodes (l : List ℕ) : ℕ :=
  l.foldl (fun acc code => addRationalCode (acc,code)) (Nat.pair 0 (Nat.pair 0 0))

theorem sumRationalCodes_primrec : Primrec sumRationalCodes := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => addRationalCode p) :=
    (addRationalCode_primrec.comp Primrec.snd).to₂
  exact Primrec.list_foldl Primrec.id (Primrec.const (Nat.pair 0 (Nat.pair 0 0))) hstep

private theorem decode_fold_sum (l : List ℕ) (acc : ℕ) :
    decodeBudgetRational (l.foldl (fun a c => addRationalCode (a,c)) acc) =
      decodeBudgetRational acc + (l.map decodeBudgetRational).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp [ih, decode_addRationalCode, add_assoc]

theorem decode_sumRationalCodes (l : List ℕ) :
    decodeBudgetRational (sumRationalCodes l) = (l.map decodeBudgetRational).sum := by
  rw [sumRationalCodes, decode_fold_sum]
  simp [decodeBudgetRational, Nat.unpair_pair]

run_cmd do
  for declaration in #[``natRationalCode_primrec, ``decode_natRationalCode,
      ``sumRationalCodes_primrec, ``decode_sumRationalCodes] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
