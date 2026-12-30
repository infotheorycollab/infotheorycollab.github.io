import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeOrder
import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic

/-! Primitive-recursive selection of the larger or smaller coded rational. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def maxRationalCode (p : ℕ × ℕ) : ℕ := if rationalCodeLE p then p.2 else p.1

def minRationalCode (p : ℕ × ℕ) : ℕ := if rationalCodeLE p then p.1 else p.2

theorem maxRationalCode_primrec : Primrec maxRationalCode :=
  Primrec.ite rationalCodeLE_primrec Primrec.snd Primrec.fst

theorem minRationalCode_primrec : Primrec minRationalCode :=
  Primrec.ite rationalCodeLE_primrec Primrec.fst Primrec.snd

theorem decode_maxRationalCode (p : ℕ × ℕ) :
    decodeBudgetRational (maxRationalCode p) =
      max (decodeBudgetRational p.1) (decodeBudgetRational p.2) := by
  by_cases h : rationalCodeLE p
  · simp [maxRationalCode, h, max_eq_right ((rationalCodeLE_correct p).mp h)]
  · have h' : decodeBudgetRational p.2 ≤ decodeBudgetRational p.1 :=
      le_of_not_ge (fun hh => h ((rationalCodeLE_correct p).mpr hh))
    simp [maxRationalCode, h, max_eq_left h']

theorem decode_minRationalCode (p : ℕ × ℕ) :
    decodeBudgetRational (minRationalCode p) =
      min (decodeBudgetRational p.1) (decodeBudgetRational p.2) := by
  by_cases h : rationalCodeLE p
  · simp [minRationalCode, h, min_eq_left ((rationalCodeLE_correct p).mp h)]
  · have h' : decodeBudgetRational p.2 ≤ decodeBudgetRational p.1 :=
      le_of_not_ge (fun hh => h ((rationalCodeLE_correct p).mpr hh))
    simp [minRationalCode, h, min_eq_right h']

run_cmd do
  for declaration in #[``maxRationalCode_primrec, ``minRationalCode_primrec,
      ``decode_maxRationalCode, ``decode_minRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
