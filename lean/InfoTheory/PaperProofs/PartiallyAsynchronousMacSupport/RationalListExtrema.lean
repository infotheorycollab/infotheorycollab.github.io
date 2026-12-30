import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeExtrema
import Mathlib.Computability.Primrec.List

/-! Finite coded extrema with an explicit seed, for nonempty grid objectives. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational decode_maxRationalCode decode_minRationalCode maxRationalCode
    maxRationalCode_primrec minRationalCode minRationalCode_primrec)

def maxRationalCodeList (input : ℕ × List ℕ) : ℕ :=
  input.2.foldl (fun acc x => maxRationalCode (acc, x)) input.1

def minRationalCodeList (input : ℕ × List ℕ) : ℕ :=
  input.2.foldl (fun acc x => minRationalCode (acc, x)) input.1

theorem maxRationalCodeList_primrec : Primrec maxRationalCodeList := by
  have hstep : Primrec₂ (fun (_ : ℕ × List ℕ) (p : ℕ × ℕ) => maxRationalCode p) :=
    (maxRationalCode_primrec.comp Primrec.snd).to₂
  exact Primrec.list_foldl Primrec.snd Primrec.fst hstep

theorem minRationalCodeList_primrec : Primrec minRationalCodeList := by
  have hstep : Primrec₂ (fun (_ : ℕ × List ℕ) (p : ℕ × ℕ) => minRationalCode p) :=
    (minRationalCode_primrec.comp Primrec.snd).to₂
  exact Primrec.list_foldl Primrec.snd Primrec.fst hstep

theorem decode_maxRationalCodeList (seed : ℕ) (values : List ℕ) :
    decodeBudgetRational (maxRationalCodeList (seed, values)) =
      (values.map decodeBudgetRational).foldl max (decodeBudgetRational seed) := by
  induction values generalizing seed with
  | nil => rfl
  | cons x values ih =>
    change decodeBudgetRational (maxRationalCodeList (maxRationalCode (seed, x), values)) =
      (values.map decodeBudgetRational).foldl max (max (decodeBudgetRational seed) (decodeBudgetRational x))
    rw [ih, decode_maxRationalCode]

theorem decode_minRationalCodeList (seed : ℕ) (values : List ℕ) :
    decodeBudgetRational (minRationalCodeList (seed, values)) =
      (values.map decodeBudgetRational).foldl min (decodeBudgetRational seed) := by
  induction values generalizing seed with
  | nil => rfl
  | cons x values ih =>
    change decodeBudgetRational (minRationalCodeList (minRationalCode (seed, x), values)) =
      (values.map decodeBudgetRational).foldl min (min (decodeBudgetRational seed) (decodeBudgetRational x))
    rw [ih, decode_minRationalCode]

run_cmd do
  for decl in #[``maxRationalCodeList_primrec, ``minRationalCodeList_primrec,
      ``decode_maxRationalCodeList, ``decode_minRationalCodeList] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
