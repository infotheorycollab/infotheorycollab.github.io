import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeStrictOrder
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Finite conjunctions of strict rational-code comparisons. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def allRationalCodeLT (l : List (ℕ × ℕ)) : Bool :=
  l.all (fun p => decide (rationalCodeLT p))

theorem allRationalCodeLT_primrec : Primrec allRationalCodeLT := by
  have hp : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : ℕ × ℕ) => decide (rationalCodeLT p)) :=
    (rationalCodeLT_primrec.decide.comp Primrec.snd).to₂
  exact Primrec.list_all Primrec.id hp

theorem allRationalCodeLT_correct (l : List (ℕ × ℕ)) :
    allRationalCodeLT l = true ↔
      ∀ p ∈ l, decodeBudgetRational p.1 < decodeBudgetRational p.2 := by
  simp [allRationalCodeLT, rationalCodeLT_correct]

theorem allRationalCodeLT_computablePred {α : Type*} [Primcodable α]
    {checks : α → List (ℕ × ℕ)} (hchecks : Computable checks) :
    ComputablePred (fun x => ∀ p ∈ checks x,
      decodeBudgetRational p.1 < decodeBudgetRational p.2) := by
  have hbool : ComputablePred (fun x => allRationalCodeLT (checks x) = true) := by
    apply Computable.computablePred
    simpa using allRationalCodeLT_primrec.to_comp.comp hchecks
  exact hbool.of_eq (fun x => allRationalCodeLT_correct (checks x))

run_cmd do
  for declaration in #[``allRationalCodeLT_primrec, ``allRationalCodeLT_correct,
      ``allRationalCodeLT_computablePred] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
