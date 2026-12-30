import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeOrder

/-! Exact primitive-recursive strict comparison for rational codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalCodeLT (p : ℕ × ℕ) : Prop := ¬rationalCodeLE (p.2,p.1)

instance : DecidablePred rationalCodeLT := fun p => by
  unfold rationalCodeLT
  infer_instance

theorem rationalCodeLT_primrec : PrimrecPred rationalCodeLT := by
  exact (rationalCodeLE_primrec.comp (Primrec.snd.pair Primrec.fst)).not

theorem rationalCodeLT_correct (p : ℕ × ℕ) :
    rationalCodeLT p ↔ decodeBudgetRational p.1 < decodeBudgetRational p.2 := by
  simp only [rationalCodeLT, rationalCodeLE_correct, Prod.fst, Prod.snd, not_le]

run_cmd do
  for declaration in #[``rationalCodeLT_primrec, ``rationalCodeLT_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
