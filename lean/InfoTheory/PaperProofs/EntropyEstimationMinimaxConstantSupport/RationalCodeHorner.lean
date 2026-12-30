import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic

/-! Exact primitive-recursive Horner evaluation of coded rational lists. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

@[irreducible] def hornerCodeStep (p : ℕ × (ℕ × ℕ)) : ℕ :=
  addRationalCode (p.2.1,mulRationalCode (p.1,p.2.2))

theorem hornerCodeStep_eq (p : ℕ × (ℕ × ℕ)) :
    hornerCodeStep p = addRationalCode (p.2.1,mulRationalCode (p.1,p.2.2)) := by
  unfold hornerCodeStep
  rfl

theorem hornerCodeStep_primrec : Primrec hornerCodeStep := by
  rw [show hornerCodeStep = (fun p => addRationalCode (p.2.1,mulRationalCode (p.1,p.2.2))) from funext hornerCodeStep_eq]
  exact addRationalCode_primrec.comp ((Primrec.fst.comp Primrec.snd).pair
    (mulRationalCode_primrec.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))))

def hornerRationalCode (p : List ℕ × ℕ) : ℕ :=
  p.1.foldr (fun a acc => hornerCodeStep (p.2,(a,acc))) (natRationalCode 0)

theorem hornerRationalCode_primrec : Primrec hornerRationalCode := by
  have step : Primrec₂ (fun (p : List ℕ × ℕ) (q : ℕ × ℕ) => hornerCodeStep (p.2,q)) :=
    (hornerCodeStep_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.fst (Primrec.const (natRationalCode 0)) step

theorem decode_hornerRationalCode (coeffs : List ℕ) (x : ℕ) :
    decodeBudgetRational (hornerRationalCode (coeffs,x)) =
      (coeffs.map decodeBudgetRational).foldr
        (fun a acc => a + decodeBudgetRational x * acc) 0 := by
  induction coeffs with
  | nil => simp [hornerRationalCode, decode_natRationalCode]
  | cons a as ih =>
    change decodeBudgetRational (hornerCodeStep (x,(a,hornerRationalCode (as,x)))) = _
    rw [hornerCodeStep_eq, decode_addRationalCode, decode_mulRationalCode, ih]
    rfl

run_cmd do
  for declaration in #[``hornerCodeStep_eq, ``hornerCodeStep_primrec,
      ``hornerRationalCode_primrec, ``decode_hornerRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
