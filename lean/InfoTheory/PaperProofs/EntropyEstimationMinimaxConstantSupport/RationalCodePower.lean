import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum

/-! Natural powers of coded rationals are primitive recursive and exact. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def powRationalCode (p : ℕ × ℕ) : ℕ :=
  Nat.rec (natRationalCode 1) (fun _ acc => mulRationalCode (acc,p.1)) p.2

theorem powRationalCode_primrec : Primrec powRationalCode := by
  have step : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => mulRationalCode (q.2,p.1)) :=
    (mulRationalCode_primrec.comp ((Primrec.snd.comp Primrec.snd).pair
      (Primrec.fst.comp Primrec.fst))).to₂
  exact Primrec.nat_rec' Primrec.snd (Primrec.const (natRationalCode 1)) step

theorem decode_powRationalCode (code n : ℕ) :
    decodeBudgetRational (powRationalCode (code,n)) = (decodeBudgetRational code)^n := by
  induction n with
  | zero => simp [powRationalCode, decode_natRationalCode]
  | succ n ih =>
    change decodeBudgetRational (mulRationalCode (powRationalCode (code,n),code)) = _
    rw [decode_mulRationalCode, ih, pow_succ]

run_cmd do
  for declaration in #[``powRationalCode_primrec, ``decode_powRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
