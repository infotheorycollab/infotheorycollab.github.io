import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCosineTaylor
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAbs

/-! Exact natural codes for the rational cosine Taylor error. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] mulRationalCode inverseRationalCode powRationalCode
  natRationalCode absRationalCode

def codedCosineError (p : ℕ × ℕ) : ℕ :=
  mulRationalCode (powRationalCode (absRationalCode p.1,p.2+1),
    inverseRationalCode (natRationalCode (p.2+1).factorial))

theorem codedCosineError_primrec : Primrec codedCosineError := by
  have hn : Primrec (fun p : ℕ × ℕ => p.2+1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hnum := powRationalCode_primrec.comp ((absRationalCode_primrec.comp Primrec.fst).pair hn)
  have hden := inverseRationalCode_primrec.comp (natRationalCode_primrec.comp
    (nat_factorial_primrec.comp hn))
  exact mulRationalCode_primrec.comp (hnum.pair hden)

theorem decode_codedCosineError (z n : ℕ) :
    decodeBudgetRational (codedCosineError (z,n)) =
      rationalCosTaylorError (decodeBudgetRational z) n := by
  simp [codedCosineError, rationalCosTaylorError, decode_mulRationalCode,
    decode_powRationalCode, decode_absRationalCode, decode_inverseRationalCode,
    decode_natRationalCode, div_eq_mul_inv]

run_cmd do
  for declaration in #[``codedCosineError_primrec, ``decode_codedCosineError] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
