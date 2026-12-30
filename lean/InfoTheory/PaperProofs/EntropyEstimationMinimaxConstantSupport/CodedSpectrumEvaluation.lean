import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePolynomialEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic

/-! Primitive-recursive evaluation of the paper's rational spectrum polynomial. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  powRationalCode hornerRationalCode

/-- Input is a coefficient-code list together with codes for l, u and x. -/
def codedSpectrumEval (p : List ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  let l := p.2.1
  let u := p.2.2.1
  let x := p.2.2.2
  let left := addRationalCode (x, negateRationalCode l)
  let right := addRationalCode (x, negateRationalCode u)
  mulRationalCode (mulRationalCode (powRationalCode (left,6),powRationalCode (right,6)),
    hornerRationalCode (p.1,x))

theorem codedSpectrumEval_primrec : Primrec codedSpectrumEval := by
  have hl : Primrec (fun p : List ℕ × (ℕ × (ℕ × ℕ)) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : List ℕ × (ℕ × (ℕ × ℕ)) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec (fun p : List ℕ × (ℕ × (ℕ × ℕ)) => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd1 := addRationalCode_primrec.comp (hx.pair (negateRationalCode_primrec.comp hl))
  have hd2 := addRationalCode_primrec.comp (hx.pair (negateRationalCode_primrec.comp hu))
  have hp1 := powRationalCode_primrec.comp (hd1.pair (Primrec.const 6))
  have hp2 := powRationalCode_primrec.comp (hd2.pair (Primrec.const 6))
  have hq := hornerRationalCode_primrec.comp (Primrec.fst.pair hx)
  exact mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hp1.pair hp2)).pair hq)

theorem decode_codedSpectrumEval (coeffs : List ℕ) (l u x : ℕ) :
    decodeBudgetRational (codedSpectrumEval (coeffs,(l,(u,x)))) =
      (executableSpectrumPolynomial (decodeBudgetRational l) (decodeBudgetRational u)
        (rationalPolynomialOfList (coeffs.map decodeBudgetRational))).eval (decodeBudgetRational x) := by
  simp [codedSpectrumEval, decode_mulRationalCode, decode_powRationalCode,
    decode_addRationalCode, decode_negateRationalCode, decode_hornerRationalPolynomial,
    executableSpectrumPolynomial, rationalPolynomialMul_eq, rationalPolynomialPow_eq,
    rationalPolynomialOfList_linear, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedSpectrumEval_primrec, ``decode_codedSpectrumEval] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
