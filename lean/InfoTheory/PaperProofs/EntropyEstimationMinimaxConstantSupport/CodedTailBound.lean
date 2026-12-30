import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedIteratedDerivative
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedSpectrumCoefficients
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeExtrema
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailBound

/-! Exact primitive-recursive codes for the paper's polynomial tail bound. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedSpectrumCoefficients codedIteratedDerivative codedCoefficientMajorant
  maxRationalCode absRationalCode addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode

/-- Input: candidate coefficient codes, l, u, R, and natural moment index j. -/
def codedTailBound (p : List ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) : ℕ :=
  let l := p.2.1
  let u := p.2.2.1
  let R := p.2.2.2.1
  let j := p.2.2.2.2
  let spec := codedSpectrumCoefficients (p.1,(l,u))
  let deriv := codedIteratedDerivative (spec,6)
  let B := maxRationalCode (absRationalCode l,absRationalCode u)
  let majorant := codedCoefficientMajorant (deriv,B)
  let diff := addRationalCode (u,negateRationalCode l)
  let denom := mulRationalCode (addRationalCode (natRationalCode 5,negateRationalCode (natRationalCode j)),
    powRationalCode (R,5-j))
  mulRationalCode (mulRationalCode (diff,majorant),inverseRationalCode denom)

theorem codedTailBound_primrec : Primrec codedTailBound := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × ℕ)))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hR : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec (fun p : α => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hs := codedSpectrumCoefficients_primrec.comp (hc.pair (hl.pair hu))
  have hd := codedIteratedDerivative_primrec.comp (hs.pair (Primrec.const 6))
  have hB := maxRationalCode_primrec.comp ((absRationalCode_primrec.comp hl).pair
    (absRationalCode_primrec.comp hu))
  have hmaj := codedCoefficientMajorant_primrec.comp (hd.pair hB)
  have hdiff := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp hl))
  have hsub := addRationalCode_primrec.comp ((Primrec.const (natRationalCode 5)).pair
    (negateRationalCode_primrec.comp (natRationalCode_primrec.comp hj)))
  have hexp := Primrec.nat_sub.comp (Primrec.const 5) hj
  have hden := mulRationalCode_primrec.comp (hsub.pair (powRationalCode_primrec.comp (hR.pair hexp)))
  exact mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hdiff.pair hmaj)).pair
    (inverseRationalCode_primrec.comp hden))

theorem decode_codedTailBound (cs : List ℕ) (l u R j : ℕ) :
    decodeBudgetRational (codedTailBound (cs,(l,(u,(R,j))))) =
      executableTailBound (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational R) (cs.map decodeBudgetRational) j := by
  simp [codedTailBound, executableTailBound, decode_mulRationalCode, decode_addRationalCode,
    decode_negateRationalCode, decode_inverseRationalCode, decode_natRationalCode,
    decode_powRationalCode, decode_absRationalCode, decode_maxRationalCode,
    decode_codedCoefficientMajorant, codedIteratedDerivative_correct, codedSpectrumCoefficients_correct,
    div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedTailBound_primrec, ``decode_codedTailBound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
