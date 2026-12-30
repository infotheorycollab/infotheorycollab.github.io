import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedSpectrumCoefficients
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCoefficientMajorant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableGridError

/-! Exact primitive-recursive codes for the paper's spatial-grid error. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedSpectrumCoefficients codedCoefficientMajorant addRationalCode
  mulRationalCode negateRationalCode inverseRationalCode powRationalCode natRationalCode

/-- Input: candidate coefficient codes, l, u, R, N, j. -/
def codedGridError (p : List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) : ℕ :=
  let l := p.2.1
  let u := p.2.2.1
  let R := p.2.2.2.1
  let N := p.2.2.2.2.1
  let j := p.2.2.2.2.2
  let diff := addRationalCode (u,negateRationalCode l)
  let M := codedCoefficientMajorant (codedSpectrumCoefficients (p.1,(l,u)),u)
  let G := mulRationalCode (diff,M)
  let K := mulRationalCode (G,u)
  let R2 := powRationalCode (R,2)
  let inverseN := inverseRationalCode (natRationalCode N)
  if j=0 then mulRationalCode (mulRationalCode (K,R2),inverseN)
  else mulRationalCode (mulRationalCode
    (addRationalCode (mulRationalCode (R2,K),mulRationalCode (mulRationalCode (natRationalCode 2,R),G)),R2),inverseN)

theorem codedGridError_primrec : Primrec codedGridError := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hR : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hj : Primrec (fun p : α => p.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hd := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp hl))
  have hs := codedSpectrumCoefficients_primrec.comp (hc.pair (hl.pair hu))
  have hM := codedCoefficientMajorant_primrec.comp (hs.pair hu)
  have hG := mulRationalCode_primrec.comp (hd.pair hM)
  have hK := mulRationalCode_primrec.comp (hG.pair hu)
  have hR2 := powRationalCode_primrec.comp (hR.pair (Primrec.const 2))
  have hInv := inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)
  have hz : PrimrecPred (fun p : α => p.2.2.2.2.2=0) := Primrec.eq.comp hj (Primrec.const 0)
  have hfirst := mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hK.pair hR2)).pair hInv)
  have hsum := addRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hR2.pair hK)).pair
    (mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp ((Primrec.const (natRationalCode 2)).pair hR)).pair hG)))
  have hsecond := mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hsum.pair hR2)).pair hInv)
  exact Primrec.ite hz hfirst hsecond

theorem decode_codedGridError (cs : List ℕ) (l u R N j : ℕ) :
    decodeBudgetRational (codedGridError (cs,(l,(u,(R,(N,j)))))) =
      executableGridError (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational R) (cs.map decodeBudgetRational) N j := by
  by_cases hj : j=0 <;> simp [codedGridError, executableGridError, hj, decode_addRationalCode, decode_mulRationalCode,
    decode_negateRationalCode, decode_inverseRationalCode, decode_natRationalCode,
    decode_powRationalCode, decode_codedCoefficientMajorant, codedSpectrumCoefficients_correct,
    div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedGridError_primrec, ``decode_codedGridError] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
