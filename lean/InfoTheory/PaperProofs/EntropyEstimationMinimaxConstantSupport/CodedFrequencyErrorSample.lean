import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFrequencyNode
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedSpectrumEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCosineError

/-! Exact primitive-recursive codes for the paper's rational frequency samples. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] codedFrequencyNode codedSpectrumEval codedCosineError mulRationalCode absRationalCode

/-- Input: coefficient codes, l, u, r, N, n, i. -/
def codedFrequencyErrorSample (p : List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))) : ℕ :=
  let l := p.2.1
  let u := p.2.2.1
  let r := p.2.2.2.1
  let N := p.2.2.2.2.1
  let n := p.2.2.2.2.2.1
  let i := p.2.2.2.2.2.2
  let s := codedFrequencyNode (l,(u,(N,i)))
  mulRationalCode (absRationalCode (codedSpectrumEval (p.1,(l,(u,s)))),
    codedCosineError (mulRationalCode (s,r),n))

theorem codedFrequencyErrorSample_primrec : Primrec codedFrequencyErrorSample := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hn : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hi : Primrec (fun p : α => p.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hs := codedFrequencyNode_primrec.comp (hl.pair (hu.pair (hN.pair hi)))
  have hp := codedSpectrumEval_primrec.comp (hc.pair (hl.pair (hu.pair hs)))
  have ht := codedCosineError_primrec.comp ((mulRationalCode_primrec.comp (hs.pair hr)).pair hn)
  exact mulRationalCode_primrec.comp ((absRationalCode_primrec.comp hp).pair ht)

theorem decode_codedFrequencyErrorSample (coeffs : List ℕ) (l u r N n i : ℕ) :
    decodeBudgetRational (codedFrequencyErrorSample (coeffs,(l,(u,(r,(N,(n,i))))))) =
      |(executableSpectrumPolynomial (decodeBudgetRational l) (decodeBudgetRational u)
          (rationalPolynomialOfList (coeffs.map decodeBudgetRational))).eval
          (rationalFrequencyNode (decodeBudgetRational l) (decodeBudgetRational u) N i)| *
        rationalCosTaylorError (rationalFrequencyNode (decodeBudgetRational l)
          (decodeBudgetRational u) N i * decodeBudgetRational r) n := by
  simp [codedFrequencyErrorSample, decode_mulRationalCode, decode_absRationalCode,
    decode_codedSpectrumEval, decode_codedCosineError, decode_codedFrequencyNode]

run_cmd do
  for declaration in #[``codedFrequencyErrorSample_primrec, ``decode_codedFrequencyErrorSample] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
