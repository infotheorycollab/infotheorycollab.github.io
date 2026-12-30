import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeFiniteSum
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeMultiplication
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeInverse
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalFrequencySamples

/-! Exact primitive-recursive codes for the paper's rational frequency nodes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode natRationalCode

/-- Input codes l and u, followed by natural N and i. -/
def codedFrequencyNode (p : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  addRationalCode (p.1, mulRationalCode (natRationalCode p.2.2.2,
    mulRationalCode (addRationalCode (p.2.1,negateRationalCode p.1),
      inverseRationalCode (natRationalCode p.2.2.1))))

theorem codedFrequencyNode_primrec : Primrec codedFrequencyNode := by
  have hl : Primrec (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.1) := Primrec.fst
  have hu : Primrec (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hN : Primrec (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hi : Primrec (fun p : ℕ × (ℕ × (ℕ × ℕ)) => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hdiff := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp hl))
  have hinv := inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)
  have hscale := mulRationalCode_primrec.comp (hdiff.pair hinv)
  exact addRationalCode_primrec.comp (hl.pair (mulRationalCode_primrec.comp
    ((natRationalCode_primrec.comp hi).pair hscale)))

theorem decode_codedFrequencyNode (l u N i : ℕ) :
    decodeBudgetRational (codedFrequencyNode (l,(u,(N,i)))) =
      rationalFrequencyNode (decodeBudgetRational l) (decodeBudgetRational u) N i := by
  simp [codedFrequencyNode, rationalFrequencyNode, decode_addRationalCode,
    decode_mulRationalCode, decode_inverseRationalCode, decode_negateRationalCode,
    decode_natRationalCode, div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedFrequencyNode_primrec, ``decode_codedFrequencyNode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
