import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedPointUpper
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableRationalLower
import Mathlib.Computability.Primrec.List

/-! Exact primitive-recursive code for the paper's rational lower objective. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedFrequencyNode codedSpectrumEval codedSpectrumCoefficients
  codedCoefficientMajorant codedDerivativeMajorant addRationalCode mulRationalCode
  negateRationalCode inverseRationalCode powRationalCode natRationalCode sumRationalCodes

/-- Input: candidate coefficient codes, l, u, N. -/
def codedObjectiveLower (p : List ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  let cs := p.1
  let l := p.2.1
  let u := p.2.2.1
  let N := p.2.2.2
  let diff := addRationalCode (u,negateRationalCode l)
  let invN := inverseRationalCode (natRationalCode N)
  let spec := codedSpectrumCoefficients (cs,(l,u))
  let M := codedCoefficientMajorant (spec,u)
  let D := codedDerivativeMajorant (spec,u)
  let terms := (List.range N).map fun i =>
    let node := codedFrequencyNode (l,(u,(N,i)))
    mulRationalCode (codedSpectrumEval (cs,(l,(u,node))),inverseRationalCode (powRationalCode (node,3)))
  let approx := mulRationalCode (mulRationalCode (diff,invN),sumRationalCodes terms)
  let error := mulRationalCode (mulRationalCode
    (addRationalCode (D,mulRationalCode (mulRationalCode (M,natRationalCode 3),powRationalCode (u,2))),
      powRationalCode (diff,2)),invN)
  addRationalCode (approx,negateRationalCode error)

theorem codedObjectiveLower_primrec : Primrec codedObjectiveLower := by
  let α := List ℕ × (ℕ × (ℕ × ℕ))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec (fun p : α => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := addRationalCode_primrec.comp (hu.pair (negateRationalCode_primrec.comp hl))
  have hi := inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)
  have hs := codedSpectrumCoefficients_primrec.comp (hc.pair (hl.pair hu))
  have hM := codedCoefficientMajorant_primrec.comp (hs.pair hu)
  have hD := codedDerivativeMajorant_primrec.comp (hs.pair hu)
  have hterms : Primrec₂ (fun (p : α) (i : ℕ) =>
      let node := codedFrequencyNode (p.2.1,(p.2.2.1,(p.2.2.2,i)))
      mulRationalCode (codedSpectrumEval (p.1,(p.2.1,(p.2.2.1,node))),
        inverseRationalCode (powRationalCode (node,3)))) := by
    have node := codedFrequencyNode_primrec.comp ((hl.comp Primrec.fst).pair
      ((hu.comp Primrec.fst).pair ((hN.comp Primrec.fst).pair Primrec.snd)))
    have spectrum := codedSpectrumEval_primrec.comp ((hc.comp Primrec.fst).pair
      ((hl.comp Primrec.fst).pair ((hu.comp Primrec.fst).pair node)))
    exact (mulRationalCode_primrec.comp (spectrum.pair
      (inverseRationalCode_primrec.comp (powRationalCode_primrec.comp (node.pair (Primrec.const 3)))))).to₂
  have hsum := sumRationalCodes_primrec.comp (Primrec.list_map (Primrec.list_range.comp hN) hterms)
  have happ := mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp (hd.pair hi)).pair hsum)
  have herr := mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp
    ((addRationalCode_primrec.comp (hD.pair (mulRationalCode_primrec.comp
      ((mulRationalCode_primrec.comp (hM.pair (Primrec.const (natRationalCode 3)))).pair
        (powRationalCode_primrec.comp (hu.pair (Primrec.const 2))))))).pair
      (powRationalCode_primrec.comp (hd.pair (Primrec.const 2))))).pair hi)
  exact addRationalCode_primrec.comp (happ.pair (negateRationalCode_primrec.comp herr))

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedObjectiveLower (cs : List ℕ) (l u N : ℕ) :
    decodeBudgetRational (codedObjectiveLower (cs,(l,(u,N)))) =
      executableObjectiveLower (decodeBudgetRational l) (decodeBudgetRational u)
        (cs.map decodeBudgetRational) N := by
  simp [codedObjectiveLower, executableObjectiveLower, objectiveRationalApprox, objectiveRationalError,
    decode_addRationalCode, decode_mulRationalCode, decode_negateRationalCode,
    decode_inverseRationalCode, decode_natRationalCode, decode_powRationalCode,
    decode_codedCoefficientMajorant, decode_codedDerivativeMajorant, codedSpectrumCoefficients_correct,
    decode_sumRationalCodes, decode_codedFrequencyNode, decode_codedSpectrumEval,
    list_range_sum, div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedObjectiveLower_primrec, ``decode_codedObjectiveLower] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
