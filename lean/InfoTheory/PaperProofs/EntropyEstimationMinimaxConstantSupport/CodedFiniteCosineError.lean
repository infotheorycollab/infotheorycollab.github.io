import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFrequencyErrorSample
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePointEnclosure
import Mathlib.Computability.Primrec.List

/-! Exact primitive-recursive codes for the finite inverse-density quadrature. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] codedFrequencyErrorSample addRationalCode mulRationalCode
  negateRationalCode inverseRationalCode natRationalCode sumRationalCodes

/-- Input: coefficient codes, l, u, r, N, n. -/
def codedFiniteCosineError (p : List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) : ℕ :=
  let l := p.2.1
  let u := p.2.2.1
  let r := p.2.2.2.1
  let N := p.2.2.2.2.1
  let n := p.2.2.2.2.2
  let terms := (List.range N).map (fun i => codedFrequencyErrorSample (p.1,(l,(u,(r,(N,(n,i)))))))
  sumRationalCodes terms

theorem codedFiniteCosineError_primrec : Primrec codedFiniteCosineError := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hn : Primrec (fun p : α => p.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hlist : Primrec (fun p : α => List.range p.2.2.2.2.1) := Primrec.list_range.comp hN
  have hsample : Primrec₂ (fun (p : α) (i : ℕ) =>
      codedFrequencyErrorSample (p.1,(p.2.1,(p.2.2.1,(p.2.2.2.1,(p.2.2.2.2.1,(p.2.2.2.2.2,i))))))) := by
    exact (codedFrequencyErrorSample_primrec.comp
      ((hc.comp Primrec.fst).pair ((hl.comp Primrec.fst).pair ((hu.comp Primrec.fst).pair
        ((hr.comp Primrec.fst).pair ((hN.comp Primrec.fst).pair
          ((hn.comp Primrec.fst).pair Primrec.snd))))))).to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hlist hsample)

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedFiniteCosineError (coeffs : List ℕ) (l u r N n : ℕ) :
    decodeBudgetRational (codedFiniteCosineError (coeffs,(l,(u,(r,(N,n)))))) =
      finiteCosineSampleError
        (executableSpectrumPolynomial (decodeBudgetRational l) (decodeBudgetRational u)
          (rationalPolynomialOfList (coeffs.map decodeBudgetRational)))
        (decodeBudgetRational l) (decodeBudgetRational u) (decodeBudgetRational r) N n := by
  simp only [codedFiniteCosineError, decode_sumRationalCodes, List.map_map, Function.comp_def,
    decode_codedFrequencyErrorSample, list_range_sum, finiteCosineSampleError]

run_cmd do
  for declaration in #[``codedFiniteCosineError_primrec, ``decode_codedFiniteCosineError] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
