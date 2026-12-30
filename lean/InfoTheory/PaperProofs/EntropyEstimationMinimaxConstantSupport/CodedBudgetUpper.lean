import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedPointUpper
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedGridError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedTailBound

/-! Exact primitive-recursive code for the paper's finite rational budget bound. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedFrequencyNode codedPointUpper codedGridError codedTailBound
  addRationalCode mulRationalCode inverseRationalCode powRationalCode natRationalCode sumRationalCodes

/-- Input: candidate coefficient codes, l, u, R, N, n, k, j. -/
def codedExecutableBudgetUpper (p : List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))) : ℕ :=
  let cs := p.1
  let l := p.2.1
  let u := p.2.2.1
  let R := p.2.2.2.1
  let N := p.2.2.2.2.1
  let n := p.2.2.2.2.2.1
  let k := p.2.2.2.2.2.2.1
  let j := p.2.2.2.2.2.2.2
  let terms := (List.range N).map fun i =>
    let node := codedFrequencyNode (natRationalCode 0,(R,(N,i)))
    mulRationalCode (powRationalCode (node,j),codedPointUpper (cs,(l,(u,(node,(N,(n,k)))))))
  let scale := mulRationalCode (R,inverseRationalCode (natRationalCode N))
  let grid := codedGridError (cs,(l,(u,(R,(N,j)))))
  let tail := codedTailBound (cs,(l,(u,(R,j))))
  mulRationalCode (natRationalCode 2,addRationalCode
    (addRationalCode (mulRationalCode (scale,sumRationalCodes terms),grid),tail))

theorem codedExecutableBudgetUpper_primrec : Primrec codedExecutableBudgetUpper := by
  let α := List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hR : Primrec (fun p : α => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hN : Primrec (fun p : α => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hn : Primrec (fun p : α => p.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hk : Primrec (fun p : α => p.2.2.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hj : Primrec (fun p : α => p.2.2.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hterms : Primrec₂ (fun (p : α) (i : ℕ) =>
      let node := codedFrequencyNode (natRationalCode 0,(p.2.2.2.1,(p.2.2.2.2.1,i)))
      mulRationalCode (powRationalCode (node,p.2.2.2.2.2.2.2),
        codedPointUpper (p.1,(p.2.1,(p.2.2.1,(node,(p.2.2.2.2.1,(p.2.2.2.2.2.1,p.2.2.2.2.2.2.1)))))))) := by
    have node := codedFrequencyNode_primrec.comp ((Primrec.const (natRationalCode 0)).pair
      ((hR.comp Primrec.fst).pair ((hN.comp Primrec.fst).pair Primrec.snd)))
    have point := codedPointUpper_primrec.comp ((hc.comp Primrec.fst).pair
      ((hl.comp Primrec.fst).pair ((hu.comp Primrec.fst).pair (node.pair
        ((hN.comp Primrec.fst).pair ((hn.comp Primrec.fst).pair (hk.comp Primrec.fst)))))))
    exact (mulRationalCode_primrec.comp ((powRationalCode_primrec.comp
      (node.pair (hj.comp Primrec.fst))).pair point)).to₂
  have hlist := Primrec.list_map (Primrec.list_range.comp hN) hterms
  have hscale := mulRationalCode_primrec.comp (hR.pair (inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)))
  have hgrid := codedGridError_primrec.comp (hc.pair (hl.pair (hu.pair (hR.pair (hN.pair hj)))))
  have htail := codedTailBound_primrec.comp (hc.pair (hl.pair (hu.pair (hR.pair hj))))
  exact mulRationalCode_primrec.comp ((Primrec.const (natRationalCode 2)).pair
    (addRationalCode_primrec.comp ((addRationalCode_primrec.comp
      ((mulRationalCode_primrec.comp (hscale.pair (sumRationalCodes_primrec.comp hlist))).pair hgrid)).pair htail)))

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedExecutableBudgetUpper (cs : List ℕ) (l u R N n k j : ℕ) :
    decodeBudgetRational (codedExecutableBudgetUpper (cs,(l,(u,(R,(N,(n,(k,j)))))))) =
      executableBudgetUpper (decodeBudgetRational l) (decodeBudgetRational u)
        (decodeBudgetRational R) (cs.map decodeBudgetRational) N n k j := by
  simp [codedExecutableBudgetUpper, executableBudgetUpper, executableGridError, decode_mulRationalCode,
    decode_addRationalCode, decode_inverseRationalCode, decode_natRationalCode,
    decode_powRationalCode, decode_sumRationalCodes, decode_codedFrequencyNode,
    decode_codedPointUpper, decode_codedGridError, decode_codedTailBound, list_range_sum,
    rationalFrequencyNode, div_eq_mul_inv]

run_cmd do
  for declaration in #[``codedExecutableBudgetUpper_primrec, ``decode_codedExecutableBudgetUpper] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
