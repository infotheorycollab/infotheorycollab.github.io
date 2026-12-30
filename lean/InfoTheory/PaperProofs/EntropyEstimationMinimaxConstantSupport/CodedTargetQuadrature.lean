import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedBesselPartial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Exact primitive-recursive rational codes for the truncated entropy target. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedBesselPartial addRationalCode mulRationalCode negateRationalCode
  inverseRationalCode powRationalCode natRationalCode sumRationalCodes

/-- Input T and y as rational codes, followed by natural N and M. -/
def codedTargetQuadrature (p : ℕ × (ℕ × (ℕ × ℕ))) : ℕ :=
  let T := p.1
  let y := p.2.1
  let N := p.2.2.1
  let M := p.2.2.2
  let delta := mulRationalCode (addRationalCode (T,negateRationalCode (natRationalCode 1)),
    inverseRationalCode (natRationalCode N))
  let terms := (List.range N).map fun i =>
    let q := addRationalCode (natRationalCode 1,mulRationalCode (natRationalCode i,delta))
    mulRationalCode (codedBesselPartial (mulRationalCode (q,y),M),
      inverseRationalCode (powRationalCode (q,2)))
  mulRationalCode (delta,sumRationalCodes terms)

theorem codedTargetQuadrature_primrec : Primrec codedTargetQuadrature := by
  let α := ℕ × (ℕ × (ℕ × ℕ))
  have hT : Primrec (fun p : α => p.1) := Primrec.fst
  have hy : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hN : Primrec (fun p : α => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hM : Primrec (fun p : α => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hdelta := mulRationalCode_primrec.comp
    ((addRationalCode_primrec.comp (hT.pair (Primrec.const (negateRationalCode (natRationalCode 1))))).pair
      (inverseRationalCode_primrec.comp (natRationalCode_primrec.comp hN)))
  have hterms : Primrec₂ (fun (p : α) (i : ℕ) =>
      let delta := mulRationalCode (addRationalCode (p.1,negateRationalCode (natRationalCode 1)),
        inverseRationalCode (natRationalCode p.2.2.1))
      let q := addRationalCode (natRationalCode 1,mulRationalCode (natRationalCode i,delta))
      mulRationalCode (codedBesselPartial (mulRationalCode (q,p.2.1),p.2.2.2),
        inverseRationalCode (powRationalCode (q,2)))) := by
    have q := addRationalCode_primrec.comp ((Primrec.const (natRationalCode 1)).pair
      (mulRationalCode_primrec.comp ((natRationalCode_primrec.comp Primrec.snd).pair (hdelta.comp Primrec.fst))))
    have harg := mulRationalCode_primrec.comp (q.pair (hy.comp Primrec.fst))
    have hb := codedBesselPartial_primrec.comp (harg.pair (hM.comp Primrec.fst))
    have hinv := inverseRationalCode_primrec.comp (powRationalCode_primrec.comp (q.pair (Primrec.const 2)))
    exact (mulRationalCode_primrec.comp (hb.pair hinv)).to₂
  exact mulRationalCode_primrec.comp (hdelta.pair (sumRationalCodes_primrec.comp
    (Primrec.list_map (Primrec.list_range.comp hN) hterms)))

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem decode_codedTargetQuadrature (T y N M : ℕ) :
    decodeBudgetRational (codedTargetQuadrature (T,(y,(N,M)))) =
      entropyTargetRationalQuadrature (decodeBudgetRational T) (decodeBudgetRational y) N M := by
  simp [codedTargetQuadrature, entropyTargetRationalQuadrature, decode_addRationalCode,
    decode_mulRationalCode, decode_negateRationalCode, decode_inverseRationalCode,
    decode_natRationalCode, decode_powRationalCode, decode_sumRationalCodes,
    decode_codedBesselPartial, list_range_sum, div_eq_mul_inv, sub_eq_add_neg]

run_cmd do
  for declaration in #[``codedTargetQuadrature_primrec, ``decode_codedTargetQuadrature] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
