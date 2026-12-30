import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedDerivativeMajorant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeNegation

/-! Coded coefficients for multiplication by the linear factor X - l. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] addRationalCode mulRationalCode negateRationalCode natRationalCode

def codedLinearCoefficient (p : (List ℕ × ℕ) × ℕ) : ℕ :=
  let cs := p.1.1
  let l := p.1.2
  let i := p.2
  addRationalCode (mulRationalCode (negateRationalCode l,cs.getD i (natRationalCode 0)),
    if i=0 then natRationalCode 0 else cs.getD (i-1) (natRationalCode 0))

theorem codedLinearCoefficient_primrec : Primrec codedLinearCoefficient := by
  let α := (List ℕ × ℕ) × ℕ
  have hc : Primrec (fun p : α => p.1.1) := Primrec.fst.comp Primrec.fst
  have hl : Primrec (fun p : α => p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : α => p.2) := Primrec.snd
  have hget := (Primrec.list_getD (natRationalCode 0)).comp hc hi
  have hprev := (Primrec.list_getD (natRationalCode 0)).comp hc
    (Primrec.nat_sub.comp hi (Primrec.const 1))
  have hz : PrimrecPred (fun p : α => p.2=0) := Primrec.eq.comp hi (Primrec.const 0)
  exact addRationalCode_primrec.comp
    ((mulRationalCode_primrec.comp ((negateRationalCode_primrec.comp hl).pair hget)).pair
      (Primrec.ite hz (Primrec.const (natRationalCode 0)) hprev))

theorem decode_codedLinearCoefficient (cs : List ℕ) (l i : ℕ) :
    decodeBudgetRational (codedLinearCoefficient ((cs,l),i)) =
      -decodeBudgetRational l * ((cs.map decodeBudgetRational)[i]?.getD 0) +
        if i=0 then 0 else ((cs.map decodeBudgetRational)[i-1]?.getD 0) := by
  simp only [codedLinearCoefficient, decode_addRationalCode, decode_mulRationalCode,
    decode_negateRationalCode, List.getD, List.getElem?_map]
  by_cases hi : i=0
  · subst i
    cases h : cs[0]? <;> simp [h, decode_natRationalCode]
  · simp only [if_neg hi]
    cases h : cs[i]? <;> cases h' : cs[i-1]? <;> simp [h,h',decode_natRationalCode]

def codedLinearMultiply (p : List ℕ × ℕ) : List ℕ :=
  (List.range (p.1.length+1)).map (fun i => codedLinearCoefficient (p,i))

theorem codedLinearMultiply_primrec : Primrec codedLinearMultiply := by
  have hlen : Primrec (fun p : List ℕ × ℕ => p.1.length+1) :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1)
  exact Primrec.list_map (Primrec.list_range.comp hlen) codedLinearCoefficient_primrec.to₂

run_cmd do
  for declaration in #[``codedLinearCoefficient_primrec, ``decode_codedLinearCoefficient,
      ``codedLinearMultiply_primrec] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
