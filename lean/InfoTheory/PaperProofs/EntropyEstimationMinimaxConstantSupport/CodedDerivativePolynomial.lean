import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCoefficientMajorant
import Mathlib.Algebra.Polynomial.Derivative

/-! Primitive-recursive coefficient lists for rational polynomial derivatives. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] mulRationalCode natRationalCode

def codedDerivativeCoefficient (p : List ℕ × ℕ) : ℕ :=
  mulRationalCode (p.1.getD (p.2+1) (natRationalCode 0),natRationalCode (p.2+1))

theorem codedDerivativeCoefficient_primrec : Primrec codedDerivativeCoefficient := by
  have hn : Primrec (fun p : List ℕ × ℕ => p.2+1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact mulRationalCode_primrec.comp (((Primrec.list_getD (natRationalCode 0)).comp Primrec.fst hn).pair
    (natRationalCode_primrec.comp hn))

theorem decode_codedDerivativeCoefficient (cs : List ℕ) (i : ℕ) :
    decodeBudgetRational (codedDerivativeCoefficient (cs,i)) =
      ((cs.map decodeBudgetRational)[i+1]?.getD 0) * (i+1) := by
  simp only [codedDerivativeCoefficient, decode_mulRationalCode, decode_natRationalCode,
    List.getD, List.getElem?_map, Nat.cast_add, Nat.cast_one]
  cases h : cs[i+1]? <;> simp [h, decode_natRationalCode]

def codedDerivativeList (cs : List ℕ) : List ℕ :=
  (List.range cs.length).map (fun i => codedDerivativeCoefficient (cs,i))

theorem codedDerivativeList_primrec : Primrec codedDerivativeList := by
  have hlist : Primrec (fun cs : List ℕ => List.range cs.length) :=
    Primrec.list_range.comp Primrec.list_length
  exact Primrec.list_map hlist codedDerivativeCoefficient_primrec.to₂

theorem codedDerivativeList_correct (cs : List ℕ) :
    rationalPolynomialOfList ((codedDerivativeList cs).map decodeBudgetRational) =
      (rationalPolynomialOfList (cs.map decodeBudgetRational)).derivative := by
  ext n
  rw [rationalPolynomialOfList_coeff, Polynomial.coeff_derivative, rationalPolynomialOfList_coeff]
  by_cases hn : n < cs.length
  · have hlen : n < (codedDerivativeList cs).length := by simpa [codedDerivativeList] using hn
    have hget : (codedDerivativeList cs)[n]? = some (codedDerivativeCoefficient (cs,n)) := by
      rw [List.getElem?_eq_getElem hlen]
      simp [codedDerivativeList, hn]
    simp [List.getElem?_map, hget, decode_codedDerivativeCoefficient]
  · have hout : (codedDerivativeList cs)[n]? = none := List.getElem?_eq_none (by
      simpa [codedDerivativeList] using hn)
    have hcs : (cs.map decodeBudgetRational)[n+1]? = none := List.getElem?_eq_none (by simp; omega)
    simp [List.getElem?_map, hout, hcs]

run_cmd do
  for declaration in #[``codedDerivativeCoefficient_primrec, ``decode_codedDerivativeCoefficient,
      ``codedDerivativeList_primrec, ``codedDerivativeList_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
