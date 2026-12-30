import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodePolynomialEvaluation
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeAbs
import Mathlib.Computability.Primrec.List

/-! Exact coded coefficient majorants for rational coefficient lists. -/
open Polynomial Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

attribute [local irreducible] mulRationalCode absRationalCode powRationalCode
  natRationalCode sumRationalCodes

def codedMajorantTerm (p : (List ℕ × ℕ) × ℕ) : ℕ :=
  mulRationalCode (absRationalCode (p.1.1.getD p.2 (natRationalCode 0)),
    powRationalCode (p.1.2,p.2))

theorem codedMajorantTerm_primrec : Primrec codedMajorantTerm := by
  have hget : Primrec (fun p : (List ℕ × ℕ) × ℕ => p.1.1.getD p.2 (natRationalCode 0)) :=
    (Primrec.list_getD (natRationalCode 0)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hp : Primrec (fun p : (List ℕ × ℕ) × ℕ => powRationalCode (p.1.2,p.2)) :=
    powRationalCode_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  exact mulRationalCode_primrec.comp ((absRationalCode_primrec.comp hget).pair hp)

theorem decode_codedMajorantTerm (coeffs : List ℕ) (B i : ℕ) :
    decodeBudgetRational (codedMajorantTerm ((coeffs,B),i)) =
      |((coeffs.map decodeBudgetRational)[i]?.getD 0)| * (decodeBudgetRational B)^i := by
  simp only [codedMajorantTerm, decode_mulRationalCode, decode_absRationalCode,
    decode_powRationalCode, List.getD, List.getElem?_map]
  cases h : coeffs[i]? <;> simp [h, decode_natRationalCode]

def codedCoefficientMajorant (p : List ℕ × ℕ) : ℕ :=
  sumRationalCodes ((List.range p.1.length).map (fun i => codedMajorantTerm (p,i)))

theorem codedCoefficientMajorant_primrec : Primrec codedCoefficientMajorant := by
  have hlist : Primrec (fun p : List ℕ × ℕ => List.range p.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  have hterm : Primrec₂ (fun (p : List ℕ × ℕ) (i : ℕ) => codedMajorantTerm (p,i)) :=
    codedMajorantTerm_primrec.to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hlist hterm)

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem polynomialCoefficientMajorant_list (a : List ℚ) (B : ℚ) :
    polynomialCoefficientMajorant (rationalPolynomialOfList a) B =
      ∑ i ∈ Finset.range a.length, |a[i]?.getD 0| * B^i := by
  unfold polynomialCoefficientMajorant Polynomial.sum
  have hs : (rationalPolynomialOfList a).support ⊆ Finset.range a.length := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra h
    have hz : a[i]? = none := List.getElem?_eq_none (by omega)
    have hn := Polynomial.mem_support_iff.mp hi
    simp [rationalPolynomialOfList_coeff, hz] at hn
  simp only [rationalPolynomialOfList_coeff]
  apply Finset.sum_subset hs
  intro i hi hnot
  have hz : (rationalPolynomialOfList a).coeff i = 0 := Polynomial.notMem_support_iff.mp hnot
  rw [rationalPolynomialOfList_coeff] at hz
  simp [hz]

theorem decode_codedCoefficientMajorant (coeffs : List ℕ) (B : ℕ) :
    decodeBudgetRational (codedCoefficientMajorant (coeffs,B)) =
      polynomialCoefficientMajorant (rationalPolynomialOfList (coeffs.map decodeBudgetRational))
        (decodeBudgetRational B) := by
  rw [polynomialCoefficientMajorant_list]
  simp [codedCoefficientMajorant, decode_sumRationalCodes, List.map_map,
    decode_codedMajorantTerm, list_range_sum]

run_cmd do
  for declaration in #[``codedMajorantTerm_primrec, ``decode_codedMajorantTerm,
      ``codedCoefficientMajorant_primrec, ``polynomialCoefficientMajorant_list,
      ``decode_codedCoefficientMajorant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
