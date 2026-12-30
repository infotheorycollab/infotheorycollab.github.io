import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedCoefficientMajorant
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalDerivativeMajorant

/-! Exact coded derivative majorants for rational coefficient lists. -/
open Polynomial Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] mulRationalCode absRationalCode powRationalCode
  natRationalCode sumRationalCodes

def codedDerivativeMajorantTerm (p : (List ℕ × ℕ) × ℕ) : ℕ :=
  mulRationalCode (mulRationalCode (absRationalCode (p.1.1.getD p.2 (natRationalCode 0)),
    natRationalCode p.2), powRationalCode (p.1.2,p.2-1))

theorem codedDerivativeMajorantTerm_primrec : Primrec codedDerivativeMajorantTerm := by
  have hget : Primrec (fun p : (List ℕ × ℕ) × ℕ => p.1.1.getD p.2 (natRationalCode 0)) :=
    (Primrec.list_getD (natRationalCode 0)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hp : Primrec (fun p : (List ℕ × ℕ) × ℕ => powRationalCode (p.1.2,p.2-1)) :=
    powRationalCode_primrec.comp ((Primrec.snd.comp Primrec.fst).pair
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  exact mulRationalCode_primrec.comp ((mulRationalCode_primrec.comp
    ((absRationalCode_primrec.comp hget).pair (natRationalCode_primrec.comp Primrec.snd))).pair hp)

theorem decode_codedDerivativeMajorantTerm (coeffs : List ℕ) (B i : ℕ) :
    decodeBudgetRational (codedDerivativeMajorantTerm ((coeffs,B),i)) =
      |((coeffs.map decodeBudgetRational)[i]?.getD 0)| * i * (decodeBudgetRational B)^(i-1) := by
  simp only [codedDerivativeMajorantTerm, decode_mulRationalCode, decode_absRationalCode,
    decode_powRationalCode, decode_natRationalCode, List.getD, List.getElem?_map]
  cases h : coeffs[i]? <;> simp [h, decode_natRationalCode]

def codedDerivativeMajorant (p : List ℕ × ℕ) : ℕ :=
  sumRationalCodes ((List.range p.1.length).map (fun i => codedDerivativeMajorantTerm (p,i)))

theorem codedDerivativeMajorant_primrec : Primrec codedDerivativeMajorant := by
  have hlist : Primrec (fun p : List ℕ × ℕ => List.range p.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  have hterm : Primrec₂ (fun (p : List ℕ × ℕ) (i : ℕ) => codedDerivativeMajorantTerm (p,i)) :=
    codedDerivativeMajorantTerm_primrec.to₂
  exact sumRationalCodes_primrec.comp (Primrec.list_map hlist hterm)

private theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem derivativeCoefficientMajorant_list (a : List ℚ) (B : ℚ) :
    derivativeCoefficientMajorant (rationalPolynomialOfList a) B =
      ∑ i ∈ Finset.range a.length, |a[i]?.getD 0| * i * B^(i-1) := by
  unfold derivativeCoefficientMajorant Polynomial.sum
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

theorem decode_codedDerivativeMajorant (coeffs : List ℕ) (B : ℕ) :
    decodeBudgetRational (codedDerivativeMajorant (coeffs,B)) =
      derivativeCoefficientMajorant (rationalPolynomialOfList (coeffs.map decodeBudgetRational))
        (decodeBudgetRational B) := by
  rw [derivativeCoefficientMajorant_list]
  simp [codedDerivativeMajorant, decode_sumRationalCodes, List.map_map,
    decode_codedDerivativeMajorantTerm, list_range_sum]

run_cmd do
  for declaration in #[``codedDerivativeMajorantTerm_primrec, ``decode_codedDerivativeMajorantTerm,
      ``codedDerivativeMajorant_primrec, ``derivativeCoefficientMajorant_list,
      ``decode_codedDerivativeMajorant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
