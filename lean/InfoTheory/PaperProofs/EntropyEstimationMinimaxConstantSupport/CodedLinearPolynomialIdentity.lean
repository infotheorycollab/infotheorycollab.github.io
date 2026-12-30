import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLinearPolynomial
import Mathlib.Tactic

/-! The coded coefficient transformation represents multiplication by X - l. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem linear_factor_coeff (l : ℚ) (p : ℚ[X]) (n : ℕ) :
    ((X-C l)*p).coeff n = -l*p.coeff n + if n=0 then 0 else p.coeff (n-1) := by
  cases n with
  | zero => simp [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
  | succ n => simp [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; ring

theorem codedLinearMultiply_correct (cs : List ℕ) (l : ℕ) :
    rationalPolynomialOfList ((codedLinearMultiply (cs,l)).map decodeBudgetRational) =
      (X-C (decodeBudgetRational l))*rationalPolynomialOfList (cs.map decodeBudgetRational) := by
  ext n
  rw [rationalPolynomialOfList_coeff, linear_factor_coeff, rationalPolynomialOfList_coeff]
  by_cases hn : n < cs.length+1
  · have hlen : n < (codedLinearMultiply (cs,l)).length := by
      simpa [codedLinearMultiply] using hn
    have hget : (codedLinearMultiply (cs,l))[n]? = some (codedLinearCoefficient ((cs,l),n)) := by
      rw [List.getElem?_eq_getElem hlen]
      simp [codedLinearMultiply, hn]
    simp [List.getElem?_map, hget, decode_codedLinearCoefficient, rationalPolynomialOfList_coeff]
  · have hout : (codedLinearMultiply (cs,l))[n]? = none := List.getElem?_eq_none (by
      simpa [codedLinearMultiply] using hn)
    have hcs : (cs.map decodeBudgetRational)[n]? = none := List.getElem?_eq_none (by simp; omega)
    have hprev : (cs.map decodeBudgetRational)[n-1]? = none := List.getElem?_eq_none (by simp; omega)
    have hn0 : n ≠ 0 := by omega
    simp [List.getElem?_map, hout, hcs, hprev, hn0, rationalPolynomialOfList_coeff]

run_cmd do
  for declaration in #[``codedLinearMultiply_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
