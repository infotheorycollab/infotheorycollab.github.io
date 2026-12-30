import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalCodeHorner
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialEncoding
import Mathlib.Tactic

/-! Coded Horner evaluation matches the paper's rational polynomial encoding. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rationalPolynomialOfList_cons (a : ℚ) (as : List ℚ) :
    rationalPolynomialOfList (a::as) = C a + X * rationalPolynomialOfList as := by
  ext n
  cases n with
  | zero => simp [rationalPolynomialOfList_coeff]
  | succ n => simp [rationalPolynomialOfList_coeff, coeff_X_mul]

theorem eval_rationalPolynomialOfList (a : List ℚ) (x : ℚ) :
    (rationalPolynomialOfList a).eval x = a.foldr (fun c acc => c+x*acc) 0 := by
  induction a with
  | nil =>
    have h : rationalPolynomialOfList [] = 0 := by
      ext n
      simp [rationalPolynomialOfList_coeff]
    simp [h]
  | cons a as ih => simp [rationalPolynomialOfList_cons, ih]

theorem decode_hornerRationalPolynomial (coeffs : List ℕ) (x : ℕ) :
    decodeBudgetRational (hornerRationalCode (coeffs,x)) =
      (rationalPolynomialOfList (coeffs.map decodeBudgetRational)).eval (decodeBudgetRational x) := by
  rw [decode_hornerRationalCode, eval_rationalPolynomialOfList]

run_cmd do
  for declaration in #[``rationalPolynomialOfList_cons, ``eval_rationalPolynomialOfList,
      ``decode_hornerRationalPolynomial] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
