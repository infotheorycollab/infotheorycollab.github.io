import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialEncoding

/-! Executable rational-polynomial operations and their algebraic meaning. -/
open Polynomial Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalPolynomialMul (p q : ℚ[X]) : ℚ[X] :=
  ⟨{ support := ((p.support.product q.support).image (fun ij => ij.1+ij.2)).filter
       (fun n => (∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1 * q.coeff ij.2) ≠ 0)
     toFun := fun n => ∑ ij ∈ Finset.antidiagonal n, p.coeff ij.1 * q.coeff ij.2
     mem_support_toFun := by
       intro n
       simp only [Finset.mem_filter]
       constructor
       · exact fun h => h.2
       · intro hn
         obtain ⟨ij, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
         have hp : p.coeff ij.1 ≠ 0 := (mul_ne_zero_iff.mp hne).1
         have hq : q.coeff ij.2 ≠ 0 := (mul_ne_zero_iff.mp hne).2
         exact ⟨Finset.mem_image.mpr ⟨ij, Finset.mem_product.mpr
           ⟨Polynomial.mem_support_iff.mpr hp, Polynomial.mem_support_iff.mpr hq⟩,
           Finset.mem_antidiagonal.mp hij⟩, hn⟩ }⟩

theorem rationalPolynomialMul_eq (p q : ℚ[X]) : rationalPolynomialMul p q = p*q := by
  ext n
  exact (Polynomial.coeff_mul p q n).symm


def rationalPolynomialPow (p : ℚ[X]) : ℕ → ℚ[X]
  | 0 => rationalPolynomialOfList [1]
  | n+1 => rationalPolynomialMul (rationalPolynomialPow p n) p

theorem rationalPolynomialOfList_one : rationalPolynomialOfList [1] = (1 : ℚ[X]) := by
  ext n
  cases n with
  | zero => simp [rationalPolynomialOfList_coeff]
  | succ n => simp [rationalPolynomialOfList_coeff, AddMonoidAlgebra.one_def]

theorem rationalPolynomialPow_eq (p : ℚ[X]) (n : ℕ) : rationalPolynomialPow p n = p^n := by
  induction n with
  | zero => simp [rationalPolynomialPow, rationalPolynomialOfList_one]
  | succ n ih => simp [rationalPolynomialPow, rationalPolynomialMul_eq, ih, pow_succ]

theorem rationalPolynomialOfList_linear (l : ℚ) : rationalPolynomialOfList [-l, 1] = X-C l := by
  ext n
  cases n with
  | zero => simp [rationalPolynomialOfList_coeff]
  | succ n => cases n with
    | zero => simp [rationalPolynomialOfList_coeff]
    | succ n => simp [rationalPolynomialOfList_coeff, Polynomial.coeff_X]

def executableSpectrumPolynomial (l u : ℚ) (q : ℚ[X]) : ℚ[X] :=
  rationalPolynomialMul (rationalPolynomialMul
    (rationalPolynomialPow (rationalPolynomialOfList [-l, 1]) 6)
    (rationalPolynomialPow (rationalPolynomialOfList [-u, 1]) 6)) q

theorem executableSpectrumPolynomial_eq (l u : ℚ) (q : ℚ[X]) :
    executableSpectrumPolynomial l u q = computableSpectrumPolynomial l u q := by
  simp [executableSpectrumPolynomial, computableSpectrumPolynomial, rationalPolynomialMul_eq,
    rationalPolynomialPow_eq, rationalPolynomialOfList_linear]

run_cmd do
  for declaration in #[``rationalPolynomialMul, ``rationalPolynomialMul_eq, ``rationalPolynomialPow, ``rationalPolynomialPow_eq, ``rationalPolynomialOfList_linear, ``executableSpectrumPolynomial, ``executableSpectrumPolynomial_eq] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
