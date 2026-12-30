import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic

/-! Executable formal derivatives of rational polynomials. -/
open Polynomial Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def executablePolynomialDerivative (p : ℚ[X]) : ℚ[X] :=
  ⟨{ support := (p.support.image (fun i => i-1)).filter (fun n => p.coeff (n+1)*(n+1) ≠ 0)
     toFun := fun n => p.coeff (n+1)*(n+1)
     mem_support_toFun := by
       intro n
       simp only [Finset.mem_filter]
       constructor
       · exact fun h => h.2
       · intro hn
         have hp : p.coeff (n+1) ≠ 0 := (mul_ne_zero_iff.mp hn).1
         exact ⟨Finset.mem_image.mpr ⟨n+1, Polynomial.mem_support_iff.mpr hp, by omega⟩, hn⟩ }⟩

theorem executablePolynomialDerivative_eq (p : ℚ[X]) : executablePolynomialDerivative p = p.derivative := by
  ext n
  exact (Polynomial.coeff_derivative p n).symm

def executablePolynomialIteratedDerivative (p : ℚ[X]) : ℕ → ℚ[X]
  | 0 => p
  | n+1 => executablePolynomialDerivative (executablePolynomialIteratedDerivative p n)

theorem executablePolynomialIteratedDerivative_eq (p : ℚ[X]) (n : ℕ) :
    executablePolynomialIteratedDerivative p n = (Polynomial.derivative^[n]) p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [executablePolynomialIteratedDerivative, executablePolynomialDerivative_eq,
      ih, Function.iterate_succ_apply']

run_cmd do
  for declaration in #[``executablePolynomialDerivative, ``executablePolynomialDerivative_eq,
      ``executablePolynomialIteratedDerivative, ``executablePolynomialIteratedDerivative_eq] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
