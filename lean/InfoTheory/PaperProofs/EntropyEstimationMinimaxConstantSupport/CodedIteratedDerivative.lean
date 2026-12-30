import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedDerivativePolynomial
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutablePolynomialDerivative

/-! Primitive-recursive coefficient codes for iterated polynomial derivatives. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedDerivativeList

def codedIteratedDerivative (p : List ℕ × ℕ) : List ℕ :=
  Nat.rec p.1 (fun _ cs => codedDerivativeList cs) p.2

theorem codedIteratedDerivative_primrec : Primrec codedIteratedDerivative := by
  have step : Primrec₂ (fun (_ : List ℕ × ℕ) (q : ℕ × List ℕ) => codedDerivativeList q.2) :=
    (codedDerivativeList_primrec.comp (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.nat_rec' Primrec.snd Primrec.fst step

theorem codedIteratedDerivative_correct (cs : List ℕ) (n : ℕ) :
    rationalPolynomialOfList ((codedIteratedDerivative (cs,n)).map decodeBudgetRational) =
      executablePolynomialIteratedDerivative (rationalPolynomialOfList (cs.map decodeBudgetRational)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rationalPolynomialOfList ((codedDerivativeList (codedIteratedDerivative (cs,n))).map decodeBudgetRational) = _
    rw [codedDerivativeList_correct, ih]
    exact (executablePolynomialDerivative_eq _).symm

run_cmd do
  for declaration in #[``codedIteratedDerivative_primrec, ``codedIteratedDerivative_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
