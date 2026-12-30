import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLinearPolynomialIdentity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialArithmetic

/-! Exact primitive-recursive coefficient lists for endpoint-cancelled spectra. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedLinearMultiply

def codedIterateLinear (p : List ℕ × (ℕ × ℕ)) : List ℕ :=
  Nat.rec p.1 (fun _ cs => codedLinearMultiply (cs,p.2.1)) p.2.2

theorem codedIterateLinear_primrec : Primrec codedIterateLinear := by
  have step : Primrec₂ (fun (p : List ℕ × (ℕ × ℕ)) (q : ℕ × List ℕ) =>
      codedLinearMultiply (q.2,p.2.1)) :=
    (codedLinearMultiply_primrec.comp ((Primrec.snd.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact Primrec.nat_rec' (Primrec.snd.comp Primrec.snd) Primrec.fst step

theorem codedIterateLinear_correct (cs : List ℕ) (l n : ℕ) :
    rationalPolynomialOfList ((codedIterateLinear (cs,(l,n))).map decodeBudgetRational) =
      (X-C (decodeBudgetRational l))^n * rationalPolynomialOfList (cs.map decodeBudgetRational) := by
  induction n with
  | zero => simp [codedIterateLinear]
  | succ n ih =>
    change rationalPolynomialOfList ((codedLinearMultiply (codedIterateLinear (cs,(l,n)),l)).map decodeBudgetRational) = _
    rw [codedLinearMultiply_correct, ih, pow_succ]
    ring

def codedSpectrumCoefficients (p : List ℕ × (ℕ × ℕ)) : List ℕ :=
  let cs := codedIterateLinear (p.1,(p.2.1,6))
  codedIterateLinear (cs,(p.2.2,6))

theorem codedSpectrumCoefficients_primrec : Primrec codedSpectrumCoefficients := by
  let α := List ℕ × (ℕ × ℕ)
  have hc : Primrec (fun p : α => p.1) := Primrec.fst
  have hl : Primrec (fun p : α => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : α => p.2.2) := Primrec.snd.comp Primrec.snd
  have hleft := codedIterateLinear_primrec.comp (hc.pair (hl.pair (Primrec.const 6)))
  exact codedIterateLinear_primrec.comp (hleft.pair (hu.pair (Primrec.const 6)))

theorem codedSpectrumCoefficients_correct (cs : List ℕ) (l u : ℕ) :
    rationalPolynomialOfList ((codedSpectrumCoefficients (cs,(l,u))).map decodeBudgetRational) =
      executableSpectrumPolynomial (decodeBudgetRational l) (decodeBudgetRational u)
        (rationalPolynomialOfList (cs.map decodeBudgetRational)) := by
  rw [codedSpectrumCoefficients, codedIterateLinear_correct, codedIterateLinear_correct]
  simp [executableSpectrumPolynomial, rationalPolynomialMul_eq, rationalPolynomialPow_eq,
    rationalPolynomialOfList_linear]
  ring

run_cmd do
  for declaration in #[``codedIterateLinear_primrec, ``codedIterateLinear_correct,
      ``codedSpectrumCoefficients_primrec, ``codedSpectrumCoefficients_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
