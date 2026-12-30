import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputablePointUpperFromMajorants
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedSpectrumCoefficients
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedDerivativeMajorant

/-! The paper's rational point enclosure has a computable natural code. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedSpectrumCoefficients codedCoefficientMajorant codedDerivativeMajorant

theorem computable_executablePointUpper {α : Type*} [Primcodable α]
    (coeffs : α → List ℕ) (l u r N n k : α → ℕ)
    (hc : Computable coeffs) (hl : Computable l) (hu : Computable u) (hr : Computable r)
    (hN : Computable N) (hn : Computable n) (hk : Computable k) :
    ∃ result : α → ℕ, Computable result ∧ ∀ x,
      decodeBudgetRational (result x) = executablePointUpper
        (decodeBudgetRational (l x)) (decodeBudgetRational (u x)) (decodeBudgetRational (r x))
        ((coeffs x).map decodeBudgetRational) (N x) (n x) (k x) := by
  let cs : α → List ℕ := fun x => codedSpectrumCoefficients (coeffs x,(l x,u x))
  have hcs : Computable cs := codedSpectrumCoefficients_primrec.to_comp.comp (hc.pair (hl.pair hu))
  let M : α → ℕ := fun x => codedCoefficientMajorant (cs x,u x)
  let D : α → ℕ := fun x => codedDerivativeMajorant (cs x,u x)
  have hM : Computable M := codedCoefficientMajorant_primrec.to_comp.comp (hcs.pair hu)
  have hD : Computable D := codedDerivativeMajorant_primrec.to_comp.comp (hcs.pair hu)
  apply computable_point_upper_from_majorants coeffs l u r N n k M D hc hl hu hr hN hn hk hM hD
  · intro x
    rw [show M x = codedCoefficientMajorant (codedSpectrumCoefficients (coeffs x,(l x,u x)),u x) from rfl]
    rw [decode_codedCoefficientMajorant, codedSpectrumCoefficients_correct]
  · intro x
    rw [show D x = codedDerivativeMajorant (codedSpectrumCoefficients (coeffs x,(l x,u x)),u x) from rfl]
    rw [decode_codedDerivativeMajorant, codedSpectrumCoefficients_correct]

run_cmd do
  for declaration in #[``computable_executablePointUpper] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
