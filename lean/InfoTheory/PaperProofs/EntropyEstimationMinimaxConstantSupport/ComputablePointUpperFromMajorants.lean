import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedPointUpperAssembly
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFrequencyQuadrature
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedFiniteCosineError
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedPiBounds

/-! The point enclosure is computable once the two coefficient majorants are coded. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
attribute [local irreducible] codedFrequencyQuadrature codedFiniteCosineError codedFrequencyError
  codedPointUpperAssembly codedPiLower codedPiUpper

theorem computable_point_upper_from_majorants {α : Type*} [Primcodable α]
    (coeffs : α → List ℕ) (l u r N n k M D : α → ℕ)
    (hc : Computable coeffs) (hl : Computable l) (hu : Computable u) (hr : Computable r)
    (hN : Computable N) (hn : Computable n) (hk : Computable k)
    (hMcode : Computable M) (hDcode : Computable D)
    (hM : ∀ x, decodeBudgetRational (M x) = polynomialCoefficientMajorant
      (executableSpectrumPolynomial (decodeBudgetRational (l x)) (decodeBudgetRational (u x))
        (rationalPolynomialOfList ((coeffs x).map decodeBudgetRational))) (decodeBudgetRational (u x)))
    (hD : ∀ x, decodeBudgetRational (D x) = derivativeCoefficientMajorant
      (executableSpectrumPolynomial (decodeBudgetRational (l x)) (decodeBudgetRational (u x))
        (rationalPolynomialOfList ((coeffs x).map decodeBudgetRational))) (decodeBudgetRational (u x))) :
    ∃ result : α → ℕ, Computable result ∧ ∀ x,
      decodeBudgetRational (result x) = executablePointUpper
        (decodeBudgetRational (l x)) (decodeBudgetRational (u x)) (decodeBudgetRational (r x))
        ((coeffs x).map decodeBudgetRational) (N x) (n x) (k x) := by
  let data : α → List ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
    fun x => (coeffs x,(l x,(u x,(r x,(N x,n x)))))
  have hdata : Computable data := hc.pair (hl.pair (hu.pair (hr.pair (hN.pair hn))))
  let A : α → ℕ := fun x => codedFrequencyQuadrature (data x)
  let E : α → ℕ := fun x => codedFiniteCosineError (data x)
  have hA : Computable A := codedFrequencyQuadrature_primrec.to_comp.comp hdata
  have hE : Computable E := codedFiniteCosineError_primrec.to_comp.comp hdata
  let F : α → ℕ := fun x => codedFrequencyError (M x,(D x,(l x,(u x,(r x,(E x,N x))))))
  have hF : Computable F := codedFrequencyError_primrec.to_comp.comp
    (hMcode.pair (hDcode.pair (hl.pair (hu.pair (hr.pair (hE.pair hN))))))
  let lo : α → ℕ := fun x => codedPiLower (k x)
  let hi : α → ℕ := fun x => codedPiUpper (k x)
  have hlo : Computable lo := codedPiLower_primrec.to_comp.comp hk
  have hhi : Computable hi := codedPiUpper_primrec.to_comp.comp hk
  let result : α → ℕ := fun x => codedPointUpperAssembly (A x,(F x,(lo x,hi x)))
  refine ⟨result, codedPointUpperAssembly_primrec.to_comp.comp (hA.pair (hF.pair (hlo.pair hhi))), ?_⟩
  intro x
  apply codedPointUpperAssembly_matches
  · exact decode_codedFrequencyQuadrature (coeffs x) (l x) (u x) (r x) (N x) (n x)
  · rw [show F x = codedFrequencyError (M x,(D x,(l x,(u x,(r x,(E x,N x)))))) from rfl]
    rw [codedFrequencyError_matches _ _ _ _ _ _ _ _ (hM x) (hD x)]
    rw [show E x = codedFiniteCosineError (coeffs x,(l x,(u x,(r x,(N x,n x))))) from rfl]
    rw [decode_codedFiniteCosineError]
  · exact decode_codedPiLower (k x)
  · exact decode_codedPiUpper (k x)

run_cmd do
  for declaration in #[``computable_point_upper_from_majorants] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
