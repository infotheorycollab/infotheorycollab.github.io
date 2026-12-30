import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlgebraicActualComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonActualCovariance

/-! The strict covariance and service comparisons persist in an open
neighborhood of the entire stable symmetric manifold for each arrival family. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Set

theorem algebraic_canonical_five_dimensional_sign_neighborhood (law : ArrivalLaw) :
    let F := alohaAlgebraicArrivalFamily law
    ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧
      (∀ θ : alohaPositiveStableRectangle, θ.1 1 = θ.1 2 → θ.1 3 = θ.1 4 → θ.1 ∈ U) ∧
      ∀ v ∈ U, ∃ hv : v ∈ alohaPositiveStableRectangle,
        let Q := alohaRectangleQuadrants F F ⟨v,hv⟩
        0 < Q.covI2I3 ∧ Q.mu1 < (alohaRectangleParams ⟨v,hv⟩).mu1Ind := by
  apply aloha_canonical_five_dimensional_sign_neighborhood
  intro θ hp hl
  obtain ⟨_, _, _, _, _, _, hcov, _⟩ :=
    symmetric_algebraic_actual_comparison law (alohaRectangleParams θ)
      hp.symm hl.symm θ.2.2.2.2.2.2.1 θ.2.2.2.2.2.2.2
  exact hcov

/-- The three i.i.d. arrival families indexed by their common law. -/
noncomputable def alohaSymmetricArrivalFamily : SymmetricArrivalLaw → AlohaArrivalFamily
  | .poisson => alohaPoissonFamily
  | .bernoulli => alohaAlgebraicArrivalFamily .bernoulli
  | .geometric => alohaAlgebraicArrivalFamily .geometric

theorem symmetric_canonical_five_dimensional_sign_neighborhood (law : SymmetricArrivalLaw) :
    let F := alohaSymmetricArrivalFamily law
    ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧
      (∀ θ : alohaPositiveStableRectangle, θ.1 1 = θ.1 2 → θ.1 3 = θ.1 4 → θ.1 ∈ U) ∧
      ∀ v ∈ U, ∃ hv : v ∈ alohaPositiveStableRectangle,
        let Q := alohaRectangleQuadrants F F ⟨v,hv⟩
        0 < Q.covI2I3 ∧ Q.mu1 < (alohaRectangleParams ⟨v,hv⟩).mu1Ind := by
  cases law with
  | poisson => exact poisson_canonical_five_dimensional_sign_neighborhood
  | bernoulli => exact algebraic_canonical_five_dimensional_sign_neighborhood .bernoulli
  | geometric => exact algebraic_canonical_five_dimensional_sign_neighborhood .geometric

open Lean Elab Command in
run_cmd do
  for n in [``algebraic_canonical_five_dimensional_sign_neighborhood, ``alohaSymmetricArrivalFamily,
      ``symmetric_canonical_five_dimensional_sign_neighborhood] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
