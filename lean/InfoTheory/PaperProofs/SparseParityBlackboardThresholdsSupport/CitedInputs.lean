import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FiniteLaw

/-! External published theorems cited in the manuscript, packaged as explicit
hypothesis structures (zero custom axioms). -/

open Finset Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- The Boolean-cube Fourier coefficient of an indicator `1_A` under the uniform
distribution on `Fin n → Bool`, i.e., `2⁻ⁿ ∑_{x ∈ A} χ_S(x)`. -/
def indicatorFourierCoeff {n : ℕ} (A : Finset (Fin n → Bool)) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 : ℝ)^n) * ∑ x ∈ A, walsh S x

/-- Bonami--Beckner `(1 + z, 2)` hypercontractivity on the Boolean cube
(Bonami 1970, Beckner 1975, O'Donnell 2014 Ch. 9) applied to indicator functions:
for any nonempty `A ⊆ {-1, +1}^n` of uniform mass `p = 2⁻ⁿ |A| > 0` and any `z ∈ (0, 1]`,
`‖T_{√z} 1_A‖₂² = ∑_{S ⊆ [n]} z^|S| (1_A)^(S)² ≤ ‖1_A‖_{1+z}² = p^{2/(1+z)}`. -/
structure BonamiBecknerHyp : Prop where
  hypercontractive :
    ∀ {n : ℕ} (A : Finset (Fin n → Bool)) {z : ℝ},
      A.Nonempty → z ∈ Set.Ioc (0 : ℝ) 1 →
      ∑ S : Finset (Fin n), z ^ S.card * indicatorFourierCoeff A S ^ 2 ≤
        ((A.card : ℝ) / (2 : ℝ) ^ n) ^ (2 / (1 + z))

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
