import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeFinite
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighRateSlopeRegimes
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.PowerMonotonicity

/-! The printed cone results specialized to the proved finite-block estimate. -/

noncomputable section

open Filter Topology

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- Theorem 1 from the classical sphere projection law and the proved
finite-block comparison. -/
theorem theorem1_cone_pair_energy_of_coordinate_law
    (hSphere : ∀ n ≥ 6, SphericalCoordinateLaw n) {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    (0 ≤ Fminus R P ∧ Fminus R P ≤ Fplus R P ∧ Fplus R P ≤ P / 4) ∧
    (Gminus R P ≤ Fminus R P ∧
      Fminus R P ≤ Gminus R P + coneGapP (Fminus R P) R P ∧
      Gminus R P + coneGapP (Fminus R P) R P ≤ Gminus R P + coneGapUniv (Fminus R P) R) ∧
    (Gplus R P ≤ Fplus R P ∧
      Fplus R P ≤ Gplus R P + coneGapP (Fplus R P) R P ∧
      Gplus R P + coneGapP (Fplus R P) R P ≤ Gplus R P + coneGapUniv (Fplus R P) R) ∧
    ((R : EReal) ≤ psiP (Fminus R P) R P → Gminus R P = Fminus R P) ∧
    ((R : EReal) ≤ psiP (Fplus R P) R P → Gplus R P = Fplus R P) ∧
    (Fstar R ≤ Fminus R P → Gminus R P = Fminus R P) ∧
    (Fstar R ≤ Fplus R P → Gplus R P = Fplus R P) ∧
    (2 ≤ Fminus R P → Gminus R P = Fminus R P) ∧
    (2 ≤ Fplus R P → Gplus R P = Fplus R P) :=
  theorem1_cone_pair_energy (spherical_disintegration_input_of_coordinate_law hSphere) hP hR

/-- Corollary 1, including its operational branch certification. -/
theorem corollary1_branch_coverage_of_coordinate_law
    (hSphere : ∀ n ≥ 6, SphericalCoordinateLaw n) (hSG : ShannonGallagerInput) :
    (∀ {P : ℝ}, 0 < P →
      0 < Rcert P ∧ Rcert P ≤ Rx P ∧
      (∀ R : ℝ, 0 < R → R ≤ Rcert P →
        Gminus R P = Fminus R P ∧ Gplus R P = Fplus R P)) ∧
    (∃! Pcone : ℝ, 0 < Pcone ∧
      ∀ P : ℝ, 0 < P → (Rcert P = Rx P ↔ P ≤ Pcone)) ∧
    (∀ {P : ℝ}, 0 < P → 0 ≤ Rx P - Rcert P ∧ Rx P - Rcert P < Real.log 2) ∧
    Tendsto (fun P : ℝ => Rx P - Rcert P) atTop (𝓝 (Real.log 2)) :=
  corollary1_branch_coverage (spherical_disintegration_input_of_coordinate_law hSphere) hSG

/-- The cone sufficient cases of the slope comparison in Theorem 2(3). -/
theorem theorem2_slope_bound_sufficient_conditions_of_coordinate_law
    (hSphere : ∀ n ≥ 6, SphericalCoordinateLaw n)
    (hMarginal : ∀ n : ℕ, 3 ≤ n → UniformSphereMarginal n) (hSG : ShannonGallagerInput)
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (((R₂ : EReal) ≤ psiP (Fminus R₂ P) R₂ P ∨ 2 ≤ Fminus R₂ P ∨ R₂ = Rcrit P) →
      R₂ - R₁ ≤ Fminus R₁ P - Fminus R₂ P) ∧
    (((R₂ : EReal) ≤ psiP (Fplus R₂ P) R₂ P ∨ 2 ≤ Fplus R₂ P ∨ R₂ = Rcrit P) →
      R₂ - R₁ ≤ Fplus R₁ P - Fplus R₂ P) :=
  theorem2_slope_bound_sufficient_conditions hMarginal hSG
    (spherical_disintegration_input_of_coordinate_law hSphere) hP hR₁ hR₁₂

/-- The two-sided power comparison and certificate persistence in
Theorem 3(3). -/
theorem theorem3_power_sandwich_of_coordinate_law
    (hSphere : ∀ n ≥ 6, SphericalCoordinateLaw n) (hIso : GaussianIsoperimetricEnlargement)
    {R P₁ P₂ : ℝ} (hR : 0 < R) (hP₁ : 0 < P₁) (hP₁₂ : P₁ ≤ P₂) :
    ((R : EReal) ≤ psiP (Fminus R P₁) R P₁ →
      (R : EReal) ≤ psiP (Fminus R P₂) R P₂ ∧
      0 ≤ Fminus R P₂ / P₂ - Fminus R P₁ / P₁ ∧
      Fminus R P₂ / P₂ - Fminus R P₁ / P₁ ≤ R * (1 / P₁ - 1 / P₂)) ∧
    ((R : EReal) ≤ psiP (Fplus R P₁) R P₁ →
      (R : EReal) ≤ psiP (Fplus R P₂) R P₂ ∧
      0 ≤ Fplus R P₂ / P₂ - Fplus R P₁ / P₁ ∧
      Fplus R P₂ / P₂ - Fplus R P₁ / P₁ ≤ R * (1 / P₁ - 1 / P₂)) :=
  theorem3_power_sandwich (spherical_disintegration_input_of_coordinate_law hSphere) hIso
    hR hP₁ hP₁₂

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
