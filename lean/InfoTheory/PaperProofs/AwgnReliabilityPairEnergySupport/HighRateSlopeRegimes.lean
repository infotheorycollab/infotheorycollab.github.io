import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.HighRatePhase

/-! Equality on the cutoff line and the sufficient conditions for the slope bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- On any positive-rate interval where the upper reliability exponent agrees
with the cutoff-rate line, both conventions for reliability and pair energy
agree with that line. This applies to the cited exact random-coding window. -/
theorem theorem2_cutoff_line_agreement
    (hSphere : ∀ n : ℕ, 3 ≤ n → UniformSphereMarginal n)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R) (hCutoff : Fplus R P = R0_var P - R) :
    Gminus R P = R0_var P - R ∧ Gplus R P = R0_var P - R ∧
      Fminus R P = R0_var P - R ∧ Fplus R P = R0_var P - R := by
  have hg := Gminus_ge_R0_sub hSphere hR hP
  have hgmp := Gminus_le_Gplus hR hP
  have hgm := Gminus_le_Fminus hR hP
  have hgp := Gplus_le_Fplus hR hP
  have hf := Fminus_le_Fplus hR hP
  exact ⟨by linarith, by linarith, by linarith, hCutoff⟩

/-- The two sufficient cone conditions and the critical-rate case in
Theorem 2(3). The cone conditions use the finite-block shell estimate. -/
theorem theorem2_slope_bound_sufficient_conditions
    (hSphere : ∀ n : ℕ, 3 ≤ n → UniformSphereMarginal n)
    (hSG : ShannonGallagerInput) (hShell : SphericalDisintegrationInput)
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (((R₂ : EReal) ≤ psiP (Fminus R₂ P) R₂ P ∨ 2 ≤ Fminus R₂ P ∨ R₂ = Rcrit P) →
      R₂ - R₁ ≤ Fminus R₁ P - Fminus R₂ P) ∧
    (((R₂ : EReal) ≤ psiP (Fplus R₂ P) R₂ P ∨ 2 ≤ Fplus R₂ P ∨ R₂ = Rcrit P) →
      R₂ - R₁ ≤ Fplus R₁ P - Fplus R₂ P) := by
  have hCone := theorem1_cone_pair_energy hShell hP (hR₁.trans hR₁₂)
  have hCrit := (theorem2_high_rate_phase hSphere hSG hP).2.1
  have hSlope := theorem2_slope_bound hP hR₁ hR₁₂
  constructor
  · rintro (h | h | rfl)
    · exact hSlope.1 (hCone.2.2.2.1 h)
    · exact hSlope.1 (hCone.2.2.2.2.2.2.2.1 h)
    · exact hSlope.1 (hCrit.1.trans hCrit.2.2.1.symm)
  · rintro (h | h | rfl)
    · exact hSlope.2 (hCone.2.2.2.2.1 h)
    · exact hSlope.2 (hCone.2.2.2.2.2.2.2.2 h)
    · exact hSlope.2 (hCrit.2.1.trans hCrit.2.2.2.symm)

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
