import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessKKT

/-! Support and total mass of the two actual channel measures. -/

open scoped BigOperators ENNReal
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_channel_measures (hρ : DigammaInfDivInput) {lam₀ A : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : 1 ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A) :
    let B := A + lam₀
    let μ₁ := rhoBulk hρ lam₀ B
    let μ₂ := opt.rescaledInput
    (∀ᵐ u ∂μ₁, u ∈ Icc 0 B) ∧ (∀ᵐ u ∂μ₂, u ∈ Icc 0 B) ∧
      (μ₁ univ).toReal + (μ₂ univ).toReal ≤ 260 * B := by
  intro B μ₁ μ₂
  have h₁ : ∀ᵐ u ∂μ₁, u ∈ Icc lam₀ B := by
    dsimp only [μ₁]
    rw [rhoBulk, ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ hu => hu
  have h₂ : ∀ᵐ u ∂μ₂, u ∈ Icc 0 B := by
    rw [ae_iff]
    change opt.rescaledInput (Icc 0 B)ᶜ = 0
    unfold ShamaiOptimizer.rescaledInput
    have haux (s : Finset (Fin opt.k)) :
        (∑ i ∈ s, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) •
           Measure.dirac (opt.pts i + lam₀)) (Icc 0 B)ᶜ = 0 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Measure.coe_add, Pi.add_apply, ih, add_zero,
          Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ measurableSet_Icc.compl]
        have hmem : opt.pts a + lam₀ ∈ Icc (0 : ℝ) B :=
          ⟨add_nonneg (opt.pts_mem a).1 hlam, add_le_add (opt.pts_mem a).2 le_rfl⟩
        rw [indicator_of_notMem (by simpa only [mem_compl_iff, not_not] using hmem), mul_zero]
    exact haux Finset.univ
  have hB₁ : 1 ≤ B := hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hb := mul_le_mul_of_nonneg_right hB₁ hB₀
  have hroot : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨hB₀, by
    simpa only [one_mul, pow_two] using hb⟩
  refine ⟨h₁.mono fun _ hu => ⟨hlam.trans hu.1, hu.2⟩, h₂, ?_⟩
  have h₁M := rhoBulk_univ_le hρ hlam hB
  have h₂M := rescaledInput_univ_le hlam hA hB opt
  change (μ₁ univ).toReal ≤ 240 * Real.sqrt B at h₁M
  change (μ₂ univ).toReal ≤ 12 * Real.sqrt B at h₂M
  linarith only [h₁M, h₂M, hroot, hB₁]

run_cmd do
  let result := ``fractional_channel_measures
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
