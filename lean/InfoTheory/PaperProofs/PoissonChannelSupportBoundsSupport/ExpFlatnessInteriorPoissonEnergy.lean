import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorEnergyClosing
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainderAssembly
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessWeightedKKT

/-! Closing the weighted Poisson energy for the actual capacity optimizer. -/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_weighted_poisson_energy (hρ : DigammaInfDivInput)
    {lam₀ a b : ℝ} (hlam : 0 ≤ lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ B₀ M κ : ℝ, 1 ≤ B₀ ∧ 0 < M ∧ 0 < κ ∧
      ∀ {A : ℝ} (hA : 1 ≤ A) (hB : B₀ ≤ A + lam₀) (opt : ShamaiOptimizer lam₀ A)
        {χ : ℝ → ℝ} (hχ : Measurable χ) {U : ℝ} (hU : 0 ≤ U)
        {η : ℕ → ℝ} (hη : ∀ y, 0 < η y),
        let B := A + lam₀
        let ρ := rhoBulk hρ lam₀ B
        let ν := opt.rescaledInput
        let Wm := fun y => Real.sqrt (η y * centralBinomWeight y) *
          ((∫ u, poissonPmf u y ∂ρ) - ∫ u, poissonPmf u y ∂ν)
        let Wp := fun y => Real.sqrt (centralBinomWeight y / η y) *
          ((∫ u, χ u * poissonPmf u y ∂ρ) - ∫ u, χ u * poissonPmf u y ∂ν)
        (∀ u ∈ Icc 0 B, 0 ≤ χ u ∧ χ u ≤ U) →
        (∀ u ∈ Icc 0 B, χ u * Real.exp (-u) ≤ 1) →
        (∀ y : ℕ, a * B ≤ (y : ℝ) → (y : ℝ) ≤ b * B → η y ≤ Real.exp (κ * B)) →
        (∀ y : ℕ, (y : ℝ) ≤ 4 * B → ¬ (a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B) → η y ≤ 2) →
        (∀ y : ℕ, 4 * B < (y : ℝ) → η y ≤ Real.exp (-(y : ℝ) / 4)) →
        ∀ {F C₁ C₂ : ℝ}, 0 ≤ C₁ → 0 ≤ C₂ →
          Summable (fun y => Wp y ^ 2) →
          (∑' y, Wm y ^ 2) ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F ^ 2 + C₂ →
          (∑' y, Wp y ^ 2) ≤ (5 / 4 : ℝ) * Real.sqrt (4 * Real.pi) * F ^ 2 + C₂ →
          (89 / 100 : ℝ) * Real.sqrt (4 * Real.pi) * F ^ 2 - C₁ ≤ (∑' y, Wm y * Wp y) →
          let C := c₀ * (12 * Real.sqrt B) + C₁ + C₂ + 10 * (c₀ * (M * B ^ (5 / 2 : ℝ))) ^ 2
          Summable (fun y => Wm y ^ 2) ∧
            (∑' y, Wm y ^ 2) ≤ 4 * C ∧ (∑' y, Wp y ^ 2) ≤ 4 * C ∧ F ^ 2 ≤ 2 * C := by
  obtain ⟨B₀, M, κ, hB₀, hM, hκ, hrem⟩ :=
    weighted_poisson_kkt_remainder_norm hρ hlam ha hab hb
  refine ⟨B₀, M, κ, hB₀, hM, hκ, ?_⟩
  intro A hA hB opt χ hχ U hU η hη B ρ ν Wm Wp hχ₀ hχexp hbulk hbdry hhigh
    F C₁ C₂ hC₁ hC₂ hWp hm hp hlow C
  let R := fun y => Real.sqrt (η y / centralBinomWeight y) * opt.logRatio y + c₀⁻¹ * Wm y
  obtain ⟨hWm, hR, hRnorm⟩ := hrem hA hB opt η hη hbulk hbdry hhigh
  let WmNorm := Real.sqrt (∑' y, Wm y ^ 2)
  let WpNorm := Real.sqrt (∑' y, Wp y ^ 2)
  let RNorm := Real.sqrt (∑' y, R y ^ 2)
  have hm_sq : WmNorm ^ 2 = ∑' y, Wm y ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hp_sq : WpNorm ^ 2 = ∑' y, Wp y ^ 2 := Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hc : 0 < c₀ := by unfold c₀; positivity
  have h := weighted_poisson_kkt_inner_upper hρ hlam hA opt hχ hU hχ₀ hχexp hη hWm hWp hR
  change (∑' y, Wm y * Wp y) ≤ c₀ * (RNorm * WpNorm + (ν univ).toReal) at h
  have hmass : (ν univ).toReal ≤ 12 * Real.sqrt B :=
    rescaledInput_univ_le hlam (zero_lt_one.trans_le hA) (hB₀.trans hB) opt
  have hupper : (∑' y, Wm y * Wp y) ≤ (1 / 10 : ℝ) * WmNorm ^ 2 +
      c₀ * RNorm * (WmNorm + WpNorm) + c₀ * (12 * Real.sqrt B) := by
    have h₁ := mul_le_mul_of_nonneg_left hmass hc.le
    have h₂ : 0 ≤ c₀ * RNorm * WmNorm := by dsimp only [RNorm, WmNorm]; positivity
    nlinarith only [h, h₁, h₂, sq_nonneg WmNorm]
  rw [← hm_sq] at hm
  rw [← hp_sq] at hp
  have hclose := fractional_kkt_energy_closing (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by positivity : 0 ≤ c₀ * (12 * Real.sqrt B)) hC₁ hC₂ hupper hRnorm hm hp hlow
  rw [hm_sq, hp_sq] at hclose
  exact ⟨hWm, hclose⟩

run_cmd do
  let result := ``fractional_weighted_poisson_energy
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
