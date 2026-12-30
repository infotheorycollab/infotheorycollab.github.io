import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorCountExtraction
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorMatchedWeight
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorReferenceRestore
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRemainder

/-! Extracting the actual Poisson output flatness from the weighted norm. -/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

theorem fractional_poisson_count_closing (hρ : DigammaInfDivInput)
    {lam₀ A a b p d α ε C : ℝ} (opt : ShamaiOptimizer lam₀ A)
    (hB : 1 ≤ A + lam₀) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (hp : b < p)
    (hd : d ≤ a) (hα : 0 < α) (hε : 0 < ε) (hC : 0 ≤ C)
    (hheight : ε ≤ fractionalGammaHeight p a b) {D Δ : ℝ} :
    let B := A + lam₀
    let k := Nat.floor (α * B ^ (1 / 3 : ℝ))
    let γ := fractionalGammaScale a B k
    let η := fractionalMatchedOutputWeight d p a B k
    let qB (y : ℕ) := ∫ u, poissonPmf u y ∂rhoBulk hρ lam₀ B
    let I := (Finset.range (Nat.floor (b * B) + 1)).filter (fun y : ℕ => a * B ≤ (y : ℝ))
    let c := ε * α / 2
    25 ≤ a * B → 2 ≤ α * B ^ (1 / 3 : ℝ) → 2 ≤ ε * (α * B ^ (1 / 3 : ℝ)) →
    γ ≤ 1 →
    (∀ y ∈ I, 2 * k ≤ y ∧
      (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) +
        (y : ℝ) * γ ^ 2 ≤ 1) →
    (∀ y ∈ I, qOut hρ lam₀ B y ≤ D * Real.exp (-Δ * B)) →
    c * B ^ (1 / 3 : ℝ) ≤ 2 * Δ * B →
    Summable (fun y => (Real.sqrt (η y * centralBinomWeight y) * (qB y - opt.rescaledQ y)) ^ 2) →
    (∑' y, (Real.sqrt (η y * centralBinomWeight y) * (qB y - opt.rescaledQ y)) ^ 2) ≤ C * B ^ 5 →
    (∑ y ∈ I, (opt.rescaledQ y - digammaWeight y) ^ 2) ≤
      (2 * (C / ((1 / 2 : ℝ) * Real.sqrt a)) + 4 * D ^ 2) *
        B ^ (9 / 2 : ℝ) * Real.exp (-(c * B ^ (1 / 3 : ℝ))) := by
  intro B k γ η qB I c h25 horder hlarge hγ herr href hdecay hsum hnorm
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hb₀ : 0 < b := ha.trans_le hab
  have hband (y : ℕ) (hy : y ∈ I) : a * B ≤ (y : ℝ) ∧ (y : ℝ) ≤ b * B := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
    exact ⟨h2, (Nat.le_floor_iff (mul_nonneg hb₀.le hB₀.le)).mp
      (Nat.le_of_lt_succ (Finset.mem_range.mp h1))⟩
  have hγ₀ : 0 < γ := by
    have hk : (2 : ℕ) ≤ k := Nat.le_floor (by simpa using horder)
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    dsimp only [γ, fractionalGammaScale]
    positivity
  have hW (y : ℕ) (hy : y ∈ I) :
      (Real.sqrt (η y * centralBinomWeight y) * (qB y - opt.rescaledQ y)) ^ 2 =
        gammaOutputWeight (fractionalGammaNorm p a B k) γ k y *
          centralBinomWeight y * (opt.rescaledQ y - qB y) ^ 2 := by
    obtain ⟨hyl, hyr⟩ := hband y hy
    have h1 := (mul_le_mul_of_nonneg_right hd hB₀.le).trans hyl
    have h2 : (y : ℝ) ≤ 4 * B :=
      hyr.trans (mul_le_mul_of_nonneg_right (by linarith only [hb]) hB₀.le)
    have hη : η y = gammaOutputWeight (fractionalGammaNorm p a B k) γ k y :=
      by simp [η, γ, fractionalMatchedOutputWeight, not_lt.mpr h1, h2]
    have hpos := gammaOutputWeight_pos (fractionalGammaNorm_pos (θ := a)
      (hb₀.trans hp) hB₀ k) hγ₀ (by linarith only [hγ]) k y
    rw [hη, mul_pow, Real.sq_sqrt (mul_nonneg hpos.le (centralBinomWeight_pos y).le)]
    ring
  have henergy : (∑ y ∈ I, gammaOutputWeight (fractionalGammaNorm p a B k) γ k y *
      centralBinomWeight y * (opt.rescaledQ y - qB y) ^ 2) ≤ C * B ^ 5 := by
    rw [Finset.sum_congr rfl (fun y hy => (hW y hy).symm)]
    exact (hsum.sum_le_tsum I fun _ _ => sq_nonneg _).trans hnorm
  have hflat := fractional_count_flatness_from_gamma_energy hB₀ ha hab hp hα hε hC
    hheight h25 horder hlarge hband hγ herr henergy
  exact fractional_flatness_restore_reference hρ opt hB
    (fun y hy => (hband y hy).2.trans (mul_le_of_le_one_left hB₀.le hb.le))
    hdecay href hflat

run_cmd do
  let result := ``fractional_poisson_count_closing
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
