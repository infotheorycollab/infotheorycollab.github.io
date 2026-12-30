import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.GaussianSingleRowPayoff
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowMarginCoordinates
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowOrientation
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowPriceBounds

/-! A finite dual maximizer set for every nonzero real two-by-two channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set

private theorem oriented_optimal_finite_price {a₁ a₂ : Fin 2 → ℝ} (h₁ : a₁ ≠ 0)
    (h₂ : a₂ ≠ 0) (hdot : 0 ≤ rowReadout a₁ a₂) {P : ℝ} (hP : 0 < P)
    {μ : ProbabilityMeasure (Fin 2 → ℝ)} (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    ∃ price > 0, GaussianPowerSupergradient ![a₁, a₂] P price ∧
      let F := twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price
      {x | ∀ y, F y ≤ F x}.Finite := by
  obtain ⟨price, hprice₀, hprice⟩ := gaussianMimoCapacity_has_supergradient ![a₁, a₂] hP
  obtain ⟨_, _, _, _, hell, hpell⟩ :=
    twoRow_exact_positive_price_bound h₁ h₂ hdot hP hprice₀ hprice hμ hC
  have hp := hell.trans_le hpell
  exact ⟨price, hp, hprice, finite_twoDualMaximizers_optimal h₁ hdot hP.le hp hprice hμ hC⟩

private theorem logOdds_neg (r : ℝ) : logOdds (-r) = -logOdds r := by
  simp only [logOdds, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem twoRow_optimal_finite_price {a₁ a₂ : Fin 2 → ℝ} (hne : a₁ ≠ 0 ∨ a₂ ≠ 0)
    {P : ℝ} (hP : 0 < P) {μ : ProbabilityMeasure (Fin 2 → ℝ)}
    (hμ : μ ∈ powerFeasible 2 P)
    (hC : gaussianMimoInformation ![a₁, a₂] μ = gaussianMimoCapacity ![a₁, a₂] P) :
    ∃ price > 0, GaussianPowerSupergradient ![a₁, a₂] P price ∧
      let F := twoDualPayoff a₁ a₂ (logOdds (twoOutputCorrelation a₁ a₂ μ)) price
      let S := {x | ∀ y, F y ≤ F x}
      S.Finite ∧
        (a₂ = 0 → S = {(sqrt P / sqrt (inputPower a₁)) • a₁,
          -((sqrt P / sqrt (inputPower a₁)) • a₁)}) ∧
        (a₁ = 0 → S = {(sqrt P / sqrt (inputPower a₂)) • a₂,
          -((sqrt P / sqrt (inputPower a₂)) • a₂)}) := by
  have hzero : logOdds 0 = 0 := by simp [logOdds]
  by_cases h₁ : a₁ = 0
  · subst a₁
    have h₂ := hne.resolve_left (fun h => h rfl)
    have hC' : gaussianMimoInformation ![a₂, 0] μ = gaussianMimoCapacity ![a₂, 0] P := by
      simpa only [gaussianMimoInformation_swapRows a₂ 0, gaussianMimoCapacity_swapRows a₂ 0] using hC
    obtain ⟨price, hp, hprice, hS, _⟩ := zeroSecondRow_optimal_support h₂ hP hμ hC'
    refine ⟨price, hp, ?_, ?_⟩
    · simpa only [GaussianPowerSupergradient, gaussianMimoCapacity_swapRows a₂ 0] using hprice
    · dsimp only
      simp_rw [twoOutputCorrelation_swapRows a₂ 0, twoOutputCorrelation_zero_second, hzero,
        twoDualPayoff_swapRows a₂ 0, hS]
      exact ⟨(Set.finite_singleton _).insert _, fun h => (h₂ h).elim, fun _ => True.intro⟩
  by_cases h₂ : a₂ = 0
  · subst a₂
    obtain ⟨price, hp, hprice, hS, _⟩ := zeroSecondRow_optimal_support h₁ hP hμ hC
    refine ⟨price, hp, hprice, ?_⟩
    dsimp only
    simp_rw [twoOutputCorrelation_zero_second, hzero, hS]
    exact ⟨(Set.finite_singleton _).insert _, fun _ => True.intro, fun h => (h₁ h).elim⟩
  by_cases hdot : 0 ≤ rowReadout a₁ a₂
  · obtain ⟨price, hp, hprice, hS⟩ := oriented_optimal_finite_price h₁ h₂ hdot hP hμ hC
    exact ⟨price, hp, hprice, hS, fun h => (h₂ h).elim, fun h => (h₁ h).elim⟩
  have hdot' : 0 ≤ rowReadout a₁ (-a₂) := by
    rw [rowReadout_neg]
    exact neg_nonneg.mpr (le_of_not_ge hdot)
  have hC' : gaussianMimoInformation ![a₁, -a₂] μ = gaussianMimoCapacity ![a₁, -a₂] P := by
    simpa only [gaussianMimoInformation_flipSecond, gaussianMimoCapacity_flipSecond] using hC
  obtain ⟨price, hp, hprice, hS⟩ :=
    oriented_optimal_finite_price h₁ (neg_ne_zero.mpr h₂) hdot' hP hμ hC'
  refine ⟨price, hp, ?_, ?_, fun h => (h₂ h).elim, fun h => (h₁ h).elim⟩
  · simpa only [GaussianPowerSupergradient, gaussianMimoCapacity_flipSecond] using hprice
  · simpa only [twoOutputCorrelation_flipSecond, logOdds_neg, twoDualPayoff_flipSecond] using hS

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let result := ``twoRow_optimal_finite_price
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
