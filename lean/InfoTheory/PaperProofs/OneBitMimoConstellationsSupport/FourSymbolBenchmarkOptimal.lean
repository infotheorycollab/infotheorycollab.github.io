import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkBounds

/-! Exact KKT equality and two-orbit comparison for the benchmark channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real MeasureTheory

/-- At the two support points the optimal dual bound is attained. Their
weighted mean yields the dual expression at the true output correlation. -/
theorem optimal_pair_identity {μ : ProbabilityMeasure (Fin 2 → ℝ)}
    (hμ : μ ∈ powerFeasible 2 16)
    (hC : gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16)
    {w x y z t : ℝ} (hx : preimage 1 x y ∈ μ.toMeasure.support)
    (hz : preimage (-1) z t ∈ μ.toMeasure.support)
    (hr : twoOutputCorrelation ![1,0] ![2,4] μ = correlation w x y z t) :
    ∃ p : ℝ, gaussianMimoCapacity matrix 16 =
      dualBound w x y z t (odds (correlation w x y z t)) p := by
  obtain ⟨p,hp₀,hp⟩ := gaussianMimoCapacity_has_supergradient matrix (by norm_num : (0:ℝ) < 16)
  let b := logOdds (twoOutputCorrelation ![1,0] ![2,4] μ)
  have he (u : Fin 2 → ℝ) (hu : u ∈ μ.toMeasure.support) :
      twoDualPayoff ![1,0] ![2,4] b p u =
        gaussianMimoCapacity matrix 16 - p*16 - log (cosh b) :=
    (twoDualPayoff_optimal ![1,0] ![2,4] (by norm_num : (0:ℝ) ≤ 16) hp₀ hp hμ hC).2 u hu
  have hf := he _ hx
  have hg := he _ hz
  rw [dual_value (Or.inl rfl)] at hf
  rw [dual_value (Or.inr rfl)] at hg
  have hm := twoOutputCorrelation_mem ![1,0] ![2,4] μ
  refine ⟨p, ?_⟩
  rw [← hr, odds_eq hm.1 hm.2]
  change gaussianMimoCapacity matrix 16 = dualBound w x y z t b p
  unfold dualBound orbitCost avg
  linear_combination -w*hf - (1-w)*hg

/-- Full power and the signed-correlation identity turn the directional
bounds into simultaneous enclosures of the true capacity and margins. -/
theorem optimal_pair_bounds {μ : ProbabilityMeasure (Fin 2 → ℝ)}
    (hμ : μ ∈ powerFeasible 2 16)
    (hC : gaussianMimoInformation matrix μ = gaussianMimoCapacity matrix 16)
    {w x y z t : ℝ} (hx : preimage 1 x y ∈ μ.toMeasure.support)
    (hz : preimage (-1) z t ∈ μ.toMeasure.support)
    (hw : 1/4 ≤ w) (hw' : w ≤ 3/4)
    (hp : avg w (power 1 x y) (power (-1) z t) = 16)
    (hr : twoOutputCorrelation ![1,0] ![2,4] μ = correlation w x y z t)
    (h₁ : Tangent beta 1 trialA trialB x y)
    (h₂ : Tangent beta (-1) trialC trialD z t) :
    199661178433298042075/10^20 < gaussianMimoCapacity matrix 16 / log 2 ∧
    gaussianMimoCapacity matrix 16 / log 2 < 199661178433298042077/10^20 ∧
    |x - 3551886566665/10^12| < 2/10^12 ∧ |y - 7103774262889/10^12| < 2/10^12 ∧
    |z - 3452418788284/10^12| < 2/10^12 ∧ |t - 4040733048679/10^12| < 2/10^12 := by
  obtain ⟨p,he⟩ := optimal_pair_identity hμ hC hx hz hr
  have hm := twoOutputCorrelation_mem ![1,0] ![2,4] μ
  rw [hr] at hm
  exact ⟨lower_endpoint, localize hw hw' h₁ h₂ (upper_at_trial hp hm.1 hm.2 p he)⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``optimal_pair_identity, ``optimal_pair_bounds] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
