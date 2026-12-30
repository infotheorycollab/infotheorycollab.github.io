import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkArithmetic
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkGap
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkDual

/-! Trial capacity and localization on the two antipodal receive orbits. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real

theorem trial_le_capacity : baseline-value ≤ gaussianMimoCapacity matrix 16 := by
  obtain ⟨hw, hw', _⟩ := trial_parameters
  obtain ⟨hr₁, hr₂, _⟩ := arithmetic
  rw [baseline, penalty_eq hr₁ hr₂]
  exact trial_lower (w := weight) (x := trialA) (y := trialB) (z := trialC) (t := trialD)
    (by linarith) (by linarith) trial_power hr₁ hr₂ price

/-- The feasible trial gives the lower end of the printed capacity interval,
without any assumption about the minimizing dual pair. -/
theorem lower_endpoint :
    199661178433298042075/10^20 < gaussianMimoCapacity matrix 16 / log 2 := by
  obtain ⟨_, _, _, _, _, _, hlo, _⟩ := arithmetic
  exact hlo.trans_le (div_le_div_of_nonneg_right trial_le_capacity (log_pos (by norm_num)).le)

/-- The upper endpoint and four coordinate errors under the two directional
tangent inequalities and the optimum's averaged dual bound. -/
theorem localize {w x y z t : ℝ}
    (hw : 1/4 ≤ w) (hw' : w ≤ 3/4)
    (h₁ : Tangent beta 1 trialA trialB x y)
    (h₂ : Tangent beta (-1) trialC trialD z t)
    (hopt : gaussianMimoCapacity matrix 16 ≤ baseline-orbitCost w x y z t beta price) :
    gaussianMimoCapacity matrix 16 / log 2 < 199661178433298042077/10^20 ∧
    |x - 3551886566665/10^12| < 2/10^12 ∧ |y - 7103774262889/10^12| < 2/10^12 ∧
    |z - 3452418788284/10^12| < 2/10^12 ∧ |t - 4040733048679/10^12| < 2/10^12 := by
  obtain ⟨_,_,hp,_⟩ := trial_parameters
  have hp' : 0 < price := by linarith
  obtain ⟨_,_,_,_,hf,hg,_,hu⟩ := arithmetic
  have hF := gap_at (by norm_num : (1:ℝ)^2=1) hp' h₁
  have hG := gap_at (by norm_num : (-1:ℝ)^2=1) hp' h₂
  obtain ⟨hC,hA,hB⟩ := aggregate_gap
    (a := (x-trialA)^2+(y-trialB)^2) (d := (z-trialC)^2+(t-trialD)^2)
    (v := value) (f := fee beta price 1 x y) (g := fee beta price (-1) z t)
    hp hw hw' (by positivity) (by positivity)
    (by linarith only [hf,hF]) (by linarith only [hg,hG]) trial_le_capacity hopt
  obtain ⟨ha,hb,hc,hd⟩ := trial_round
  obtain ⟨hx,hy⟩ := round_pair ha hb hA
  obtain ⟨hz,ht⟩ := round_pair hc hd hB
  exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right hC (log_pos (by norm_num)).le) hu,
    hx,hy,hz,ht⟩

/-- Theorem 3's primal-dual equality for the actual pair implies the upper
comparison at the trial parameter, even though that parameter is inexact. -/
theorem upper_at_trial {w x y z t : ℝ}
    (hp : avg w (power 1 x y) (power (-1) z t) = 16)
    (h₁ : -1 < correlation w x y z t) (h₂ : correlation w x y z t < 1)
    (q : ℝ) (hopt : gaussianMimoCapacity matrix 16 =
      dualBound w x y z t (odds (correlation w x y z t)) q) :
    gaussianMimoCapacity matrix 16 ≤ baseline-orbitCost w x y z t beta price := by
  obtain ⟨hr₁, hr₂, _⟩ := arithmetic
  rw [hopt, baseline, penalty_eq hr₁ hr₂]
  exact dual_min hp h₁ h₂ beta price q

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``trial_le_capacity, ``lower_endpoint, ``localize,
      ``upper_at_trial] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
