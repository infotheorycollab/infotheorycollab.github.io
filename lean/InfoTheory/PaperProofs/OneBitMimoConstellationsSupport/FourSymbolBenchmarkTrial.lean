import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkA
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkB
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkC
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkD
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkObjective

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open InfoTheory.PaperProofs.IntervalCert
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf)

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

noncomputable section

def price : ℝ := (87523365570864707612310872061557/100000000000000000000000000000000000 : ℝ)

/-- The rational orbit mass solving the average-power equation exactly. -/
def weight : ℝ := (27256322073720823335496262630715224816730352382782286408368544580/54329136614100946486695625907719606644508624686851723408028642787 : ℝ)

def rho : ℝ := avg weight (corr 1 trialA trialB) (corr (-1) trialC trialD)

def beta : ℝ := odds rho

def baseline : ℝ := 2*Real.log 2 + penalty rho + 16*price

def value : ℝ := avg weight (fee beta price 1 trialA trialB) (fee beta price (-1) trialC trialD)

theorem trial_power : avg weight (power 1 trialA trialB) (power (-1) trialC trialD) = 16 := by
  norm_num [avg, weight, power, trialA, trialB, trialC, trialD]

theorem trial_parameters :
    1/4 < weight ∧ weight < 3/4 ∧ 8/10000 < price ∧
    3/2 < trialA ∧ 3/2 < trialB ∧ 3/2 < trialC ∧ 3/2 < trialD := by
  norm_num [weight, price, trialA, trialB, trialC, trialD]

theorem trial_round :
    |trialA - 3551886566665/10^12| ≤ 1/10^12 ∧
    |trialB - 7103774262889/10^12| ≤ 1/10^12 ∧
    |trialC - 3452418788284/10^12| ≤ 1/10^12 ∧
    |trialD - 4040733048679/10^12| ≤ 1/10^12 := by
  norm_num [trialA, trialB, trialC, trialD]

end

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``trial_power, ``trial_parameters, ``trial_round] do
    let axs ← collectAxioms result
    let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} has disallowed axioms {extra}"
