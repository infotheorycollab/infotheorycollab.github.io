import InfoTheory.Core
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric

noncomputable section

def α (t : ℝ) := (t - 1)^2 / (2*t)
def β (t : ℝ) := (t^2 - 1)/2
def D (t : ℝ) := 1/(2 + 1/α t + 1/β t)
def p (t : ℝ) := 1-D t/α t
def slope (t : ℝ) := 2 / Real.log 2 * Real.log ((t-1)^2/2)
def endpoint : ℝ := 1+Real.sqrt 2
def threshold : ℝ := (Real.sqrt 2 - 1)/2

end

run_cmd do
  for result in [``α, ``β, ``D, ``p, ``slope, ``endpoint, ``threshold] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Parametric
