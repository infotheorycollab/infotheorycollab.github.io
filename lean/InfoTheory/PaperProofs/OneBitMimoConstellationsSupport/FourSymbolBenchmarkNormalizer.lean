import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkLog
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkTail

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open InfoTheory.PaperProofs.IntervalCert
open InfoTheory.PaperProofs.OpticalIntensityPeakPlateau (normalPdf)

set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

/-- A common enclosure of the normal density denominator. -/
theorem normalizer :
    Encl (Real.sqrt (2 * Real.pi)) (1253314137315500251207882642405522626503493370304969157/500000000000000000000000000000000000000000000000000000 : ℚ) (1253314137315500251207882642405522626503493370304969159/500000000000000000000000000000000000000000000000000000 : ℚ) := by
  have hpi : Encl Real.pi (31415926535897932384626433832795028841971693993751058209/10^55) (31415926535897932384626433832795028841971693993751058210/10^55) := by
    unfold Encl
    push_cast
    exact ⟨pi_bounds.1.le, pi_bounds.2.le⟩
  have h := encl_mul (31415926535897932384626433832795028841971693993751058209/5000000000000000000000000000000000000000000000000000000 : ℚ) (3141592653589793238462643383279502884197169399375105821/500000000000000000000000000000000000000000000000000000 : ℚ)
    (encl_const 2 (by norm_num : ((2:ℚ):ℝ)=2)) hpi (by decide +kernel)
  exact encl_sqrt _ _ h (by decide +kernel)

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``normalizer] do
    let axs ← collectAxioms result
    let extra := axs.filter fun ax => !#[``propext,``Classical.choice,``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} has disallowed axioms {extra}"
