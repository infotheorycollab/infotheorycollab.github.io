import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PeakLimit
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.SlopeRoot
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitSqueeze

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

/-- The first-order expansion of the path threshold, in difference quotient form. -/
theorem threshold_slope (hq : 3 ≤ q) (hc : 0 ≤ c) :
    Tendsto (fun ε => (pathThreshold q c (exp (-ε))-1)/ε) (𝓝[>] 0) (𝓝 (pathSlope q c)) := by
  have h := slope_spec hq hc
  exact threshold_squeeze hq hc (fun z => 2*peakR q c z)
    (fun _ ha _ hb hab => mul_lt_mul_of_pos_left (peak_strict hq hc ha hb hab) (by norm_num))
    ((zero_lt_one.trans (gamma_bounds hq).1).trans h.1) h.2.2 (fun _ hz => path_limit hq hc hz)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
