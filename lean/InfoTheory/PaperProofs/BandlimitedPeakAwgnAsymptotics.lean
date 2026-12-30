import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Law
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Existence
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Beurling

/-!
# The low signal-to-noise ratio capacity of the bandlimited peak-limited Gaussian channel

Main results, in units of nats per Nyquist interval at peak signal-to-noise ratio `ρ`:

* `capacity_low_snr`: `C(ρ) = ρ / 2 - √(D / 6) ρ^{3/2} + o(ρ^{3/2})`, for the operational capacity
  of strictly bandlimited, pointwise peak-limited codewords in white Gaussian noise;
* `capacity_first_order`, `energy_per_nat`: the first-order limit and the approach to it;
* `transitionCost_bounds`: `1 ≤ D < 7 / 4` for the least cost `D` of a bandlimited sign change;
* `exists_whiteNoise`: the noise model of these theorems exists.
-/

open Lean Elab Command

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

/-- Bounds on the constant in the capacity law. -/
theorem transitionCost_bounds : 1 ≤ transitionCost ∧ transitionCost < 7 / 4 :=
  ⟨one_le_transitionCost, transitionCost_lt⟩

/-- The coefficient of `ρ^{3/2}` lies in `(0.408, 0.541)`. -/
theorem coefficient_bounds :
    0.408 < Real.sqrt (transitionCost / 6) ∧ Real.sqrt (transitionCost / 6) < 0.541 := by
  obtain ⟨h1, h2⟩ := transitionCost_bounds
  constructor
  · refine Real.lt_sqrt_of_sq_lt ?_
    norm_num; linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num; linarith

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

run_cmd liftTermElabM do
  for result in #[
      -- Theorem 1 (thm:law)
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.capacity_low_snr,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.capacity_bounds,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.converse_low_snr,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.achievability_low_snr,
      -- Corollary 1 (cor:energy)
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.tendsto_deficit,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.capacity_first_order,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.energy_per_nat,
      -- Theorem 2 (thm:D)
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.transitionCost_bounds,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.coefficient_bounds,
      -- the noise model exists
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.exists_whiteNoise,
      -- the numbered lemmas and the non-asymptotic converse
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.exists_step,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.blend,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.crossing,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.correlation_lower,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.code_converse,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.rate_le,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.exists_code_transition,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.info_lower,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.achievable_of_block,
      ``InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics.hasSum_int_eq_integral] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
