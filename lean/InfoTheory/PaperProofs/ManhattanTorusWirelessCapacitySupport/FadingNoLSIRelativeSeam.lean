import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingNoLSIUniformCapacity

/-! The actual no-LSI denominator for the periodic and finite-square expansions. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {m : ℕ} [NeZero m]

/-- The seam retains the interior links in every direction. -/
theorem compassSeamFactor_real (hm : 2 ≤ m) :
    compassSeamFactor m = ((m : ℝ)-1)*((m : ℝ)-2)/(m : ℝ)^2 := by
  unfold compassSeamFactor
  rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sub (show 1 ≤ m by omega)]
  norm_num
  ring

/-- At positive small p the true finite-side denominator is within the
one-cell seam factor of the published no-LSI envelope. -/
theorem fadingNoLsiUniformCapacity_eventually_seam_envelope (hm : 3 ≤ m) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ),
      (((m : ℝ)-1)*((m : ℝ)-2)/(m : ℝ)^2) * fadingNoLsiEnvelope p ≤
        fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ∧
      fadingNoLsiUniformCapacity m p * twoHopMeanDistance m ≤ fadingNoLsiEnvelope p := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/16 by norm_num)] with p hp
  have hp₁ : p ≤ 1 := by linarith only [hp.2]
  rw [← compassSeamFactor_real (show 2 ≤ m by omega)]
  have h := fadingNoLsiUniformCapacity_transport_bounds hm hp.1.le hp₁
  exact ⟨(fadingNoLsiEnvelope_small hp.1.le hp.2.le).symm ▸ h.1, h.2⟩

/-- The periodic baseline is exact near zero when the period divides the side. -/
theorem fadingNoLsiUniformCapacity_eventually_envelope (hm : 3 ≤ m) (hm₅ : 5 ∣ m) :
    (fun p => fadingNoLsiUniformCapacity m p * twoHopMeanDistance m)
      =ᶠ[𝓝[>] (0 : ℝ)] fadingNoLsiEnvelope := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1/16 by norm_num)] with p hp
  exact (fadingNoLsiUniformCapacity_transport_eq_small hm hm₅ hp.1.le hp.2.le).trans
    (fadingNoLsiEnvelope_small hp.1.le hp.2.le).symm

open Lean Elab Command in
run_cmd do
  for n in [``compassSeamFactor_real, ``fadingNoLsiUniformCapacity_eventually_seam_envelope,
      ``fadingNoLsiUniformCapacity_eventually_envelope] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
