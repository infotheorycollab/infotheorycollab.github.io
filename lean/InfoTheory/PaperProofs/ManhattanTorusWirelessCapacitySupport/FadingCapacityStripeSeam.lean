import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingCapacityBounds
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeSeam

/-! The finite-size stripe correction for uniform LSI capacity. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

theorem fadingLSI_stripe_seam_lower (hm : 5 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingStripeBound p - 6/(m : ℝ) ≤ fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m := by
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ m) _ hp₀ hp₁]
  have hc : (Fintype.card (FadingTorusVertex m) : ℝ) = (m : ℝ)^2 := by
    simp [FadingTorusVertex, Fintype.card_prod, ZMod.card, pow_two]
  rw [hc]
  exact fadingTorusStripe_seam_lower hm p hp₀ hp₁

theorem fadingLSI_combined_seam_lower (hm : 5 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    max (fadingLeafSquareBound p) (fadingStripeBound p) - 6/(m : ℝ) ≤
      fadingLSIUniformCapacity (by omega : 2 ≤ m) p * twoHopMeanDistance m := by
  rw [← max_sub_sub_right]
  refine max_le ?_ (fadingLSI_stripe_seam_lower hm hp₀ hp₁)
  exact (sub_le_self _ (by positivity)).trans (fadingLSI_leafSquare_lower hm hp₀ hp₁)

open Lean Elab Command in
run_cmd do
  for n in [``fadingLSI_stripe_seam_lower, ``fadingLSI_combined_seam_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
