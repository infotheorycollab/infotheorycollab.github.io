import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingUniformCapacity
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeCoordinates
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStrictGap

/-! Exact fading bounds stated on uniform multihop LSI capacity. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {m : ℕ} [NeZero m]

theorem fadingLSI_strict_ordinaryMatching (hm : 6 ≤ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    let hm₂ : 2 ≤ m := by omega
    fadingLSIUniformCapacity hm₂ p * twoHopMeanDistance m <
      fadingExpectation (fadingBondMass p) (fun ω =>
        (ordinaryMatchingNumber (fadingTorusGraph hm₂ ω) : ℝ)) / (Fintype.card (FadingTorusVertex m) : ℝ) := by
  dsimp only
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ m) _ hp₀.le hp₁.le]
  have hn : 0 < (Fintype.card (FadingTorusVertex m) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FadingTorusVertex m)
  exact div_lt_div_of_pos_right (fadingTorus_strict_matching_gap hm hp₀ hp₁) hn

theorem fadingLSI_stripe_periodic_lower (k : ℕ) [NeZero k] (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    let hm₃ : 3 ≤ 4*k := by have h := Nat.pos_of_ne_zero (NeZero.ne k); omega
    fadingStripeBound p ≤ fadingLSIUniformCapacity (by omega : 2 ≤ 4*k) p * twoHopMeanDistance (4*k) := by
  dsimp only
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [fadingLSIUniformCapacity_eq_expected (by omega : 3 ≤ 4*k) _ hp₀ hp₁]
  have hc : (Fintype.card (FadingTorusVertex (4*k)) : ℝ) = ((4*k : ℕ) : ℝ)^2 := by
    simp [FadingTorusVertex, Fintype.card_prod, ZMod.card, pow_two]
  rw [hc]
  exact fadingTorusStripe_expected_lower k p hp₀ hp₁

open Lean Elab Command in
run_cmd do
  for n in [``fadingLSI_strict_ordinaryMatching, ``fadingLSI_stripe_periodic_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
