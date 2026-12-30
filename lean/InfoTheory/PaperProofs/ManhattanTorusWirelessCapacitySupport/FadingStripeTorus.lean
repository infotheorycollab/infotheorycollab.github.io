import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeRate
import Mathlib.Data.ZMod.Basic

/-! Specialization of the all-row stripe rule to the square cyclic torus. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable (k : ℕ) [NeZero k]

/-- The column blocks cycle modulo `k` and the rows modulo `4*k`. -/
abbrev FadingStripedTorusVertex := FadingStripeVertex (ZMod k) (ZMod (4*k))

abbrev FadingStripedTorusBond := FadingStripeBond (ZMod k) (ZMod (4*k))

def fadingCyclicNext (n : ℕ) : Equiv.Perm (ZMod n) :=
  ⟨fun r => r + 1, fun r => r - 1, fun r => add_sub_cancel_right r 1, fun r => sub_add_cancel r 1⟩

private theorem nonzero_small_cast (a : ℕ) (ha : 0 < a) (hlt : a < 4*k) :
    (a : ZMod (4*k)) ≠ 0 := by
  intro hz
  have he := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at he
  exact ha.ne' he

private theorem stripedRow_next_ne (r : ZMod (4*k)) : fadingCyclicNext (4*k) r ≠ r := by
  intro h
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hone : (1 : ZMod (4*k)) ≠ 0 := by exact_mod_cast nonzero_small_cast k 1 (by decide) (by omega)
  apply hone
  change r + 1 = r at h
  linear_combination h

private theorem stripedRow_next_ne_prev (r : ZMod (4*k)) :
    fadingCyclicNext (4*k) r ≠ (fadingCyclicNext (4*k)).symm r := by
  intro h
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have htwo : (2 : ZMod (4*k)) ≠ 0 := by exact_mod_cast nonzero_small_cast k 2 (by decide) (by omega)
  apply htwo
  change r + 1 = r - 1 at h
  linear_combination h

/-- The random graph of the square striped torus. Its horizontal successor
increments the residue modulo four and advances the block at the seam. -/
def fadingStripedTorusGraph (ω : FadingStripedTorusBond k → Bool) : SimpleGraph (FadingStripedTorusVertex k) :=
  fadingStripeGraph (fadingCyclicNext k) (fadingCyclicNext (4*k)) (stripedRow_next_ne k)
    (fun v => ω (false, v)) (fun v => ω (true, v))

theorem fadingStripedTorus_card : Fintype.card (FadingStripedTorusVertex k) = (4*k)^2 := by
  simp [FadingStripedTorusVertex, FadingStripeVertex, Fintype.card_prod, ZMod.card]
  ring

theorem fadingStripedTorus_expected_lower (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingStripeBound p ≤ (fadingExpectation (fadingBondMass p) (fun ω =>
      (collisionMatchingNumber (fadingStripedTorusGraph k ω) : ℝ))) / ((4*k : ℕ) : ℝ)^2 := by
  simpa only [fadingStripedTorusGraph, fadingStripedTorus_card, Nat.cast_pow] using
    fadingStripe_le_matching_expectation (fadingCyclicNext k) (fadingCyclicNext (4*k))
      (stripedRow_next_ne k) (stripedRow_next_ne_prev k) p hp₀ hp₁

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingStripedTorus_card, ``fadingStripedTorus_expected_lower] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
