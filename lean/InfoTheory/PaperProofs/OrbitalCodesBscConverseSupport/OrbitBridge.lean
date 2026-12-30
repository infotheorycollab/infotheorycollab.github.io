import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Blocks

/-! Coordinate orbits as finsets and as Mathlib orbits.

Theorem 3 (`thm3_small`) states its orbit-size hypothesis with `MulAction.orbit`; the reduction
steps (`HalvingStep`) measure orbits with `orbitF`. The two sizes agree (`natCard_orbit`). -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem coe_orbitF (G : Subgroup (Perm α)) (x : α) :
    ((orbitF G x : Finset α) : Set α) = MulAction.orbit G x := by
  ext y
  rw [Finset.mem_coe, mem_orbitF, MulAction.mem_orbit_iff]
  rfl

theorem natCard_orbit (G : Subgroup (Perm α)) (x : α) :
    Nat.card (MulAction.orbit G x) = (orbitF G x).card := by
  rw [← coe_orbitF, Nat.card_coe_set_eq, Set.ncard_coe_finset]

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
