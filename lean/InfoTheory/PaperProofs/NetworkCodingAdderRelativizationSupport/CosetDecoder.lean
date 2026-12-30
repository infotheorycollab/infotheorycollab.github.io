import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Pair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {G : Type} [Group G] [Fintype G]

theorem quotient_decode (H K : Subgroup G) (h : H ≤ K) :
    ∃ d : G ⧸ H → G ⧸ K, ∀ g : G, d g = (g : G ⧸ K) := by
  refine ⟨fun y => ((Quotient.out y : G) : G ⧸ K),?_⟩
  intro g
  apply QuotientGroup.eq.mpr
  exact h (QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H)))

theorem index_half (H K : Subgroup G) (h : ¬H ≤ K)
    (d : G → G ⧸ K) (hd : ∀ g, ∀ x ∈ H, d (g*x) = d g) :
    2*(univ.filter fun g : G => d g = (g : G ⧸ K)).card ≤ Fintype.card G := by
  have h₁ : K.relIndex H ≠ 1 := fun e => h (Subgroup.relIndex_eq_one.mp e)
  have h₂ : 0 < K.relIndex H := by
    have hp : 0 < Nat.card H := Nat.card_pos
    rw [← K.relIndex_mul_card H] at hp
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hp
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ K.relIndex H by omega)).trans (coset_index H K d hd)

open Lean in
run_cmd do
  for n in #[``quotient_decode, ``index_half] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
