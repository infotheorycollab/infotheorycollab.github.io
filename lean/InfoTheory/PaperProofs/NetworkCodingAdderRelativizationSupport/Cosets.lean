import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Dichotomy
import Mathlib.GroupTheory.Index
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {G : Type} [Group G] [Fintype G]

def coset (H : Subgroup G) (x y : G) := x⁻¹*y ∈ H

theorem coset_equiv (H : Subgroup G) : Equivalence (coset H) := by
  have he (x y : G) : coset H x y ↔ (x : G ⧸ H) = (y : G ⧸ H) := QuotientGroup.eq.symm
  exact ⟨fun x => (he x x).mpr rfl,fun h => (he _ _).mpr ((he _ _).mp h).symm,
    fun h k => (he _ _).mpr (((he _ _).mp h).trans ((he _ _).mp k))⟩

theorem coset_flat (H : Subgroup G) : Flat (coset H) (Nat.card H) := by
  letI := Fintype.ofFinite H
  intro x
  rw [Nat.card_eq_fintype_card,← card_univ]
  symm
  apply card_bij (fun (h : H) _ => x*(h:G))
  · intro h _
    exact mem_filter.mpr ⟨mem_univ _,by simpa [coset] using h.property⟩
  · intro u _ v _ he
    exact Subtype.ext (mul_left_cancel he)
  intro y hy
  exact ⟨⟨x⁻¹*y,(mem_filter.mp hy).2⟩,mem_univ _,mul_inv_cancel_left x y⟩

theorem coset_index (H K : Subgroup G) (d : G → G ⧸ K)
    (hd : ∀ g, ∀ h ∈ H, d (g*h) = d g) :
    (univ.filter fun g : G => d g = (g : G ⧸ K)).card * K.relIndex H ≤ Fintype.card G := by
  let S := univ.filter fun g : G => d g = (g : G ⧸ K)
  have hs : ∀ x ∈ S, ∀ y ∈ S, coset H x y → coset K x y := by
    intro x hx y hy he
    have h := hd x _ he
    rw [mul_inv_cancel_left] at h
    exact QuotientGroup.eq.mp (((mem_filter.mp hx).2).symm.trans (h.symm.trans (mem_filter.mp hy).2))
  have hj : Flat (Joint (coset H) (coset K)) (Nat.card (H ⊓ K : Subgroup G)) :=
    coset_flat (H ⊓ K)
  have hu := success_bound (coset_equiv H) (coset_flat H) hj S hs
  have hi := K.relIndex_mul_card H
  rw [inf_comm] at hi
  rw [← hi,← mul_assoc] at hu
  exact Nat.le_of_mul_le_mul_right hu Nat.card_pos

open Lean in
run_cmd do
  for n in #[``coset, ``coset_equiv, ``coset_flat, ``coset_index] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
