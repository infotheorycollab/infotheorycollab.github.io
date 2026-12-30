import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Fibers
import Mathlib.Data.Finset.Card
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {Ω : Type} [Fintype Ω] {Y X : Ω → Ω → Prop} {a b : ℕ}

theorem twice_joint (hy : Equivalence Y) (hx : Equivalence X)
    (ha : Flat Y a) (hb : Flat (Joint Y X) b)
    {u v : Ω} (h : Y u v) (k : ¬ X u v) : 2*b ≤ a := by
  have hd : Disjoint (fiber (Joint Y X) u) (fiber (Joint Y X) v) := by
    apply disjoint_left.mpr
    intro z hu hv
    exact k (hx.trans (mem_filter.mp hu).2.2 (hx.symm (mem_filter.mp hv).2.2))
  have hs : fiber (Joint Y X) u ∪ fiber (Joint Y X) v ⊆ fiber Y u := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hz with hu|hv
    · exact (mem_filter.mp hu).2.1
    exact hy.trans h (mem_filter.mp hv).2.1
  have ht := card_le_card hs
  rwa [card_union_of_disjoint hd,hb u,hb v,ha u,← two_mul] at ht

theorem functional (hy : Equivalence Y) (hx : Equivalence X)
    (ha : Flat Y a) (hb : Flat (Joint Y X) b)
    (S : Finset Ω) (hS : ∀ x ∈ S, ∀ y ∈ S, Y x y → X x y)
    (hm : Fintype.card Ω < 2*S.card) : ∀ x y, Y x y → X x y := by
  intro x y h
  by_contra k
  have hp : 0 < b := by
    rw [← hb x]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hy.refl _,hx.refl _⟩⟩
  have hn := twice_joint hy hx ha hb h k
  have hs := (Nat.mul_le_mul_left S.card hn).trans (success_bound hy ha hb S hS)
  rw [← mul_assoc,mul_comm S.card] at hs
  exact (Nat.mul_lt_mul_of_pos_right hm hp).not_ge hs

open Lean in
run_cmd do
  for n in #[``twice_joint, ``functional] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
