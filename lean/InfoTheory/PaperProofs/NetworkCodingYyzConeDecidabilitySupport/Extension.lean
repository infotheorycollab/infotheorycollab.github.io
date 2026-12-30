import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.Core
import Mathlib.Data.Finset.Sum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

abbrev Poly (u : Finset Z → ℝ) := SecretSharingCopyLemmaCeilings.IsPolymatroid u

def capRank (u : Finset Z → ℝ) (C : Finset Z) (a : ℝ) (X : Finset Z) (T : Finset W) :=
  min (u (X ∪ C)) (u X + a*T.card)

variable {u : Finset Z → ℝ} (hu : Poly u) (C : Finset Z) {a : ℝ} (ha : 0 ≤ a)

include hu ha in
lemma cap_cross (X Y : Finset Z) (T U : Finset W) :
    capRank u C a (X ∪ Y) (T ∪ U) + capRank u C a (X ∩ Y) (T ∩ U) ≤
      u (X ∪ C) + (u Y + a*U.card) := by
  have h := hu.submod (X ∪ C) Y
  rw [union_right_comm X C Y] at h
  have h₁ := hu.mono (show X ∩ Y ⊆ (X ∪ C) ∩ Y from
    inter_subset_inter (subset_union_left) (Subset.refl _))
  have h₂ : ((T ∩ U).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card inter_subset_right
  unfold capRank
  refine le_trans (add_le_add (min_le_left _ _) (min_le_right _ _)) ?_
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ ha]

include hu ha in
theorem cap_submod (X Y : Finset Z) (T U : Finset W) :
    capRank u C a (X ∪ Y) (T ∪ U) + capRank u C a (X ∩ Y) (T ∩ U) ≤
      capRank u C a X T + capRank u C a Y U := by
  unfold capRank
  rcases le_total (u (X ∪ C)) (u X + a*T.card) with hx|hx <;>
    rcases le_total (u (Y ∪ C)) (u Y + a*U.card) with hy|hy
  · rw [min_eq_left hx,min_eq_left hy]
    have h := hu.submod (X ∪ C) (Y ∪ C)
    rw [← inter_union_distrib_right,
      show (X ∪ C) ∪ (Y ∪ C) = (X ∪ Y) ∪ C by ext; simp] at h
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h
  · rw [min_eq_left hx,min_eq_right hy]
    exact cap_cross hu C ha X Y T U
  · rw [min_eq_right hx,min_eq_left hy,
      union_comm X Y,union_comm T U,inter_comm X Y,inter_comm T U,add_comm (u X + _)]
    exact cap_cross hu C ha Y X U T
  · rw [min_eq_right hx,min_eq_right hy]
    have e : ((T ∪ U).card : ℝ) + (T ∩ U).card = (T.card : ℝ)+U.card := by
      exact_mod_cast card_union_add_card_inter T U
    refine le_trans (add_le_add (min_le_right _ _) (min_le_right _ _)) ?_
    linarith only [hu.submod X Y,congrArg (a * ·) e]

def extend (u : Finset Z → ℝ) (C : Finset Z) (a : ℝ) (S : Finset (Z ⊕ W)) :=
  capRank u C a S.toLeft S.toRight

include hu ha in
theorem extend_poly (W : Type) [DecidableEq W] : Poly (extend (W:=W) u C a) where
  empty_eq_zero := by
    have h₁ : (∅ : Finset (Z ⊕ W)).toLeft = ∅ := by ext; simp
    have h₂ : (∅ : Finset (Z ⊕ W)).toRight = ∅ := by ext; simp
    simp [extend,h₁,h₂,capRank,hu.empty_eq_zero,hu.nonneg C]
  mono S T h := by
    have e := toLeft_subset_toLeft h
    have g : (S.toRight.card : ℝ) ≤ T.toRight.card := by
      exact_mod_cast card_le_card (toRight_subset_toRight h)
    exact min_le_min (hu.mono (union_subset_union e (Subset.refl _)))
      (add_le_add (hu.mono e) (mul_le_mul_of_nonneg_left g ha))
  submod S T := by
    simp only [extend,toLeft_inter,toRight_inter,toLeft_union,toRight_union]
    exact cap_submod hu C ha ..

open Lean in
run_cmd do
  for n in #[``capRank, ``cap_cross, ``cap_submod, ``extend, ``extend_poly] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
