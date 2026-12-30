import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Extension
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

variable {u : Finset Z → ℝ} (hu : Poly u)

include hu in
lemma no_new (C X : Finset Z) (a : ℝ) :
    capRank u C a X (∅ : Finset W) = u X := by
  simpa [capRank] using min_eq_right (hu.mono (show X ⊆ X ∪ C from subset_union_left))

include hu in
theorem complementExtension_polymatroid {B C : Finset Z} (h : B ⊆ C) :
    let e := extend (W:=Unit) u C (u C-u B)
    let w := ({()} : Finset Unit)
    Poly e ∧ (∀ X : Finset Z, e (X.disjSum ∅) = u X) ∧
    (∀ X : Finset Z, e (X.disjSum w) = min (u (X ∪ C)) (u X + u C - u B)) ∧
    e (C.disjSum w) = u C ∧ e (B.disjSum w) = u C ∧
    e ((∅ : Finset Z).disjSum w) = u C-u B ∧
    (u C = u B + u (C \ B) → u B = u (C \ B) → e ((C \ B).disjSum w) = u C) := by
  intro e w
  have hx (X : Finset Z) : e (X.disjSum w) = min (u (X ∪ C)) (u X + u C - u B) := by
    simp [e,w,extend,capRank,add_sub_assoc]
  have hb := hu.mono h
  refine ⟨extend_poly hu C (sub_nonneg.mpr hb) Unit,?_,hx,?_,?_,?_,?_⟩
  · intro X
    simp only [e,extend,toLeft_disjSum,toRight_disjSum]
    exact no_new hu ..
  · rw [hx,union_idempotent,min_eq_left (by linarith)]
  · rw [hx,union_eq_right.mpr h,min_eq_left (by linarith)]
  · rw [hx,empty_union,hu.empty_eq_zero,zero_add,min_eq_right (by linarith [hu.nonneg B])]
  · intro _ he
    rw [hx,union_eq_right.mpr sdiff_subset,min_eq_left (by linarith)]

include hu in
theorem freeExpansion_polymatroid (v : Z) (m : ℕ) (hm : u {v} ≤ m) :
    let e := extend (W:=Fin m) u {v} 1
    Poly e ∧
    (∀ (X : Finset Z) (T : Finset (Fin m)), e (X.disjSum T) = min (u (X ∪ {v})) (u X + T.card)) ∧
    (∀ i : Fin m, e {Sum.inr i} ≤ 1) ∧
    (∀ X : Finset Z, e (X.disjSum univ) = u (X ∪ {v})) := by
  intro e
  have hx (X : Finset Z) (T : Finset (Fin m)) :
      e (X.disjSum T) = min (u (X ∪ {v})) (u X + T.card) := by simp [e,extend,capRank]
  refine ⟨extend_poly hu {v} zero_le_one (Fin m),hx,?_,?_⟩
  · intro i
    have he : ({Sum.inr i} : Finset (Z ⊕ Fin m)) = (∅ : Finset Z).disjSum {i} := by
      ext x
      cases x <;> simp
    rw [he,hx]
    exact (min_le_right _ _).trans (by simp [hu.empty_eq_zero])
  · intro X
    rw [hx,card_univ,Fintype.card_fin,min_eq_left]
    linarith only [hu.submod X {v},hu.nonneg (X ∩ {v}),hm]

open Lean in
run_cmd do
  for n in #[``no_new, ``complementExtension_polymatroid, ``freeExpansion_polymatroid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
