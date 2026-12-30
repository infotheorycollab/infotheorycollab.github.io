import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPRecover
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

variable {u : Finset Z → ℝ} {w : Z → ℝ} {b : ℝ}

/-- The message-only marginal is modular. Conditioning on the single
broadcast recovers the original weighted rank. -/
def mask (u : Finset Z → ℝ) (w : Z → ℝ) (b : ℝ) (S : Finset (Z ⊕ Unit)) :=
  if Sum.inr () ∈ S then b + u S.toLeft else mass w S.toLeft

lemma mask_cross (hu : Poly u) (hw : ∀ z, u {z} ≤ w z) (S T : Finset Z) :
    u (S ∪ T) + mass w (S ∩ T) ≤ u S + mass w T := by
  have h := deficit (w:=w) hu (show S ⊆ S ∪ T from subset_union_left) (fun z _ => hw z)
  linarith only [h,diff w (show S ⊆ S ∪ T from subset_union_left),modular w S T]

theorem mask_poly [Fintype Z] (hu : Poly u) (hw : ∀ z, u {z} ≤ w z)
    (hb : mass w univ = b + u univ) : Poly (mask u w b) where
  empty_eq_zero := by
    have e : (∅ : Finset (Z ⊕ Unit)).toLeft = ∅ := by ext; simp
    simp [mask,e,mass]
  mono S T h := by
    have hm := toLeft_subset_toLeft h
    unfold mask
    by_cases hs : Sum.inr () ∈ S
    · rw [if_pos hs,if_pos (h hs)]
      exact add_le_add le_rfl (hu.mono hm)
    rw [if_neg hs]
    have hmw := mass_mono (w:=w) (fun z => (hu.nonneg _).trans (hw z)) hm
    split
    · refine hmw.trans ?_
      have hT := subset_univ T.toLeft
      linarith only [hb,diff w hT,deficit (w:=w) hu hT (fun z _ => hw z)]
    exact hmw
  submod S T := by
    by_cases hs : Sum.inr () ∈ S <;> by_cases ht : Sum.inr () ∈ T <;>
      simp only [mask,mem_union,mem_inter,hs,ht,true_or,false_or,true_and,false_and,
        or_true,or_false,and_true,and_false,↓reduceIte,toLeft_union,toLeft_inter]
    · linarith only [hu.submod S.toLeft T.toLeft]
    · linarith only [mask_cross hu hw S.toLeft T.toLeft]
    · rw [union_comm S.toLeft T.toLeft,inter_comm S.toLeft T.toLeft]
      linarith only [mask_cross hu hw T.toLeft S.toLeft]
    exact (modular w S.toLeft T.toLeft).le

lemma mask_message (u : Finset Z → ℝ) (w : Z → ℝ) (b : ℝ) (S : Finset Z) :
    mask u w b (S.image Sum.inl) = mass w S := by
  have e : (S.image (Sum.inl : Z → Z ⊕ Unit)).toLeft = S := by ext; simp
  simp [mask,e]

lemma mask_broadcast (u : Finset Z → ℝ) (w : Z → ℝ) (b : ℝ) (S : Finset Z) :
    mask u w b (insert (Sum.inr ()) (S.image Sum.inl)) = b + u S := by
  have e : (S.image (Sum.inl : Z → Z ⊕ Unit)).toLeft = S := by ext; simp
  simp [mask,e]

lemma mask_recover (w : Z → ℝ) (b : ℝ) {z : Z} {S : Finset Z} (h : Gets u S {z}) :
    let t := insert (Sum.inr ()) (S.image Sum.inl)
    mask u w b (insert (Sum.inl z) t) = mask u w b t := by
  intro t
  have e : insert (Sum.inl z) t = insert (Sum.inr ()) ((insert z S).image Sum.inl) := by
    rw [image_insert,insert_comm]
  rw [e,mask_broadcast,gets_single.mp h]
  exact (mask_broadcast u w b S).symm

open Lean in
run_cmd do
  for n in #[``mask, ``mask_cross, ``mask_poly, ``mask_message, ``mask_broadcast, ``mask_recover] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
