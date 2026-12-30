import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Transport
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Slice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

/-- Integer output after projection and row removal. -/
structure Clean (s : Bool) (p : ℕ) (r : ℝ) where
  A : Finset ℤ
  B : Finset ℤ
  interval : ∀ z ∈ A, 0 ≤ z ∧ z < (p:ℤ)
  inside : B ⊆ (A ×ˢ A).image (label (!s))
  unique : ∀ ε : ℝ, r ≤ ε*A.card → Rare A ε (ambiguous A s)
  typical : ∀ ε : ℝ, r ≤ ε*A.card → Rare A ε (fun u => label (!s) u ∉ B)

def oppositeSet (A : Finset ℤ) (s : Bool) := (A ×ˢ A).image (label (!s))

theorem clean_projection (S : Finset (ι → ℤ)) (s : Bool) (r : ℝ) (v : ι → ZMod q)
    (hv : Set.InjOn (compress v) (S : Set (ι → ℤ))) (E : Finset (WordPair ι))
    (F B : Finset (ι → ℤ)) (hf : (S ×ˢ S).image (label (!s)) ⊆ F)
    (hu : ∀ p ∈ S ×ˢ S, ambiguous S s p → p ∈ E)
    (hb : ∀ p ∈ S ×ˢ S, label (!s) p ∉ B → p ∈ E) :
    ∃ C : Clean s q r,
      ((S.card:ℝ)-C.A.card)*r ≤ E.card + clashes (S ×ˢ S) (label s) v ∧
      C.B.card ≤ 2*B.card ∧ (oppositeSet C.A s).card ≤ 2*F.card := by
  let D := distorted (S ×ˢ S) (label s) v
  let U := trim S (E ∪ D) r
  let A := U.image (compress v)
  let L := B.biUnion (lifts (!s) v)
  have hs : U ⊆ S := trim_sub S _ r
  have h₁ : ∀ z ∈ A, 0 ≤ z ∧ z < (q:ℤ) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact compress_range v x
  refine ⟨⟨A,L ∩ oppositeSet A s,h₁,Finset.inter_subset_right,?_,?_⟩,?_,?_,?_⟩
  · intro ε hε
    apply image_rows (S := S) (E := E ∪ D) (r := r) _ _ _ hε
    intro x hx y hy h
    rcases pull_ambiguity hs hx hy h with hd|ha
    · exact Finset.mem_union_right _ hd
    exact Finset.mem_union_left _ (hu _ (Finset.mem_product.mpr ⟨hs hx,hs hy⟩) ha)
  · intro ε hε
    apply image_rows (S := S) (E := E ∪ D) (r := r) _ _ _ hε
    intro x hx y hy h
    apply Finset.mem_union_left
    refine hb (x,y) (Finset.mem_product.mpr ⟨hs hx,hs hy⟩) ?_
    intro ht
    apply h
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,ht,lift_label _ _ x y⟩,
      Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
        Finset.mem_image_of_mem _ hy⟩,rfl⟩⟩
  · change ((S.card:ℝ)-A.card)*r ≤ _
    have he : A.card = U.card := Finset.card_image_of_injOn (hv.mono hs)
    rw [he]
    refine (trim_bound S (E ∪ D) r).trans ?_
    exact le_trans (by exact_mod_cast Finset.card_union_le E D :
      ((E ∪ D).card:ℝ) ≤ E.card + (D.card:ℝ))
      (add_le_add le_rfl (distorted_le _ _ _))
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (lift_card _ _ _)
  exact (Finset.card_le_card (image_labels (v := v) hf hs)).trans (lift_card _ _ _)

open Lean in
run_cmd do
  for n in #[``oppositeSet, ``clean_projection] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
