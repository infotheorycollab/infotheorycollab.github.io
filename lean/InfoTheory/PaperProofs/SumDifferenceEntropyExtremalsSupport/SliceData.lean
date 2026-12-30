import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Slice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

structure SliceData (ι : Type) [Fintype ι] (s : Bool) where
  S : Finset (ι → ℤ)
  E : Finset (WordPair ι)
  F : Finset (ι → ℤ)
  B : Finset (ι → ℤ)
  all : (S ×ˢ S).image (label (!s)) ⊆ F
  unique : ∀ p ∈ S ×ˢ S, ambiguous S s p → p ∈ E
  typical : ∀ p ∈ S ×ˢ S, label (!s) p ∉ B → p ∈ E

def sliceData (T : Finset (ι → ℤ)) (s : Bool) (good : Finset (WordPair ι))
    (F B : Finset (ι → ℤ)) (hf : (T ×ˢ T).image (label (!s)) ⊆ F)
    (ht : ∀ p ∈ good, label (!s) p ∈ B) (a : Seed ι q) : SliceData ι s where
  S := slice T a
  E := failures T s good a
  F := hits (!s) F a
  B := hits (!s) B a
  all := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hu := Finset.product_subset_product (show slice T a ⊆ T from Finset.filter_subset _ _)
      (show slice T a ⊆ T from Finset.filter_subset _ _)
    exact hits_contain _ _ _ _ hp (hf (Finset.mem_image.mpr ⟨_,hu hp,rfl⟩))
  unique := by
    intro p hp hu
    have hs : slice T a ⊆ T := Finset.filter_subset _ _
    exact Finset.mem_filter.mpr ⟨Finset.product_subset_product hs hs hp,hp,Or.inr (Or.inr hu)⟩
  typical := by
    intro p hp h
    have hs : slice T a ⊆ T := Finset.filter_subset _ _
    exact Finset.mem_filter.mpr ⟨Finset.product_subset_product hs hs hp,hp,Or.inr
      (Or.inl (fun hg => h (hits_contain _ _ _ _ hp (ht p hg))))⟩

open Lean in
run_cmd do
  for n in #[``sliceData] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
