import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Distorted
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ImageRows
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

variable {U S : Finset (ι → ℤ)} {v : ι → ZMod q} {s : Bool}

theorem pull_ambiguity (hs : U ⊆ S) {x y : ι → ℤ} (hx : x ∈ U) (hy : y ∈ U)
    (h : ambiguous (U.image (compress v)) s (compress v x,compress v y)) :
    (x,y) ∈ distorted (S ×ˢ S) (label s) v ∨ ambiguous S s (x,y) := by
  obtain ⟨⟨u,w⟩,hu,he,hn,hp⟩ := h
  obtain ⟨hu,hw⟩ := Finset.mem_product.mp hu
  obtain ⟨z,hz,ez⟩ := Finset.mem_image.mp hu
  obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hw
  change compress v z = u at ez
  change compress v t = w at et
  subst u w
  have hv : (z,t) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hs hz,hs ht⟩
  by_cases hd : (x,y) ∈ distorted (S ×ˢ S) (label s) v
  · exact Or.inl hd
  have he' : linearHash (label s (x,y)) v = linearHash (label s (z,t)) v := by
    have hem := congrArg (Int.cast : ℤ → ZMod q) he.symm
    rw [label_apply,label_apply]
    cases s <;> simp [label,compress_mod] at hem ⊢ <;> exact hem
  refine Or.inr ⟨(z,t),hv,(undistorted (Finset.mem_product.mpr ⟨hs hx,hs hy⟩) hv hd he').symm,?_,?_⟩
  · intro hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    exact hn rfl
  rcases hp with h|h
  · exact Or.inl h
  right
  intro e
  change (z,t) = (y,x) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact h rfl

theorem image_labels {F : Finset (ι → ℤ)}
    (hf : (S ×ˢ S).image (label s) ⊆ F) (hs : U ⊆ S) :
    ((U.image (compress v)) ×ˢ (U.image (compress v))).image (label s) ⊆ F.biUnion (lifts s v) := by
  intro z hz
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
  change compress v x = a at ex
  change compress v y = b at ey
  subst a b
  exact Finset.mem_biUnion.mpr ⟨_,hf (Finset.mem_image.mpr
    ⟨(x,y),Finset.mem_product.mpr ⟨hs hx,hs hy⟩,rfl⟩),lift_label s v x y⟩

open Lean in
run_cmd do
  for n in #[``pull_ambiguity, ``image_labels] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
