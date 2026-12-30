import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.MatroidCost
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Fragments
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace NaturalMatroid
variable {α : Type} [Primcodable α]

variable {v w : Code} {m : ℕ}

def block (b : Fin m ≃ Atom v) (i : Fin v.1.arity) := univ.filter (fun j => (b j).1 = i)

lemma member (b : Fin m ≃ Atom v) (A : Finset (Fin v.1.arity)) (j : Fin m) :
    j ∈ A.biUnion (block b) ↔ (b j).1 ∈ A := by
  simp [block]

lemma card (b : Fin m ≃ Atom v) (A S : Finset (Fin v.1.arity)) :
    outside v b (A.biUnion (block b)) S = ∑ i ∈ A \ S, size v i.val := by
  let f (i : Fin v.1.arity) := size v i.val
  have he : ((A.biUnion (block b)).filter (fun i => (b i).1 ∉ S)).image b =
      Expansion.rows f (A \ S) := by
    ext x
    obtain ⟨j,rfl⟩ := b.surjective x
    simp only [mem_image,b.injective.eq_iff,exists_eq_right,mem_filter,member,
      Expansion.mem_rows]
    exact (Finset.mem_sdiff).symm
  rw [outside,← card_image_of_injective _ b.injective,he,Expansion.card_rows]

variable (b : Fin w.1.arity ≃ Atom v)

theorem recover (hv : Algorithm.valid v) (hr : Realizes v w b) (A : Finset (Fin v.1.arity)) :
    w.1.vector (A.biUnion (block b)) = v.1.vector A := by
  have hm := hr (A.biUnion (block b))
  apply le_antisymm
  · have he := hm.2 (Set.mem_range_self A)
    simpa [card] using he
  obtain ⟨S,hs⟩ := hm.1
  rw [← hs]
  dsimp only
  rw [card,Nat.cast_sum]
  have he (i : Fin v.1.arity) : (size v i.val:ℝ) = v.1.vector {i} := by
    simpa only [bits_one,size] using value_entry v hv {i}
  simp_rw [he]
  exact (hv.2.1 _ _ (show A ⊆ S ∪ (A \ S) from fun i hi => by
    by_cases h : i ∈ S <;> simp [h,hi])).trans (bounded_union hv _ _)

theorem reverse (hv : Algorithm.valid v) (hr : Realizes v w b) (hw : AMEM w) : AMEM v := by
  rw [AMEM_iff_numerator] at hw ⊢
  have he : (fun A => w.1.vector (A.biUnion (block b))) = v.1.vector :=
    funext (recover b hv hr)
  exact he ▸ almost_biUnion hw (block b)

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.member, ``NaturalMatroid.card, ``NaturalMatroid.recover, ``NaturalMatroid.reverse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
