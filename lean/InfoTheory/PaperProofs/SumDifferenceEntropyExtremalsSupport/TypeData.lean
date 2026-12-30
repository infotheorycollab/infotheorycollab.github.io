import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Regular
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.EncodeBounds
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LabelBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

structure TypeData (s : Bool) (D : ℤ) (n : ℕ) (l u v w δ a b c : ℝ) where
  T : Finset (Fin n → ℤ)
  G : Finset (Twins ℤ n)
  h : ℝ
  entropy : l < h
  nonempty : T.Nonempty
  box : ∀ x ∈ T, Box D x
  sphere : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y
  sub : G ⊆ T ×ˢ T
  lower : exp (n*h)/a ≤ T.card
  upper : (T.card:ℝ) ≤ exp (n*h)
  bad : (((T ×ˢ T) \ G).card:ℝ) ≤ c * exp (n*(2*h - δ))
  fiber : ∀ x ∈ G, ((rivals T s x).card:ℝ) ≤ (T.card:ℝ)^2 * (b / exp (n*(h+u)))
  typical : ((G.image (label (!s))).card:ℝ) ≤ b * exp (n*(h+v))
  full : (((T ×ˢ T).image (label (!s))).card:ℝ) ≤ b * exp (n*(h+w))

theorem type_data {e : α → ℤ} {s : Bool} {f g : α × α → β} {D : ℤ}
    (he : Function.Injective e) (hd : ∀ x, 0 ≤ e x ∧ e x ≤ D)
    (hf : Represents e s f) (hg : Represents e (!s) g)
    {hn : 0 < n} {P : ProbDist α} {l u v w δ : ℝ}
    (H : RegularType hn P f g l u v w δ) :
    Nonempty (TypeData s D n l u v w δ (poly α n) (poly β n) (poly (α × α) n)) := by
  let A := typeClass hn P
  let G := goodPairs hn P δ
  have hc : (A.image (encode e)).card = A.card := Finset.card_image_of_injective _ (encode_inj he)
  refine ⟨⟨A.image (encode e),G.image (encodePair e),nats P,H.lower,?_,?_,
    type_sphere e hn P,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp H.1
    exact (show A.Nonempty from ⟨x,by simp [A,typeClass,hx]⟩).image _
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact fun i => hd (y i)
  · rw [encode_product]
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · rw [hc]; exact type_lower hn H.1
  · rw [hc]; exact type_upper hn P
  · exact (Nat.cast_le.mpr (encode_bad e A G)).trans (bad_pairs hn P δ)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [hc]
    exact (Nat.cast_le.mpr (hf.rivals_le A y)).trans (H.fiber hy)
  · exact (Nat.cast_le.mpr (hg.image G)).trans H.typical
  rw [encode_product]
  exact (Nat.cast_le.mpr (hg.image (A ×ˢ A))).trans H.full

open Lean in
run_cmd do
  for n in #[``type_data] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
