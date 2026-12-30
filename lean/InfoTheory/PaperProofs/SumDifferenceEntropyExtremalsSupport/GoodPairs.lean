import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.JointType
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiberSize
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Threshold
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

def goodPairs (hn : 0 < n) (P : ProbDist α) (δ : ℝ) :=
  (sameType hn P).filter fun x => 2*nats P - δ ≤ nats (jointType hn x)

theorem bad_pairs (hn : 0 < n) (P : ProbDist α) (δ : ℝ) :
    (((sameType hn P) \ goodPairs hn P δ).card:ℝ) ≤
      poly (α × α) n * exp (n*(2*nats P - δ)) := by
  rw [← Finset.card_image_of_injective _ zip_injective]
  apply few_types hn
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hx,hg⟩ := Finset.mem_sdiff.mp hx
  exact le_of_not_ge fun h => hg (Finset.mem_filter.mpr ⟨hx,h⟩)

variable {P : ProbDist α} {f g : α × α → β} {l u v w δ : ℝ}

def RegularType (hn : 0 < n) (P : ProbDist α) (f g : α × α → β) (l u v w δ : ℝ) :=
  P ∈ typesSet α hn ∧ ∀ x ∈ sameType hn P, Bounds f g l u v w (jointType hn x) δ

theorem RegularType.bounds {hn : 0 < n} (H : RegularType hn P f g l u v w δ)
    {x : Twins α n} (hx : x ∈ goodPairs hn P δ) :
    nats P + u ≤ nats (empiricalType hn (liftLetter f x)) ∧
    nats (empiricalType hn (liftLetter g x)) ≤ nats P + v := by
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  have h := (H.2 x hx).2.2
  rw [(same_margins hn hx).1,joint_map,joint_map] at h
  obtain ⟨h₁,h₂⟩ := h he
  constructor <;> linarith

theorem RegularType.fiber {hn : 0 < n} (H : RegularType hn P f g l u v w δ)
    {x : Twins α n} (hx : x ∈ goodPairs hn P δ) :
    (((sameType hn P).filter fun y => liftLetter f y = liftLetter f x).card:ℝ) ≤
      ((typeClass hn P).card:ℝ)^2 * (poly β n / exp (n*(nats P+u))) := by
  have h := fiber_size hn _ _ (letter_perm hn P f) _ (H.bounds hx).1
  simpa only [sameType,Finset.card_product,Nat.cast_mul,sq] using h

open Lean in
run_cmd do
  for n in #[``goodPairs, ``bad_pairs, ``RegularType, ``RegularType.bounds, ``RegularType.fiber] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
