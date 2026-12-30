import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PairLaws
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.JointType
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Sphere
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

def encode (e : α → ℤ) (x : Fin n → α) : Fin n → ℤ := e ∘ x

def encodePair (e : α → ℤ) (x : Twins α n) := (encode e x.1,encode e x.2)

def Represents (e : α → ℤ) (s : Bool) (f : α × α → β) :=
  ∀ x y : α × α, label s (e x.1,e x.2) = label s (e y.1,e y.2) ↔ f x = f y

variable {e : α → ℤ} {s : Bool} {f : α × α → β}

theorem Represents.words (h : Represents e s f) (x y : Twins α n) :
    label s (encodePair e x) = label s (encodePair e y) ↔ liftLetter f x = liftLetter f y := by
  have hl (z : Twins α n) (i : Fin n) :
      label s (encodePair e z) i = label s (e (zipWord z i).1,e (zipWord z i).2) := by
    cases s <;> rfl
  rw [funext_iff,funext_iff (f := liftLetter f x)]
  exact forall_congr' fun i => by rw [hl,hl]; exact h _ _

theorem encode_inj (h : Function.Injective e) :
    Function.Injective (encode (n := n) e) :=
  fun _ _ he => funext fun i => h (congrFun he i)

theorem encode_product (e : α → ℤ) (A : Finset (Fin n → α)) :
    (A.image (encode e) ×ˢ A.image (encode e)) = (A ×ˢ A).image (encodePair e) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hy,hf⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,Prod.ext he hf⟩
  intro hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy⟩

theorem type_sphere (e : α → ℤ) (hn : 0 < n) (P : ProbDist α) :
    ∀ x ∈ (typeClass hn P).image (encode e), ∀ y ∈ (typeClass hn P).image (encode e),
      energy x = energy y := by
  intro x hx y hy
  obtain ⟨x,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨σ,hσ⟩ := type_orbit hn (x := x) (y := y)
    ((show empiricalType hn x = P from (Finset.mem_filter.mp ha).2).trans (show empiricalType hn y = P from (Finset.mem_filter.mp hb).2).symm)
  exact (Fintype.sum_equiv σ _ _ fun i => by simp [encode,hσ])

open Lean in
run_cmd do
  for n in #[``encode, ``encodePair, ``Represents, ``Represents.words, ``encode_inj, ``encode_product, ``type_sphere] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
