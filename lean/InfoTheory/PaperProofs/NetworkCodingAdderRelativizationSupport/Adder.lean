import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Real.Sqrt
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type}

abbrev Bits (t : ℕ) := Fin t → Fin 2

def addWord (x y : Bits t) : Fin t → ℕ := fun i => (x i).val + (y i).val

def UDCP (A B : Finset (Bits t)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ u ∈ A, ∀ v ∈ B, addWord x y = addWord u v → x = u ∧ y = v

/-- External input, Austrin–Kaski–Koivisto–Nederlof, Theorem 1. -/
def AKKN : Prop :=
  ∀ t : ℕ, 0 < t → ∀ A B : Finset (Bits t), A.Nonempty → B.Nonempty →
    UDCP A B → ∀ ε β : ℝ, 0 ≤ ε →
      (2:ℝ)^((1-ε)*t) ≤ A.card → (B.card : ℝ) = 2^(β*t) → β ≤ 0.4228 + √ε

def Resolves (f : α → Bits t) (g : β → Bits t) (S : Finset (α × β)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, addWord (f p.1) (g p.2) = addWord (f q.1) (g q.2) → p = q

theorem rectangle_images {f : α → Bits t} {g : β → Bits t} {S : Finset (α × β)}
    (h : Resolves f g S) {A : Finset α} {B : Finset β}
    (ha : A.Nonempty) (hb : B.Nonempty) (hs : A ×ˢ B ⊆ S) :
    (A.image f).card = A.card ∧ (B.image g).card = B.card ∧ UDCP (A.image f) (B.image g) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have h₀ : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ S := fun _ hx _ hy => hs (mem_product.mpr ⟨hx,hy⟩)
  constructor
  · apply card_image_iff.mpr
    intro x hx y hy he
    exact congrArg Prod.fst (h _ (h₀ x hx b hb) _ (h₀ y hy b hb)
      (congrArg (fun z => addWord z (g b)) he))
  constructor
  · apply card_image_iff.mpr
    intro x hx y hy he
    exact congrArg Prod.snd (h _ (h₀ a ha x hx) _ (h₀ a ha y hy)
      (congrArg (addWord (f a)) he))
  intro x hx y hy u hu v hv he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h _ (h₀ i hi j hj) _ (h₀ k hk l hl) he)
  exact ⟨rfl,rfl⟩

open Lean in
run_cmd do
  for n in #[``Bits, ``addWord, ``UDCP, ``AKKN, ``Resolves, ``rectangle_images] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
