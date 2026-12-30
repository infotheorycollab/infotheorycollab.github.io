import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Outer
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {t : ℕ} {α β : Type} {u v : ℝ}

def Reliable (t P Q D : ℕ) : Prop :=
  0 < P ∧ 0 < Q ∧ ∃ (f : Fin P → Bits t) (g : Fin Q → Bits t)
    (S : Finset (Fin P × Fin Q)), Resolves f g S ∧ Sᶜ.card ≤ D

theorem add_commute (x y : Bits t) : addWord x y = addWord y x := by
  funext i
  exact Nat.add_comm _ _

theorem Reliable.flip {P Q D : ℕ} (h : Reliable t P Q D) : Reliable t Q P D := by
  obtain ⟨hp,hq,f,g,S,hs,he⟩ := h
  refine ⟨hq,hp,g,f,S.image Prod.swap,?_,?_⟩
  · intro x hx y hy hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [add_commute,add_commute (g b.swap.1)] at hh
    exact congrArg Prod.swap (hs a ha b hb hh)
  rw [card_compl,card_image_of_injective _ (show Function.Injective (@Prod.swap (Fin P) (Fin Q)) from (Equiv.prodComm _ _).injective),
    Fintype.card_prod,mul_comm]
  rwa [card_compl,Fintype.card_prod] at he

open Lean in
run_cmd do
  for n in #[``Reliable, ``add_commute, ``Reliable.flip] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
