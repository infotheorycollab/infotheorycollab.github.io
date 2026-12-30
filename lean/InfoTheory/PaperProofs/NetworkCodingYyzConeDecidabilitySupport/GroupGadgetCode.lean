import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Gadget
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagPack
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetFiber

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace Gadget
variable {n : ℕ} [NeZero n] (w : Label n → ℕ) (t m : ℕ)

abbrev Msg := (A : Part n) → Fin (w (src A)) → Fin m
abbrev Payload (j : Sig n) := Fin (w (sig j)) → IC.Word t

variable {w t m}
def value (f : Msg w m → (j : Sig n) → Payload w t j) (x : Msg w m) :
    (l : Label n) → Sum.elim (fun A => Fin (w (src A)) → Fin m) (Payload w t) l
  | .inl A => x A
  | .inr j => f x j

structure Code (n : ℕ) [NeZero n] (w : Label n → ℕ) (t m : ℕ) where
  signal : Msg w m → (j : Sig n) → Payload w t j
  localRule : ∀ j x y, (∀ l ∈ inputs j, value signal x l = value signal y l) → signal x j = signal y j
  decode : ∀ p x y, (∀ l ∈ side p, value signal x l = value signal y l) → x (target p) = y (target p)

/-- Arbitrary finite alphabets before rate matching. -/
structure Scheme (n : ℕ) [NeZero n] where
  X : Label n → Type
  [fx : ∀ l, Fintype (X l)]
  [nx : ∀ l, Nonempty (X l)]
  output : (∀ A, X (src A)) → ∀ l, X l
  exactSrc : ∀ x A, output x (src A) = x A
  localRule : ∀ j x y, (∀ l ∈ inputs j, output x l = output y l) → output x (sig j) = output y (sig j)
  decode : ∀ p x y, (∀ l ∈ side p, output x l = output y l) → x (target p) = y (target p)

attribute [instance] Scheme.fx Scheme.nx

lemma Scheme.pack (S : Scheme n) {k : ℕ} [NeZero m]
    (hs : ∀ A, (w (src A):ℝ) * bits (Fin m) ≤ k * bits (S.X (src A)))
    (ht : ∀ j, k * bits (S.X (sig j)) ≤ w (sig j) * (t:ℝ)) :
    Nonempty (Code n w t m) := by
  have h1 : ∀ A, Nonempty ((Fin (w (src A)) → Fin m) ↪ (Fin k → S.X (src A))) := by
    intro A
    apply IC.bits_embed
    rw [IC.bits_fun,IC.bits_fun]
    exact hs A
  have h2 : ∀ j, Nonempty ((Fin k → S.X (sig j)) ↪ Payload w t j) := by
    intro j
    apply IC.bits_embed
    unfold Payload
    rw [IC.bits_fun,IC.bits_fun,IC.bits_word]
    exact ht j
  let a := fun A => Classical.choice (h1 A)
  let b := fun j => Classical.choice (h2 j)
  let batch (x : Msg w m) (i : Fin k) := fun A => a A (x A) i
  let f (x : Msg w m) (j : Sig n) := b j fun i => S.output (batch x i) (sig j)
  have eq (x y : Msg w m) (l : Label n) (h : value f x l = value f y l) (i : Fin k) :
      S.output (batch x i) l = S.output (batch y i) l := by
    cases l with
    | inl A =>
      change S.output _ (src A) = S.output _ (src A)
      rw [S.exactSrc,S.exactSrc]
      exact congrFun (congrArg (a A) (show x A = y A from h)) i
    | inr j => exact congrFun ((b j).injective h) i
  refine ⟨⟨f,?_,?_⟩⟩
  · intro j x y h
    exact congrArg (b j) (funext fun i => S.localRule j (batch x i) (batch y i)
      (fun l hl => eq x y l (h l hl) i))
  intro p x y h
  apply (a (target p)).injective
  exact funext fun i => S.decode p (batch x i) (batch y i) (fun l hl => eq x y l (h l hl) i)

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Code, ``Gadget.Scheme.pack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
