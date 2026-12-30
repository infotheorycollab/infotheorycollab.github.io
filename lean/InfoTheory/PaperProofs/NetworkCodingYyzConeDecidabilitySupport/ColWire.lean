import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColGraph
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open scoped Classical
abbrev Messages (m : ℕ) := Fin (K w) → Fin m
variable {w} {m t : ℕ}
def splitMsg (x : Messages w m) : Msg w m := fun A k => x (frag w ⟨A,k⟩)

variable (C : Code n w t m) (f : Fin m ↪ IC.Word t)

def pack (x : Messages w m) : ∀ l : Label n, Fin (w l) → IC.Word t
  | .inl A => fun k => f (splitMsg x A k)
  | .inr s => C.signal (splitMsg x) s

lemma pack_iff (x y : Messages w m) (l : Label n) :
    pack C f x l = pack C f y l ↔
    value C.signal (splitMsg x) l = value C.signal (splitMsg y) l := by
  cases l with
  | inl A =>
    change (fun k => f (splitMsg x A k)) = (fun k => f (splitMsg y A k)) ↔
      splitMsg x A = splitMsg y A
    simp only [funext_iff,f.injective.eq_iff]
  | inr s => exact Iff.rfl

def data (x : Messages w m) (a : Wire w) := pack C f x a.1 a.2.2

def raw (x : Messages w m) : Node w → Node w → IC.Word t
  | .inr (.inr (.inr a)), _ => data C f x a
  | _, .inr (.inr (.inr a)) => data C f x a
  | _, _ => 0

def flow (x : Messages w m) (u v : Fin (V w)) : IC.Word t :=
  if u.val < v.val ∧ (dag w).adj u v = true then
    raw C f x ((number w).symm u) ((number w).symm v) else 0

lemma disabled (x : Messages w m) (u v : Fin (V w))
    (h : ¬ (u.val < v.val ∧ (dag w).adj u v = true)) : (flow C f x u v).val = 0 := by
  rw [flow,if_neg h]; rfl

lemma active (x : Messages w m) {u v : Node w} (h : Link w u v) :
    flow C f x (number w u) (number w v) = raw C f x u v := by
  have hh : (number w u).val < (number w v).val := Fin.lt_def.mp (forward w h)
  rw [flow,if_pos ⟨hh,(adj w _ _).mpr h⟩,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

lemma send (x : Messages w m) (a : Wire w) (ha : live w a) :
    flow C f x (number w (start w a)) (number w (relay w a)) = data C f x a := by
  rw [active C f x (.send a ha)]
  rcases a with ⟨l,(_|p),k⟩
  · cases l <;> rfl
  · rfl

lemma recv (x : Messages w m) (a : Wire w) (ha : live w a) :
    flow C f x (number w (relay w a)) (number w (finish w a)) = data C f x a := by
  rw [active C f x (.recv a ha)]
  rfl

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.pack_iff, ``Gadget.Col.disabled, ``Gadget.Col.active, ``Gadget.Col.send, ``Gadget.Col.recv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
