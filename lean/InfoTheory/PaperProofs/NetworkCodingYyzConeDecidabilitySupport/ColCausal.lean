import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColWire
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
variable {w} {m t : ℕ}
variable (C : Code n w t m) (f : Fin m ↪ IC.Word t)

def agree (x y : Messages w m) (v : Node w) :=
  ∀ u, flow C f x u (number w v) = flow C f y u (number w v)

variable {x y : Messages w m}

lemma landed (a : Wire w) (ha : live w a)
    (h : agree C f x y (finish w a)) : data C f x a = data C f y a :=
  (recv C f x a ha).symm.trans ((h _).trans (recv C f y a ha))

lemma stored (l : Label n) (h : agree C f x y (store w l)) :
    pack C f x l = pack C f y l := by
  funext k
  exact landed C f ⟨l,none,k⟩ trivial h

lemma available (p : Port n) (h : agree C f x y (gate w p)) :
    ∀ l ∈ need p, value C.signal (splitMsg x) l = value C.signal (splitMsg y) l := by
  intro l hl
  apply (pack_iff C f x y l).mp
  funext k
  exact landed C f ⟨l,some p,k⟩ hl h

lemma at_start (a : Wire w) (h : agree C f x y (start w a))
    (hs : ∀ i, (dag w).src i = number w (start w a) → x i = y i) :
    data C f x a = data C f y a := by
  rcases a with ⟨l,(_|p),k⟩
  · cases l with
    | inl A => exact congrArg f (hs (frag w ⟨A,k⟩) rfl)
    | inr j => exact congrFun (C.localRule j _ _ (available C f (.inl j) h)) k
  · exact congrFun (stored C f l h) k

lemma causal (x y : Messages w m) (u : Fin (V w))
    (hi : ∀ i, flow C f x i u = flow C f y i u)
    (hs : ∀ i, (dag w).src i = u → x i = y i) (v : Fin (V w)) :
    flow C f x u v = flow C f y u v := by
  obtain ⟨a,rfl⟩ := (number w).surjective u
  obtain ⟨b,rfl⟩ := (number w).surjective v
  by_cases he : Link w a b
  · cases he with
    | send z hz =>
      rw [send C f _ _ hz,send C f _ _ hz]
      exact at_start C f z hi hs
    | recv z hz =>
      rw [recv C f _ _ hz,recv C f _ _ hz]
      exact (send C f x z hz).symm.trans ((hi _).trans (send C f y z hz))
  · simp [flow,adj,he]

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.landed, ``Gadget.Col.stored, ``Gadget.Col.available, ``Gadget.Col.at_start, ``Gadget.Col.causal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
