import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Pipe
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactPack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

abbrev DataMap (n p q t M : ℕ) := (Fin n → Fin M) → Lane n p q → Fin (2^t)

def value (w : DataMap n p q t M) (x : Fin n → Fin M)
    (u v : Node G p q) : Fin (2^t) :=
  match u,v with
  | _, .inr (.inl l) => w x l
  | .inr (.inl l), _ => w x l
  | _, .inr (.inr (.inr (.inl z))) => w x z.val.1
  | .inr (.inr (.inr (.inl z))), _ => w x z.val.1
  | _, _ => ⟨0,Nat.two_pow_pos _⟩

def forwardCode (w : DataMap n p q t M) (x : Fin n → Fin M)
    (a b : Fin (size G p q)) : Fin (2^t) :=
  let u := (number G p q).symm a
  let v := (number G p q).symm b
  if Link G p q u v then value G p q w x u v else ⟨0,Nat.two_pow_pos _⟩

variable {G p q} (w : DataMap n p q t M)

theorem live (x : Fin n → Fin M) {u v : Node G p q} (h : Link G p q u v) :
    forwardCode G p q w x (number G p q u) (number G p q v) = value G p q w x u v := by
  simp [forwardCode,h]

theorem dead (x : Fin n → Fin M) (a b : Fin (size G p q))
    (h : ¬(a.val < b.val ∧ (dag G p q).adj a b = true)) :
    (forwardCode G p q w x a b).val = 0 := by
  obtain ⟨u,rfl⟩ := (number G p q).surjective a
  obtain ⟨v,rfl⟩ := (number G p q).surjective b
  have hn : ¬ Link G p q u v := fun e => h ⟨forward G p q e,(adj G p q u v).mpr e⟩
  simp [forwardCode,hn]

theorem causal (x y : Fin n → Fin M) (a : Fin (size G p q))
    (hi : ∀ c, forwardCode G p q w x c a = forwardCode G p q w y c a)
    (hs : ∀ j, (dag G p q).src j = a → x j = y j) (b : Fin (size G p q)) :
    forwardCode G p q w x a b = forwardCode G p q w y a b := by
  obtain ⟨u,rfl⟩ := (number G p q).surjective a
  obtain ⟨v,rfl⟩ := (number G p q).surjective b
  by_cases h : Link G p q u v
  · rw [live w x h,live w y h]
    have hin (c : Node G p q) (e : Link G p q c u) :
        value G p q w x c u = value G p q w y c u := by
      rw [← live w x e,← live w y e]
      exact hi _
    cases h with
    | start l => rw [show x = y from funext fun i => hs i rfl]
    | collect l => exact hin _ (.start l)
    | emit z => exact hin _ (.collect z.val.1)
    | deliver z => exact hin _ (.emit z)
  simp [forwardCode,h]
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.DataMap, ``Pipe.value, ``Pipe.forwardCode, ``Pipe.live, ``Pipe.dead, ``Pipe.causal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
