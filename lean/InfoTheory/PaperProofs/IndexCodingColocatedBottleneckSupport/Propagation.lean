import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Pipe
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Reliable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

variable {G p q} {F : Wire (size G p q) n t M} {S : Finset (Inputs n M)}

def signal (G : IndexCodingInstance n) (p q : ℕ) (F : Wire (size G p q) n t M)
    (j : Hub n) (x : Inputs n M) (k : Fin (width p q j)) :=
  F x (number G p q (entry G p q ⟨j,k⟩)) (number G p q (hub G p q j))

variable (h : Reliable (dag G p q) F S) {x y : Inputs n M}

def agree (G : IndexCodingInstance n) (p q : ℕ) (F : Wire (size G p q) n t M)
    (x y : Inputs n M) (v : Node G p q) :=
  ∀ w, F x w (number G p q v) = F y w (number G p q v)

include h

theorem incoming {v : Node G p q}
    (a : ∀ u, Link G p q u v → F x (number G p q u) (number G p q v) =
      F y (number G p q u) (number G p q v)) : agree G p q F x y v := by
  intro w
  obtain ⟨u,rfl⟩ := (number G p q).surjective w
  by_cases ha : Link G p q u v
  · exact a u ha
  have hd : ¬ ((number G p q u).val < (number G p q v).val ∧
      (dag G p q).adj (number G p q u) (number G p q v) = true) :=
    fun hh => ha ((adj G p q u v).mp hh.2)
  exact Fin.ext ((h.dead x _ _ hd).trans (h.dead y _ _ hd).symm)

theorem from_hub (j : Hub n) (he : signal G p q F j x = signal G p q F j y) :
    ∀ v, F x (number G p q (hub G p q j)) v = F y (number G p q (hub G p q j)) v := by
  apply h.causal
  · apply incoming h
    intro u hu
    cases hu with
    | collect l => exact congrFun he l.2
  exact fun i hi => by cases (number G p q).injective hi

theorem from_branch (z : Output G p q)
    (he : signal G p q F z.val.1.1 x = signal G p q F z.val.1.1 y) :
    ∀ v, F x (number G p q (branch G p q z)) v = F y (number G p q (branch G p q z)) v := by
  apply h.causal
  · apply incoming h
    intro u hu
    cases hu with
    | emit z => exact from_hub h _ he _
  exact fun i hi => by cases (number G p q).injective hi

theorem terminal (hx : x ∈ S) (hy : y ∈ S) (r : Terminal n)
    (he : ∀ j, listens G r j → signal G p q F j x = signal G p q F j y) :
    x r.2 = y r.2 := by
  apply h.recover x hx y hy (number G p q (sink G p q r)) r.2 ((dem G p q _ _).mpr (.ask r))
  · apply incoming h
    intro u hu
    cases hu with
    | deliver z => exact from_branch h z (he _ z.property) _
  exact fun i hi => by cases (number G p q).injective hi
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.signal, ``Pipe.agree, ``Pipe.incoming, ``Pipe.from_hub, ``Pipe.from_branch, ``Pipe.terminal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
