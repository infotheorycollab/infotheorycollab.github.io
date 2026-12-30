import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCount
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FragmentPack
import Mathlib.Algebra.Group.Fin.Basic
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

variable {w : Label n → ℕ} {M t : ℕ} [NeZero M]
    (C : Gadget.Code n w t M) (e : Fin M ↪ Word t) (f : IC.Word t ↪ Word t)

def mask (x : Messages w M) : Fragment.Payload (width w) t
  | .inl (.inl A) => e ∘ x.1 A
  | .inl (.inr j) => f ∘ C.signal x.1 j
  | .inr (.inl ⟨A,i⟩) => e ∘ x.2 A i
  | .inr (.inr ⟨A,i⟩) => e ∘ (x.1 A + x.2 A i)

variable {x y : Messages w M}

theorem mask_old {l : Label n} (h : mask C e f x (old l) = mask C e f y (old l)) :
    value C.signal x.1 l = value C.signal y.1 l := by
  cases l with
  | inl A => exact funext fun i => e.injective (congrFun h i)
  | inr j => exact funext fun i => f.injective (congrFun h i)

theorem mask_fresh {A : Part n} {j : Fin (steps A)}
    (h : mask C e f x (fresh A j) = mask C e f y (fresh A j)) :
    x.2 A j = y.2 A j :=
  funext fun i => e.injective (congrFun h i)

theorem mask_sum {A : Part n} {j : Fin (steps A)}
    (h : mask C e f x (bottleneck A j) = mask C e f y (bottleneck A j)) :
    x.1 A + x.2 A j = y.1 A + y.2 A j :=
  funext fun i => e.injective (congrFun h i)

theorem mask_injective : Function.Injective (mask C e f) := by
  intro x y h
  apply Prod.ext
  · exact funext fun A => funext fun i =>
      e.injective (congrFun (congrFun h (old (src A))) i)
  exact funext fun A => funext fun i => mask_fresh C e f (congrFun h (fresh A i))

def same (x y : Messages w M) (T : Finset (Wire n)) :=
  ∀ i ∈ T, mask C e f x i = mask C e f y i

theorem at_sink (A : Part n) (i : Fin (steps A+1))
    (h : same C e f x y (observed (visit A i))) : x.1 A = y.1 A := by
  have h1 := C.decode (visit A i) x.1 y.1
    (fun l hl => mask_old C e f (h _ (mem_image_of_mem old hl)))
  rw [visit_target] at h1
  exact h1

theorem at_carry (A : Part n) (i : Fin (steps A+1))
    (h : same C e f x y (carry A i)) : x.1 A = y.1 A := by
  cases i using Fin.cases with
  | zero => exact at_sink C e f A 0 h
  | succ j =>
    simp only [carry,Fin.cases_succ] at h
    have hs := mask_sum C e f (h (bottleneck A j) (mem_insert_self _ _))
    rw [mask_fresh C e f (h (fresh A j) (by simp))] at hs
    exact add_right_cancel hs

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.mask, ``Lifted.mask_old, ``Lifted.mask_fresh, ``Lifted.mask_sum, ``Lifted.mask_injective, ``Lifted.at_sink, ``Lifted.at_carry] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
