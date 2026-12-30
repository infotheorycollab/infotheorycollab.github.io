import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayProject
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

variable {w : Label n → ℕ} {M t : ℕ} [NeZero M]
    (C : Gadget.Code n w t M) (e : Fin M ↪ Word t) (f : IC.Word t ↪ Word t)

def pad (x : Messages w M) (A : Part n) (i : Fin (steps A)) :
    Port → Fin (w (src A)) → Word t
  | .localR | .key => e ∘ x.2 A i
  | .outL | .outR => e ∘ (x.1 A + x.2 A i)
  | .prev | .nextInput => e ∘ x.1 A

def send (x : Messages w M) : Fragment.Payload (length w) t
  | .inl l => mask C e f x l
  | .inr (.inl p) => mask C e f x (old p.val.2)
  | .inr (.inr (.inl p)) => mask C e f x (old p.val.2)
  | .inr (.inr (.inr (⟨A,i⟩,r))) => pad e x A i r

theorem send_inj : Function.Injective (send C e f) := by
  intro x y h
  exact mask_injective C e f (funext fun l => congrFun h (kept l))

variable {x y : Messages w M}

def equalOn (x y : Messages w M) (T : Finset (Edge n)) :=
  ∀ l ∈ T, send C e f x l = send C e f y l

theorem read_inlet (j : Sig n) (l : Label n)
    (h : send C e f x (inlet j l) = send C e f y (inlet j l)) :
    value C.signal x.1 l = value C.signal y.1 l := by
  apply mask_old C e f
  by_cases hh : indirect j ∧ l ∈ inputs j
  · have ha : inlet j l = .inr (.inl ⟨(j,l),hh⟩) := dif_pos hh
    rw [ha] at h
    exact h
  have ha : inlet j l = kept (old l) := dif_neg hh
  rw [ha] at h
  exact h

theorem read_outlet (p : Sink n) (l : Label n)
    (h : send C e f x (outlet p l) = send C e f y (outlet p l)) :
    value C.signal x.1 l = value C.signal y.1 l := by
  apply mask_old C e f
  by_cases hh : relayed l ∧ l ∈ side p
  · have ha : outlet p l = .inr (.inr (.inl ⟨(p,l),hh⟩)) := dif_pos hh
    rw [ha] at h
    exact h
  have ha : outlet p l = kept (old l) := dif_neg hh
  rw [ha] at h
  exact h

theorem read_hear (A : Part n) (j : Fin (steps A+1))
    (h : equalOn C e f x y (hear (visit A j))) : x.1 A = y.1 A := by
  have he := C.decode (visit A j) x.1 y.1
    (fun l hl => read_outlet C e f _ l (h _ (mem_image_of_mem _ hl)))
  rw [visit_target] at he
  exact he

theorem read_feed (A : Part n) (j : Fin (steps A+1))
    (h : equalOn C e f x y (feed A j)) : x.1 A = y.1 A := by
  cases j using Fin.cases with
  | zero => exact read_hear C e f A 0 h
  | succ i =>
    have hw : x.1 A + x.2 A i = y.1 A + y.2 A i := funext fun k =>
      e.injective (congrFun (h (extra A i .outR) (by simp [feed])) k)
    have hr : x.2 A i = y.2 A i := funext fun k =>
      e.injective (congrFun (h (extra A i .key) (by simp [feed])) k)
    rw [hr] at hw
    exact add_right_cancel hw

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.pad, ``Relay.send, ``Relay.send_inj, ``Relay.read_inlet, ``Relay.read_outlet, ``Relay.read_hear, ``Relay.read_feed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
