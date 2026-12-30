import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayMask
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

theorem valid (z : Edge n) (x y : Messages w M)
    (h : equalOn C e f x y (adj z)) : send C e f x z = send C e f y z := by
  rcases z with (((A|j)|(⟨A,i⟩|⟨A,i⟩))|(a|(b|⟨⟨A,i⟩,r⟩)))
  · exact congrArg (fun z => e ∘ z) (read_feed C e f A (Fin.last _) h)
  · have hs := C.localRule j x.1 y.1
      (fun l hl => read_inlet C e f j l (h _ (mem_image_of_mem (inlet j) hl)))
    exact congrArg (fun z => f ∘ z) hs
  · have hh : x.1 A + x.2 A i = y.1 A + y.2 A i := funext fun k =>
      e.injective (congrFun (h (extra A i .outL) (mem_insert_self _ _)) k)
    have he : x.1 A = y.1 A := funext fun k =>
      e.injective (congrFun (h (extra A i .nextInput) (by simp [adj])) k)
    rw [he] at hh
    have hxy : x.2 A i = y.2 A i := add_left_cancel hh
    exact congrArg (fun z => e ∘ z) hxy
  · have hr : x.2 A i = y.2 A i := funext fun k =>
      e.injective (congrFun (h (extra A i .localR) (mem_insert_self _ _)) k)
    have he : x.1 A = y.1 A := funext fun k =>
      e.injective (congrFun (h (extra A i .prev) (by simp [adj])) k)
    change e ∘ (x.1 A + x.2 A i) = e ∘ (y.1 A + y.2 A i)
    rw [he,hr]
  · exact h (kept (old a.val.2)) (mem_singleton_self _)
  · exact h (kept (old b.val.2)) (mem_singleton_self _)
  cases r with
  | prev => exact congrArg (fun z => e ∘ z) (read_feed C e f A i.castSucc h)
  | nextInput => exact congrArg (fun z => e ∘ z) (read_hear C e f A i.succ h)
  | outL | outR => exact h (kept (bottleneck A i)) (mem_singleton_self _)
  | localR | key => exact h (kept (fresh A i)) (mem_singleton_self _)

theorem realize (w : Label n → ℕ) : Route.Lift (expanded w) w (Lifted.sources w).card := by
  intro t M hM ht C
  letI : NeZero M := ⟨hM.ne'⟩
  have he : Fintype.card (IC.Word t) = Fintype.card (Word t) := by
    simp [IC.Word,Word]
  let f := (Fintype.equivOfCardEq he).toEmbedding
  let e : Fin M ↪ Word t := (Fin.castLEEmb ht).trans f
  rw [← messageSize]
  exact Fragment.pack_bound _ (rules n) (send C e f) (send_inj C e f) (valid C e f)

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.valid, ``Relay.realize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
