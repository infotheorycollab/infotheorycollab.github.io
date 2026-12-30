import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Adder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

abbrev Triple (M : ℕ) := (Fin M × Fin M) × Fin M

def tuple (M : ℕ) : Msg 3 M ≃ Triple M where
  toFun x := ((x 0,x 1),x 2)
  invFun p := fun i => if i = 0 then p.1.1 else if i = 1 then p.1.2 else p.2
  left_inv x := by
    funext i
    change (if i = 0 then x 0 else if i = 1 then x 1 else x 2) = x i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> rfl
  right_inv p := rfl

def bits (t : ℕ) : Bits t ≃ Fin (2^t) :=
  Fintype.equivFinOfCardEq (by simp [Bits,Fintype.card_fun])

structure Frame (N : MultiSourceDAG V 3) where
  left : Fin V
  right : Fin V
  merge : Fin V
  a : Fin V
  b : Fin V
  sink : Fin V
  inputs : ∀ w, active N w merge → w = left ∨ w = right
  upper : ∀ w, active N w a → w = merge
  lower : ∀ w, active N w b → w = merge
  outputs : ∀ w, active N w sink → w = a ∨ w = b
  internal : ∀ i, N.src i ≠ merge ∧ N.src i ≠ a ∧ N.src i ≠ b ∧ N.src i ≠ sink
  demands : ∀ i, N.dem sink i = true

variable {D : MultiSourceDAG V 3}

def Frame.read (F : Frame D) (e : Encoder D M cap) (t : ℕ) (w : Fin V)
    (x : Msg 3 M) : Bits t :=
  (bits t).symm ⟨e.send x w F.merge % (2^t),Nat.mod_lt _ (by positivity)⟩

def Frame.sum (F : Frame D) (e : Encoder D M cap) (t : ℕ) (x : Msg 3 M) :=
  addWord (F.read e t F.left x) (F.read e t F.right x)

def Frame.prescribed (F : Frame D) (e : Encoder D M cap) (t : ℕ) :=
  ∀ x y, F.sum e t x = F.sum e t y → ∀ v, e.send x F.merge v = e.send y F.merge v

open Lean in
run_cmd do
  for n in #[``Triple, ``tuple, ``bits, ``Frame.read, ``Frame.sum, ``Frame.prescribed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
