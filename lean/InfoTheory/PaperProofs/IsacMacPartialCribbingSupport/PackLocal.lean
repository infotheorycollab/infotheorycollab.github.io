import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Pipeline
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Bridge Filter
variable {t m : ℕ}

namespace Sensing
variable {B₀ : ℕ} (S : Sensing A B D E m t)
  (x : Fin B₀ → Fin m → A) (y : Fin B₀ → Fin m → B)

def sendLeft (r : ℕ) (h : ℕ → S.Right) : S.Left := fun j =>
  match origin B₀ r j.val with
  | none => ⟨0,S.kp j⟩
  | some b => S.encodeLeft (x b) (fun i => h (b.val+i.val+1) i) j

theorem packed_left (r : ℕ) (x' : Fin B₀ → Fin m → A) (h : ℕ → S.Right)
    (hs : ∀ b : Fin B₀, b.val < r → x' b = x b)
    (hh : ∀ a, a < r → h a = S.rightPacket x y a) :
    S.sendLeft x' r h = S.leftPacket x y r := by
  funext j
  unfold sendLeft leftPacket
  cases he : origin B₀ r j.val with
  | none => rfl
  | some b =>
    have he' := origin_some.mp he
    simp only [hs b (by omega)]
    apply S.send_left
    intro i hi
    rw [hh _ (by omega),read_right]

def sendRight (r : ℕ) (h : ℕ → S.Left) : S.Right := fun j =>
  match origin B₀ r j.val with
  | none => ⟨0,S.lp j⟩
  | some b => S.encodeRight (y b) (fun i => h (b.val+i.val+1) i) j

theorem packed_right (r : ℕ) (y' : Fin B₀ → Fin m → B) (h : ℕ → S.Left)
    (hs : ∀ b : Fin B₀, b.val < r → y' b = y b)
    (hh : ∀ a, a < r → h a = S.leftPacket x y a) :
    S.sendRight y' r h = S.rightPacket x y r := by
  funext j
  unfold sendRight rightPacket
  cases he : origin B₀ r j.val with
  | none => rfl
  | some b =>
    have he' := origin_some.mp he
    simp only [hs b (by omega)]
    apply S.send_right
    intro i hi
    rw [hh _ (by omega),read_left]
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.sendLeft, ``Sensing.packed_left, ``Sensing.sendRight, ``Sensing.packed_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
