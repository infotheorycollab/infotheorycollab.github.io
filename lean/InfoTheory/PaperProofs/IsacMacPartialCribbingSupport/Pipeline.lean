import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SourceBlock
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

/-- Schedule the j-th sensing turn of source block b in channel block b+j+1. -/
def origin (B₀ r j : ℕ) : Option (Fin B₀) :=
  if h : j < r ∧ r ≤ B₀+j then some ⟨r-j-1,by omega⟩ else none

theorem origin_some {r j : ℕ} {b : Fin B₀} :
    origin B₀ r j = some b ↔ r = b.val+j+1 := by
  unfold origin
  split
  · simp only [Option.some.injEq,Fin.ext_iff]
    omega
  · simp only [reduceCtorEq,false_iff]
    omega

theorem in_range (b : Fin B₀) (j : Fin t) : b.val+j.val+1 < B₀+t := by omega

def leftPacket (r : ℕ) : S.Left := fun j =>
  match origin B₀ r j.val with
  | none => ⟨0,S.kp j⟩
  | some b => S.left (x b) (y b) j

def rightPacket (r : ℕ) : S.Right := fun j =>
  match origin B₀ r j.val with
  | none => ⟨0,S.lp j⟩
  | some b => S.right (x b) (y b) j

theorem read_left (b : Fin B₀) (j : Fin t) :
    S.leftPacket x y (b.val+j.val+1) j = S.left (x b) (y b) j := by
  rw [leftPacket,(origin_some (r:=b.val+j.val+1) (j:=j.val) (b:=b)).mpr rfl] <;> rfl

theorem read_right (b : Fin B₀) (j : Fin t) :
    S.rightPacket x y (b.val+j.val+1) j = S.right (x b) (y b) j := by
  rw [rightPacket,(origin_some (r:=b.val+j.val+1) (j:=j.val) (b:=b)).mpr rfl] <;> rfl

end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.origin, ``Sensing.origin_some, ``Sensing.in_range, ``Sensing.leftPacket, ``Sensing.rightPacket, ``Sensing.read_left, ``Sensing.read_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
