import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Frame
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

def star : MultiSourceDAG 6 3 where
  src i := if i = 2 then 1 else 0
  adj u v := decide ((u,v) ∈ ([(0,2),(1,2),(2,3),(2,4),(3,5),(4,5)] : List (Fin 6 × Fin 6)))
  dem v _ := decide (v = 5)

def six : Frame star where
  left := 0
  right := 1
  merge := 2
  a := 3
  b := 4
  sink := 5
  inputs := by unfold active <;> decide
  upper := by unfold active <;> decide
  lower := by unfold active <;> decide
  outputs := by unfold active <;> decide
  internal := by decide
  demands := by decide

def coordinated (on : Bool) : MultiSourceDAG 8 3 where
  src i := if i = 2 then 1 else 0
  adj u v := decide ((u,v) ∈ ([(0,2),(1,2),(0,3),(3,4),(1,4),(4,5),(4,6),(5,7),(6,7)] :
    List (Fin 8 × Fin 8)) ∨ (on = true ∧ u = 2 ∧ v = 3))
  dem v _ := decide (v = 7)

def eight (on : Bool) : Frame (coordinated on) where
  left := 3
  right := 1
  merge := 4
  a := 5
  b := 6
  sink := 7
  inputs := by cases on <;> unfold active <;> decide
  upper := by cases on <;> unfold active <;> decide
  lower := by cases on <;> unfold active <;> decide
  outputs := by cases on <;> unfold active <;> decide
  internal := by cases on <;> decide
  demands := by cases on <;> decide

def bandwidth (t : ℕ) (linkRate : ℝ) : Edge 8 :=
  fun u v => if u = 2 ∧ v = 3 then messages t linkRate else 2^t

open Lean in
run_cmd do
  for n in #[``star, ``six, ``coordinated, ``eight, ``bandwidth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
