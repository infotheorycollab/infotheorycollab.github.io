import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Transit
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Networks
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Scale
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

variable {on : Bool} {c : ℝ}
variable (A : Fin M × Fin M → Bits t) (B : Fin M → Bits t)
variable (J : Msg 3 M → ℕ) (X Y : Msg 3 M → Bits t) (Z : Msg 3 M → Packet t)

def multiWire (on : Bool) (x : Msg 3 M) (u v : Fin 8) : ℕ :=
  if (coordinated on).adj u v then
    if u = 0 then pack (A (leftPair x)) else
    if u = 1 then (if v = 2 then pack (B (x 2)) else pack (Y x)) else
    if u = 2 then J x else
    if u = 3 then pack (X x) else
    if u = 5 ∨ v = 5 then pack (Z x).1 else pack (Z x).2
  else 0

theorem multi_off (x : Msg 3 M) (u v : Fin 8) (h : ¬active (coordinated on) u v) :
    multiWire A B J X Y Z on x u v = 0 := by
  have hi : ∀ i j, (coordinated on).adj i j = true → active (coordinated on) i j := by
    cases on <;> unfold active <;> decide
  exact if_neg (fun he => h (hi u v he))

theorem multi_fit (hj : ∀ x, J x < messages t c) (x : Msg 3 M) (u v : Fin 8) :
    multiWire A B J X Y Z on x u v < bandwidth t c u v := by
  have h : ∀ i j, (coordinated on).adj i j = true → i = 2 → j = 3 := by
    cases on <;> decide
  by_cases he : u = 2 ∧ v = 3
  · obtain ⟨rfl,rfl⟩ := he
    simp only [multiWire,bandwidth,if_pos (show (2:Fin 8) = 2 ∧ (3:Fin 8) = 3 from ⟨rfl,rfl⟩)]
    split
    · exact hj x
    exact msg_pos _ _
  rw [bandwidth,if_neg he]
  unfold multiWire
  split
  · rename_i ha
    rw [if_neg (show u ≠ 2 from fun hu => he ⟨hu,h u v ha hu⟩)]
    split_ifs <;> exact pack_lt _
  positivity

open Lean in
run_cmd do
  for n in #[``multiWire, ``multi_off, ``multi_fit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
