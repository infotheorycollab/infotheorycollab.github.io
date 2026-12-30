import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.SixWire
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

theorem implements_six (M t : ℕ) : Implements six (units 6 t) M t := by
  refine ⟨by decide,?_⟩
  intro f g Z hz
  let X := fun x : Msg 3 M => f (leftPair x)
  let Y := fun x : Msg 3 M => g (x 2)
  let e : Encoder star M (units 6 t) :=
    ⟨starWire X Y Z,star_off X Y Z,star_fit X Y Z,star_causal X Y Z
      (fun _ _ h k => congrArg f (Prod.ext h k)) (fun _ _ h => congrArg g h) hz⟩
  refine ⟨e,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x y h v
  change starWire X Y Z x 2 v = starWire X Y Z y 2 v
  simp [starWire,h]

def StarAdder : Policy star := fun {t _} e => six.prescribed e t

open Lean in
run_cmd do
  for n in #[``implements_six, ``StarAdder] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
