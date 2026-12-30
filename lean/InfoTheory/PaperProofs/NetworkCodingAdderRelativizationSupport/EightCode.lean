import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.MultiCausal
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

theorem eight_code (hm : M^2 ≤ 2^t) (hc : ∀ x, J x < messages t c)
    (hj : on = false → ∀ x y, J x = J y)
    (hx : ∀ x y : Msg 3 M, leftPair x = leftPair y → J x = J y → X x = X y)
    (hy : ∀ x y : Msg 3 M, x 2 = y 2 → Y x = Y y) (hz : Effect X Y Z) :
    ∃ a : Encoder (coordinated on) M (bandwidth t c), Computes (eight on) a X Y Z := by
  obtain ⟨f,g,hf,hg⟩ := route_letters hm
  let a : Encoder (coordinated on) M (bandwidth t c) :=
    ⟨multiWire f g J X Y Z on,multi_off f g J X Y Z,multi_fit f g J X Y Z hc,
      multi_causal f g J X Y Z hf hg hj hx hy hz⟩
  refine ⟨a,fun _ => rfl,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl⟩
  intro x y h v
  change multiWire f g J X Y Z on x 4 v = multiWire f g J X Y Z on y 4 v
  simp [multiWire,h]

theorem eight_demand (on : Bool) :
    ∀ v i, (coordinated on).dem v i = true → v = (eight on).sink := by
  cases on <;> decide

theorem implements_eight (on : Bool) (c : ℝ) (hm : M^2 ≤ 2^t) :
    Implements (eight on) (bandwidth t c) M t := by
  refine ⟨eight_demand on,?_⟩
  intro f g Z hz
  exact eight_code (fun _ => 0) _ _ Z hm (fun _ => msg_pos t c)
    (fun _ _ _ => rfl) (fun _ _ he _ => congrArg f he) (fun _ _ he => congrArg g he) hz

open Lean in
run_cmd do
  for n in #[``eight_code, ``eight_demand, ``implements_eight] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
