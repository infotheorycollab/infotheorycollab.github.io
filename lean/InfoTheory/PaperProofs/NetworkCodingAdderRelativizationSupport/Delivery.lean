import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Packets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

variable {F : Frame D} {X Y : Msg 3 M → Bits t} {Z : Msg 3 M → Packet t}

theorem Computes.adder (h : Computes F e X Y (fun x => splitSum (X x) (Y x))) :
    F.prescribed e t := by
  intro x y he
  apply h.2.2.1
  apply split_iff.mpr
  have hl (p : Msg 3 M) : F.read e t F.left p = X p := by
    unfold Frame.read
    simp only [h.1]
    exact unpack _ _
  have hr (p : Msg 3 M) : F.read e t F.right p = Y p := by
    unfold Frame.read
    simp only [h.2.1]
    exact unpack _ _
  simpa only [Frame.sum,hl,hr] using he

theorem Computes.delivers (h : Computes F e X Y Z)
    (hs : ∀ v i, D.dem v i = true → v = F.sink) {S : Finset (Msg 3 M)}
    (hz : Set.InjOn Z S) : Decodes e S := by
  intro v i hd x hx y hy he
  have hv := hs v i hd
  subst v
  have ha := he.1 F.a
  have hb := he.1 F.b
  rw [h.2.2.2.1,h.2.2.2.1] at ha
  rw [h.2.2.2.2,h.2.2.2.2] at hb
  exact congrFun (hz hx hy (Prod.ext (pack_injective t ha) (pack_injective t hb))) i

theorem Computes.routes (h : Computes F e X Y (fun x => (X x,Y x)))
    (hs : ∀ v i, D.dem v i = true → v = F.sink)
    (hx : ∀ x y, X x = X y → Y x = Y y → x = y) : Decodes e univ :=
  h.delivers hs (fun x _ y _ he => hx x y (congrArg Prod.fst he) (congrArg Prod.snd he))

open Lean in
run_cmd do
  for n in #[``Computes.adder, ``Computes.delivers, ``Computes.routes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
