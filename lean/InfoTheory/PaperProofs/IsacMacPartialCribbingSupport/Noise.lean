import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Trial
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Block Decode Dialogue Bridge
open scoped Classical
variable {A B D E X Y G H O U V J K M N : Type} {m t b n : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype M] [Fintype N]

namespace Sensing
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (F : Stream M U J b) (L : Stream N V K b)
  (C : Channel A B X Y G H O D E)
  (a : A) (c : B) (d : G × H) (o : O)
  (z : Logbook M N A B X Y G H n)
  (x : Record M A n) (y : Record N B n)

variable [NeZero m] [NeZero n] [Nonempty M] [Nonempty N] [Nonempty O]

def channelLaw :=
  (S.frame T a c d C.g C.h F.fresh L.fresh F.privatePart L.privatePart F.seed L.seed b n).transition z C (x,y)

theorem noise_eq (R : ℕ) (hr : R*m ≤ n)
    (good : ∀ r, r < R → S.heard T F L C a c x y r) (r : Fin R) :
    S.channelLaw T F L C a c d z x y ∘ offset hr r =
      S.idealNoise T F L C a c x y r.val := by
  funext i
  have he := S.no_collision T a c d C.g C.h F.fresh L.fresh F.privatePart L.privatePart
    (inputs M n C.a) (inputs N n C.b) z x y b R hr
    (fun s hs => (good s hs).1) (fun s hs => (good s hs).2) r.val r.isLt i
  rw [F.init,L.init] at he
  have ha : Block.read a x.1 r.val i = x.1 (offset hr r i) := view_at a x.1 hr r i
  have hc : Block.read c y.1 r.val i = y.1 (offset hr r i) := view_at c y.1 hr r i
  unfold idealNoise Link.noise
  rw [ha,hc]
  exact congrArg (C.W (x.1 (offset hr r i)) (y.1 (offset hr r i))) he
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.channelLaw, ``Sensing.noise_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
