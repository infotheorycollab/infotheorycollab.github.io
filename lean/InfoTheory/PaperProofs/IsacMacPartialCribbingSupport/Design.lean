import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PenaltyBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Operation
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

def design (n : ℕ) := S.frame T a c d C.g C.h F.fresh L.fresh F.privatePart L.privatePart F.seed L.seed b n

def budget (R n : ℕ) :=
  average (inputs M n C.a) (inputs N n C.b) (fun x y => S.total T F L C a c x y R)

def overhead (b m n : ℕ) (H e L : ℝ) :=
  ((b:ℝ)*(L*m) + (n - (b:ℝ)*m) * H + (b:ℝ)*m*(2*H*e)) / n

theorem estimates_good (R : ℕ) (hr : R*m ≤ n) (hb : b+t ≤ R)
    (d₀ : D) (e₀ : E) (hbm : b*m ≤ n) (r : Fin b) (i : Fin m)
    (good : ∀ r, r < R → S.heard T F L C a c x y r) :
    let P := S.design T F L C a c d n
    let w := P.active z C.a C.b x y
    let α := view a x.1 r
    let β := view c y.1 r
    S.estimateX T a d F.fresh L.seed b d₀ (offset hbm r i) w x = S.aHat α (S.right α β) i ∧
    S.estimateY T c d L.fresh F.seed b e₀ (offset hbm r i) w y = S.bHat β (S.left α β) i := by
  have he := S.estimates T a c d C.g C.h F.fresh L.fresh F.privatePart L.privatePart
    (inputs M n C.a) (inputs N n C.b) z x y b R hr
    (fun s hs => (good s hs).1) (fun s hs => (good s hs).2) hb d₀ e₀ hbm r i
  rw [F.init,L.init] at he
  exact he
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.design, ``Sensing.budget, ``Sensing.overhead, ``Sensing.estimates_good] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
