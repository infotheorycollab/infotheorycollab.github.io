import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LinkRisk
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Estimates
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Allocate
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Marginal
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

def heard (r : ℕ) :=
  (T r).sees C (F.fresh x.2 r,L.fresh y.2 r)
    (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
    (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
    (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
    (F.privatePart x.2 r) (L.privatePart y.2 r)

def idealNoise (r : ℕ) :=
  (T r).noise C (F.fresh x.2 r,L.fresh y.2 r)
    (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
    (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
    (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
    (F.privatePart x.2 r) (L.privatePart y.2 r) (Block.read a x.1 r) (Block.read c y.1 r)

def passed (r : ℕ) :=
  (T r).success C (F.fresh x.2 r,L.fresh y.2 r)
    (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
    (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
    (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
    (F.privatePart x.2 r) (L.privatePart y.2 r) (Block.read a x.1 r) (Block.read c y.1 r)

def charge (r : ℕ) :=
  (T r).risk C (F.fresh x.2 r,L.fresh y.2 r)
    (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
    (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
    (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
    (F.privatePart x.2 r) (L.privatePart y.2 r) (Block.read a x.1 r) (Block.read c y.1 r)

def total (R : ℕ) := ∑ r ∈ range R, S.charge T F L C a c x y r

theorem heard_cost (R : ℕ) :
    fault (∀ r, r < R → S.heard T F L C a c x y r) ≤ S.total T F L C a c x y R := by
  refine (fault_sum (R:=R) (S.heard T F L C a c x y) _ id).trans ?_
  exact sum_le_sum fun r _ => (T r).risk_ge C (F.fresh x.2 r,L.fresh y.2 r)
      (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
      (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
      (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
      (F.privatePart x.2 r) (L.privatePart y.2 r) (Block.read a x.1 r) (Block.read c y.1 r)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.heard, ``Sensing.idealNoise, ``Sensing.passed, ``Sensing.charge, ``Sensing.total, ``Sensing.heard_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
