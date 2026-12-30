import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tags
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Crib
variable {A B D E X Y G H O U V J K : Type} {m t b : ℕ}

namespace Sensing
variable [Fintype A] [Fintype B]
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)

open Block Record
variable {n : ℕ} [NeZero m] {M N : Type} [Fintype M] [Fintype N]
  [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  (a : A) (c : B) (d : G × H)
  (g : X → G) (h : Y → H)
  (u : M → ℕ → U) (v : N → ℕ → V)
  (j : M → ℕ → J) (k : N → ℕ → K) (u₀ : U) (v₀ : V)

variable (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n))
    (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
    (x : Record M A n) (y : Record N B n)

def recoverRight (w : Logbook M N A B X Y G H n) (r : Fin b) : S.Right :=
  fun i => (S.fromY T (u x.2) v₀ (fun s l => (tags d w s l).2) (r.val+i.val+1+1)).2 i

def recoverLeft (w : Logbook M N A B X Y G H n) (r : Fin b) : S.Left :=
  fun i => (S.fromX T (v y.2) u₀ (fun s l => (tags d w s l).1) (r.val+i.val+1+1)).2 i

theorem recover_eq (b R : ℕ) (hr : R*m ≤ n)
    (hx : ∀ i, i < R → S.bookX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) g i)
    (hy : ∀ i, i < R → S.bookY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) h i) (hb : b+t ≤ R) (r : Fin b) :
    let w := S.logbook T a c d g h u v j k (u x.2 0) (v y.2 0) p q z x y b
    S.recoverRight T d u (v y.2 0) x w r =
      S.right (view a x.1 r) (view c y.1 r) ∧
    S.recoverLeft T d v (u x.2 0) y w r =
      S.left (view a x.1 r) (view c y.1 r) := by
  intro w
  have he := S.tags_eq T a c d g h u v j k p q z x y b R hr hx hy
  constructor
  · funext i
    have hi := (in_range r i).trans_le hb
    unfold recoverRight
    rw [S.receiveY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) h _
      (fun s hs => hy s (hs.trans_le hi))]
    · simpa using S.read_right
        (view a x.1) (view c y.1) r i
    · intro s hs
      funext l
      exact congrArg Prod.snd (he s (hs.trans_le hi) l)
  · funext i
    have hi := (in_range r i).trans_le hb
    unfold recoverLeft
    rw [S.receiveX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) g _
      (fun s hs => hx s (hs.trans_le hi))]
    · simpa using S.read_left
        (view a x.1) (view c y.1) r i
    · intro s hs
      funext l
      exact congrArg Prod.fst (he s (hs.trans_le hi) l)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.recoverRight, ``Sensing.recoverLeft, ``Sensing.recover_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
