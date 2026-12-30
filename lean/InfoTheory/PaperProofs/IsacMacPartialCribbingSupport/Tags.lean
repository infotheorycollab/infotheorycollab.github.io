import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.NoCollision
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicTag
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

abbrev Logbook (M N A B X Y G H : Type) [Fintype X] [Fintype Y] (n : ℕ) :=
  Fin n → Node (Record M A n) (Record N B n) X Y G H

def tags (w : Logbook M N A B X Y G H n) (r : ℕ) (i : Fin m) :=
  read d (fun j => (w j).obs) r i

def logbook (b : ℕ) :=
  (S.frame T a c d g h u v j k u₀ v₀ b n).history p q [] z (List.finRange n) x y

theorem tags_eq (b R : ℕ) (hr : R*m ≤ n)
    (hx : ∀ i, i < R → S.bookX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) g i)
    (hy : ∀ i, i < R → S.bookY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) h i)
    (r : ℕ) (hR : r < R) (i : Fin m) :
    tags d (S.logbook T a c d g h u v j k (u x.2 0) (v y.2 0) p q z x y b) r i =
    (g (S.idealX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) r i),
     h (S.idealY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) r i)) := by
  let P := S.frame T a c d g h u v j k (u x.2 0) (v y.2 0) b n
  let w := useAt r i ((Nat.mul_le_mul_right m hR).trans hr)
  unfold tags Block.read
  rw [dif_pos (show r*m+i.val < n from w.isLt)]
  refine (P.correct_tag p q [] z (List.finRange n) x y w (by simp)).trans ?_
  exact congrArg (fun e : X × Y => (g e.1,h e.2))
    (S.no_collision T a c d g h u v j k p q z x y b R hr hx hy r hR i)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.tags, ``Sensing.logbook, ``Sensing.tags_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
