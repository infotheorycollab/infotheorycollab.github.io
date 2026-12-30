import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Recover
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Scatter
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

def estimateX (b : ℕ) (d₀ : D) (i : Fin n) (w : Logbook M N A B X Y G H n)
    (x : Record M A n) :=
  scatter d₀ (fun r : Fin b => S.aHat (view a x.1 r) (S.recoverRight T d u v₀ x w r)) i

def estimateY (b : ℕ) (e₀ : E) (i : Fin n) (w : Logbook M N A B X Y G H n)
    (y : Record N B n) :=
  scatter e₀ (fun r : Fin b => S.bHat (view c y.1 r) (S.recoverLeft T d v u₀ y w r)) i

theorem estimates (b R : ℕ) (hr : R*m ≤ n)
    (hx : ∀ i, i < R → S.bookX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) g i)
    (hy : ∀ i, i < R → S.bookY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) h i) (hb : b+t ≤ R)
    (d₀ : D) (e₀ : E) (hbm : b*m ≤ n) (r : Fin b) (i : Fin m) :
    let w := S.logbook T a c d g h u v j k (u x.2 0) (v y.2 0) p q z x y b
    let α := view a x.1 r
    let β := view c y.1 r
    S.estimateX T a d u (v y.2 0) b d₀ (offset hbm r i) w x = S.aHat α (S.right α β) i ∧
    S.estimateY T c d v (u x.2 0) b e₀ (offset hbm r i) w y = S.bHat β (S.left α β) i := by
  obtain ⟨h₁,h₂⟩ := S.recover_eq T a c d g h u v j k p q z x y b R hr hx hy hb r
  simp only [estimateX,estimateY,scatter_at,h₁,h₂,and_self]
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.estimateX, ``Sensing.estimateY, ``Sensing.estimates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
