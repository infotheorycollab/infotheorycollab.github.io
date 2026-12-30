import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Played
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

theorem no_collision (b R : ℕ) (hr : R*m ≤ n)
    (hx : ∀ i, i < R → S.bookX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) g i)
    (hy : ∀ i, i < R → S.bookY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) h i)
    (r : ℕ) (hR : r < R) (i : Fin m) :
    S.played T a c d g h u v j k (u x.2 0) (v y.2 0) p q z x y b
      (useAt r i ((Nat.mul_le_mul_right m hR).trans hr)) =
    (S.idealX T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (j x.2) r i,
     S.idealY T (view (b:=b) a x.1) (view c y.1) (u x.2) (v y.2) (k y.2) r i) := by
  induction r using Nat.strong_induction_on generalizing i with
  | ind r ih =>
    obtain ⟨l,hl,he⟩ := S.played_eq T a c d g h u v j k (u x.2 0) (v y.2 0) p q z x y
      b r i ((Nat.mul_le_mul_right m hR).trans hr)
    refine he.trans (Prod.ext ?_ ?_)
    · dsimp only
      apply congrFun
      apply S.correctX T _ _ _ _ _ (k y.2) h r (fun j hj => hy j (hj.trans hR))
      intro s hs
      funext w
      have hsr := hs.trans hR
      have hv := hl s hs w ((Nat.mul_le_mul_right m hsr).trans hr)
      rw [ih s hs hsr w] at hv
      exact congrArg Prod.snd hv
    · dsimp only
      apply congrFun
      apply S.correctY T _ _ _ _ (j x.2) _ g r (fun j hj => hx j (hj.trans hR))
      intro s hs
      funext w
      have hsr := hs.trans hR
      have hv := hl s hs w ((Nat.mul_le_mul_right m hsr).trans hr)
      rw [ih s hs hsr w] at hv
      exact congrArg Prod.fst hv
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.no_collision] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
