import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Depend
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Slice
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Causal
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

def frame (b n : ℕ) : Policy (Record M A n) (Record N B n) X Y G H n where
  g := g
  h := h
  f i l x := S.transmitX T (view (b:=b) a x.1) (u x.2) (j x.2) v₀ (i.val/m)
    (fun r s => (observe d l r s).2) ⟨i.val%m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  k i l y := S.transmitY T (view (b:=b) c y.1) (v y.2) (k y.2) u₀ (i.val/m)
    (fun r s => (observe d l r s).1) ⟨i.val%m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

theorem frame_causal (b n : ℕ) :
    (S.frame T a c d g h u v j k u₀ v₀ b n).causal := by
  intro i q hi l
  constructor
  · intro x t
    simp only [frame]
    apply congrFun
    exact S.sameX T _ (u x.2) (j x.2) v₀ _ _ _ _
      (view_past a x i q hi t) (fun _ _ => rfl)
  · intro y t
    simp only [frame]
    apply congrFun
    exact S.sameY T _ (v y.2) (k y.2) u₀ _ _ _ _
      (view_past c y i q hi t) (fun _ _ => rfl)
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.frame, ``Sensing.frame_causal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
