import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Reset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Thinning
open scoped Classical
namespace Strategy.Reset
variable {E F G : Experiment} {m n : ℕ} (Z : Reset E F G m n)
  {A B C D R S : Type} (P : MatrixCode E A C) (Q : MatrixCode F B D)
  (u : R ≃ A × B) (v : S ≃ C × D)

def join : MatrixCode G R S where
  u x := Z.k (P.u (u x).1) (Q.u (u x).2)
  v y := Z.l (P.v (v y).1) (Q.v (v y).2)
  d z := (u.symm ((P.d (Z.fst z)).1,(Q.d (Z.snd z)).1),
          v.symm ((P.d (Z.fst z)).2,(Q.d (Z.snd z)).2))
  a x := Z.a (P.a (u x).1) (Q.a (u x).2)
  b y := Z.b (P.b (v y).1) (Q.b (v y).2)

theorem miss_join (x : R) (y : S) (z : G.Y) :
    miss ((Z.join P Q u v).d z) (x,y) ≤
      miss (P.d (Z.fst z)) ((u x).1,(v y).1) +
      miss (Q.d (Z.snd z)) ((u x).2,(v y).2) := by
  by_cases h : ((u x).1,(v y).1) = P.d (Z.fst z)
  · by_cases e : ((u x).2,(v y).2) = Q.d (Z.snd z)
    · simp [join,miss,← h,← e]
    simp only [miss,if_pos h,if_neg e]
    split <;> norm_num
  simp only [miss,if_neg h]
  split_ifs <;> norm_num

theorem error (x : R) (y : S) :
    (Z.join P Q u v).err x y ≤ P.err (u x).1 (v y).1 + Q.err (u x).2 (v y).2 := by
  let W := G.W ((Z.join P Q u v).u x,(Z.join P Q u v).v y)
  have hl : W.map Z.fst = E.W (P.u (u x).1,P.v (v y).1) := Z.h₁ _ _ _ _
  have hr : W.map Z.snd = F.W (Q.u (u x).2,Q.v (v y).2) := Z.h₂ _ _ _ _
  unfold MatrixCode.err
  rw [← hl,← hr,project_mean W Z.fst (fun z => miss (P.d z) ((u x).1,(v y).1)),
    project_mean W Z.snd (fun z => miss (Q.d z) ((u x).2,(v y).2)),← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Z.miss_join P Q u v x y z) (W.nonneg _)
end Strategy.Reset
open Lean in
run_cmd do
  for n in #[``Strategy.Reset.join, ``Strategy.Reset.miss_join, ``Strategy.Reset.error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
