import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Noise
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

theorem penalty_bound (R : ℕ) (hr : R*m ≤ n) (hb : b < R) :
    Decode.penalty (piProdDist (S.channelLaw T F L C a c d z x y))
      (S.receiver T F L a c o (x.1,y.1)) (x.2,y.2) ≤ S.total T F L C a c x y R := by
  let P := piProdDist (S.channelLaw T F L C a c d z x y)
  by_cases good : ∀ r, r < R → S.heard T F L C a c x y r
  · refine (Decode.penalty_le (R:=R) P _ _
      (fun r out => S.passed T F L C a c x y r (Block.read o out r)) ?_).trans ?_
    · intro out h
      apply S.receiver_ok
      exact fun i hi => (h i (hi.trans_lt hb)).2
    · apply le_of_eq
      apply sum_congr rfl
      intro r h
      let i : Fin R := ⟨r,mem_range.mp h⟩
      let f := fun v => fault (S.passed T F L C a c x y r v)
      have hm := project_mean P (fun out => view (m:=m) o out i) f
      have hp := Block.project (S.channelLaw T F L C a c d z x y) hr i o
      rw [S.noise_eq T F L C a c d z x y R hr good i] at hp
      rw [show P.map (fun out => view (m:=m) o out i) = _ from hp] at hm
      exact hm.symm
  · have he := S.heard_cost T F L C a c x y R
    rw [fault,if_neg good] at he
    refine le_trans ?_ he
    unfold Decode.penalty
    refine le_trans (b := ∑ w, P.pmf w * 1) ?_ (by simp [P.sum_one])
    apply sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg w)
    unfold miss
    split <;> norm_num
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.penalty_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
