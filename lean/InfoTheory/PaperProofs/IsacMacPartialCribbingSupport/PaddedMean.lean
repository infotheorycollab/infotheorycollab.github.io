import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.AverageLaws
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Padded
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Risk
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
namespace Block
variable {A B : Type} [Fintype A] [Fintype B] {m b n : ℕ}

theorem padded_mean (p : ProbDist A) (q : ProbDist B) (h : b*m ≤ n)
    (u : Fin n → A → B → ℝ) (v : Fin b → Fin m → A → B → ℝ)
    (H : ℝ) (cost : A → B → ℝ) (L : ℝ)
    (hu : ∀ i x y, u i x y ≤ H)
    (hv : ∀ r i x y, u (offset h r i) x y ≤ v r i x y + 2*H*cost x y)
    (hl : ∀ r, average p q (fun x y => ∑ i, v r i x y) = L) :
    ∑ i, average p q (u i) ≤ (b:ℝ) * L + (n - (b:ℝ)*m) * H +
      (b:ℝ)*m*(2*H*average p q cost) := by
  rw [← average_sum]
  refine (average_le p q (fun x y => padded h (fun i => u i x y) (fun r i => v r i x y)
    H (2*H*cost x y) (fun i => hu i x y) (fun r i => hv r i x y))).trans_eq ?_
  rw [average_add,average_add,average_const,average_scale,average_scale]
  have he : average p q (fun x y => ∑ r, ∑ i, v r i x y) = b * L := by
    rw [average_sum p q univ (fun r x y => ∑ i, v r i x y)]
    simp only [hl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [he]

theorem local_gap (u v H e : ℝ) (P : Prop) (hp : P → u = v)
    (hu : u ≤ H) (hv : -H ≤ v) (hh : 0 ≤ H) (he : Decode.fault P ≤ e) :
    u ≤ v + 2*H*e := by
  by_cases h : P
  · rw [hp h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) ((Decode.fault_nonneg P).trans he))
  · rw [Decode.fault,ite_eq_right h] at he
    nlinarith
end Block
open Lean in
run_cmd do
  for n in #[``Block.padded_mean, ``Block.local_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
