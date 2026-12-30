import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Actual
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Reachable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue
open scoped Classical
variable {R S X Y G H : Type} [Fintype R] [Fintype S] [Fintype X] [Fintype Y]
  [Fintype G] [Fintype H] {n : ℕ}

namespace Policy
variable (P : Policy R S X Y G H n) (p : ProbDist R) (q : ProbDist S) (l : List (G × H))

variable (z : Fin n → Node R S X Y G H)

variable [NeZero n]

theorem positive_input (x : R) (y : S) (hx : 0 < p.pmf x) (hy : 0 < q.pmf y) (i : Fin n) :
    let v := P.history p q l z (List.finRange n) x y i
    0 < (P.cloud p q l z).law.pmf (v.f x,v.k y) := by
  intro v
  have hv := P.valid_path p q l z (List.finRange n) hx hy i (List.mem_finRange i)
  let U := P.cloud p q l z
  let e := Fintype.equivFin (index R S n)
  let j := e (x,y,i)
  have hw : 0 < U.w.pmf j := by
    refine lt_of_lt_of_le ?_ (Decode.side_lower (uniformTime p q n) e (x,y,i))
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    exact mul_pos hx (mul_pos hy (by simpa only [ProbDist.uniform,Fintype.card_fin] using div_pos (zero_lt_one : (0:ℝ) < 1) hn))
  have ht : 0 < (U.atLabel j).pmf (v.f x,v.k y) := by
    simp only [U,Cloud.atLabel,cloud,j,e,Equiv.symm_apply_apply,ProbDist.prod]
    exact mul_pos hv.2.1 hv.2.2
  exact (mul_pos hw ht).trans_le (single_le_sum
    (f:=fun k => U.w.pmf k * (U.atLabel k).pmf (v.f x,v.k y))
    (fun k _ => mul_nonneg (U.w.nonneg k) ((U.atLabel k).nonneg _)) (mem_univ j))

end Policy
open Lean in
run_cmd do
  for n in #[``Policy.positive_input] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
