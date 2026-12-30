import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Disclosure
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TestMass
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y K Z : Type} [Fintype X] [Fintype Y] [Fintype K]
  (p : ProbDist X) (q : ProbDist Y) (v : X → Y → Z) (g : X → K)

def matchMass (x : X) (y : Y) := ∑ z, if v z y = v x y then p.pmf z else 0

def prefixEntropy := average p q fun x y => -log2 (matchMass p v x y)

theorem prefix_chain (h : ∀ x z y, g x = g z → v x y = v z y) :
    prefixEntropy p q v + uncertainty p q v g = shannonEntropy (p.map g) := by
  have num (x : X) (y : Y) :
      (∑ z, if v z y = v x y then p.pmf z * (if g z = g x then 1 else 0) else 0) =
        (p.map g).pmf (g x) := by
    unfold ProbDist.map
    apply sum_congr rfl
    intro z _
    by_cases e : g z = g x
    · simp [h z x y e,e]
    simp [e]
  have ent : shannonEntropy (p.map g) = ∑ x, p.pmf x * -log2 ((p.map g).pmf (g x)) := by
    rw [← project_mean p g (fun i => -log2 ((p.map g).pmf i))]
    simp only [mul_neg,sum_neg_distrib,Decode.entropy_log,neg_neg]
  rw [ent,prefixEntropy,uncertainty,average,average,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simp [← hx]
  rw [← mul_add,← sum_add_distrib]
  congr 1
  refine Eq.trans (b := ∑ y, q.pmf y * -log2 ((p.map g).pmf (g x))) ?_
    (by rw [← sum_mul,q.sum_one,one_mul])
  refine sum_congr rfl fun y _ => ?_
  have hm : 0 < matchMass p v x y := by
    apply hx.trans_le
    simpa [matchMass] using single_le_sum (f:=fun z => if v z y = v x y then p.pmf z else 0)
      (fun z _ => by split <;> [exact p.nonneg z;exact le_rfl]) (mem_univ x)
  have hg := hx.trans_le (Decode.side_lower p g x)
  rw [num,← mul_add]
  unfold matchMass at *
  simp only [log2,Real.log_div hg.ne' hm.ne']
  ring
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.matchMass, ``Dialogue.prefixEntropy, ``Dialogue.prefix_chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
