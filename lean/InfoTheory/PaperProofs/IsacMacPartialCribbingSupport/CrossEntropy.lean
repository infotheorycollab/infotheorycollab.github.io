import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Cancel
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LogMean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
namespace Xor
variable {X A K : Type} [Fintype X] [Fintype A] [Fintype K]

theorem cross_entropy (p q : ProbDist X) (hs : ∀ x, 0 < p.pmf x → 0 < q.pmf x) :
    shannonEntropy p ≤ ∑ x, p.pmf x * (-log2 (q.pmf x)) := by
  have ha : AbsCont p q := by
    intro x h
    exact le_antisymm (not_lt.mp fun hp => (hs x hp).ne' h) (p.nonneg x)
  have h : klDivergence p q = ∑ x, (p.pmf x * log2 (p.pmf x) +
      p.pmf x * (-log2 (q.pmf x))) := by
    apply sum_congr rfl
    intro x _
    split
    · rename_i hx
      rw [le_antisymm hx (p.nonneg x)]
      ring
    · rename_i hx
      have hp := not_le.mp hx
      unfold log2
      rw [Real.log_div hp.ne' (hs x hp).ne']
      ring
  rw [sum_add_distrib,entropy_log] at h
  linarith only [klDivergence_nonneg p q ha,h]

theorem conditional_score (p : ProbDist X) (a : X → A) (f : X → K) (Q : A → ProbDist K)
    (hs : ∀ x, 0 < p.pmf x → 0 < (Q (a x)).pmf (f x)) :
    shannonEntropy (p.map (fun x => (a x,f x))) - shannonEntropy (p.map a) ≤
      ∑ x, p.pmf x * (-log2 ((Q (a x)).pmf (f x))) := by
  let q : ProbDist (A × K) :=
    { pmf := fun z => (p.map a).pmf z.1 * (Q z.1).pmf z.2
      nonneg := fun z => mul_nonneg ((p.map a).nonneg _) ((Q _).nonneg _)
      sum_one := by simp [Fintype.sum_prod_type,← mul_sum,ProbDist.sum_one] }
  let g := fun x => (a x,f x)
  have hg (x : X) (hx : 0 < p.pmf x) : 0 < q.pmf (g x) :=
    mul_pos (hx.trans_le (side_lower p a x)) (hs x hx)
  have ha : ∀ z, 0 < (p.map g).pmf z → 0 < q.pmf z := by
    intro z hz
    by_contra! hn
    apply hz.not_ge
    apply sum_nonpos
    intro x _
    split
    · rename_i he
      exact not_lt.mp fun hx => hn.not_gt (he ▸ hg x hx)
    · exact le_rfl
  have h := cross_entropy _ _ ha
  rw [project_mean p g (fun z => -log2 (q.pmf z))] at h
  have e : ∑ x, p.pmf x * (-log2 (q.pmf (g x))) =
      ∑ x, (p.pmf x * (-log2 ((Q (a x)).pmf (f x))) - p.pmf x * log2 ((p.map a).pmf (a x))) := by
    refine sum_congr rfl fun x _ => ?_
    rcases (p.nonneg x).eq_or_lt with hx|hx
    · simp [← hx]
    dsimp only [q,g]
    rw [log2_mul_pos (hx.trans_le (side_lower p a x)) (hs x hx)]
    ring
  rw [e,sum_sub_distrib,← project_mean p a (fun i => log2 ((p.map a).pmf i)),entropy_log,
    sub_neg_eq_add] at h
  exact sub_le_iff_le_add.mpr h
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.cross_entropy, ``Xor.conditional_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
