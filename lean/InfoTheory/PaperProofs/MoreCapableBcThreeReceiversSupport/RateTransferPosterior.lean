import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferOrders
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Scaled
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def after (l : Layer X) (A : DMC X Y) : Layer X where
  U := l.U × Y
  weight := (cascade l A).joint l.weight
  row i := (post A (l.row i.1)).row i.2

lemma after_mix (l : Layer X) (A : DMC X Y) : (after l A).mix = l.mix := by
  have h (i : l.U) (x : X) :
      ∑ y, ((A.joint (l.row i)).snd).pmf y * ((post A (l.row i)).row y).pmf x = (l.row i).pmf x :=
    congrArg (fun p : ProbDist X => p.pmf x) (post_mix A (l.row i))
  unfold Layer.mix
  congr
  funext x
  refine (Fintype.sum_prod_type (fun u : l.U × Y =>
    (after l A).weight.pmf u * ((after l A).row u).pmf x)).trans ?_
  simp only [after,cascade,DMC.joint,mul_assoc,← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (l.weight.pmf i * ·) (h i x)

lemma after_avg (l : Layer X) (A : DMC X Y) (B : DMC X Z) :
    l.avg (together A B) = l.avg A + (after l A).avg B := by
  unfold Layer.avg
  simp_rw [chain,mul_add,Finset.sum_add_distrib]
  congr 1
  symm
  refine (Fintype.sum_prod_type (fun u : l.U × Y =>
    (after l A).weight.pmf u * B.mutualInfo ((after l A).row u))).trans ?_
  simp only [after,cascade,DMC.joint,Layer.avg,post,Finset.mul_sum,mul_assoc] <;> rfl

lemma avg_swap (l : Layer X) (A : DMC X Y) (B : DMC X Z) :
    l.avg (together A B) = l.avg (together B A) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [swap]

lemma avg_mid (l : Layer X) (A : DMC X Y) (B : DMC X Z) :
    (after l A).avg B ≤ l.avg B := by
  rw [← add_le_add_iff_left (l.avg A),← after_avg]
  unfold Layer.avg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := avg_le (post A (l.row i)) B
  rw [post_mix] at h
  rw [chain,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (l.weight.nonneg i)

lemma together_le (P : ProbDist X) (A : DMC X Y) (B : DMC X Z) :
    (together A B).mutualInfo P ≤ A.mutualInfo P + B.mutualInfo P := by
  have h := avg_le (post A P) B
  rw [post_mix] at h
  rw [chain]
  exact add_le_add_right h _

/-- Split off one coordinate. The two conditional cross terms coincide because
both orders expand the same averaged mutual information. -/
theorem split_two (l : Layer X) (A : DMC X Y) (B : DMC X Z) (R : DMC X T) (S : DMC X V) :
    l.info (together B S) ≤ (after l R).info B + (after l B).info S ∧
    l.info (together B S) + l.avg (together A R) ≤
      (after l R).info B + (after l R).avg A + ((after l B).info S + (after l B).avg R) ∧
    (together A R).mutualInfo l.mix ≤ A.mutualInfo (after l R).mix + R.mutualInfo (after l B).mix := by
  have c := avg_swap l B R
  rw [after_avg,after_avg] at c
  rw [avg_swap l A R]
  simp only [Layer.info,after_mix,after_avg]
  have h := together_le l.mix B S
  exact ⟨by linarith [avg_mid l R B], by linarith, together_le ..⟩

open Lean in
run_cmd do
  for n in #[``after, ``after_mix, ``after_avg, ``avg_swap, ``avg_mid, ``together_le, ``split_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
