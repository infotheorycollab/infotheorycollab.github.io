import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferSingle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def conditional (l : Layer X) (R : DMC X T) (z : T) : Layer X where
  U := l.U
  weight := (post (cascade l R) l.weight).row z
  row i := (post R (l.row i)).row z

lemma output_cascade (l : Layer X) (R : DMC X T) (z : T) :
    (R.joint l.mix).snd.pmf z = ((cascade l R).joint l.weight).snd.pmf z := by
  simp only [ProbDist.snd,DMC.joint,Layer.mix,cascade,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma conditional_eq (l : Layer X) (R : DMC X T) (z : T) (i : l.U) :
    (R.joint l.mix).snd.pmf z * (conditional l R z).weight.pmf i =
      l.weight.pmf i * (R.joint (l.row i)).snd.pmf z := by
  rw [output_cascade]
  exact post_eq (cascade l R) l.weight z i

lemma conditional_mix (l : Layer X) (R : DMC X T) (z : T)
    (hz : (R.joint l.mix).snd.pmf z ≠ 0) :
    (conditional l R z).mix = (post R l.mix).row z := by
  apply Split.dist_eq
  intro x
  apply mul_left_cancel₀ hz
  rw [post_eq]
  change _ * (∑ i : l.U, (conditional l R z).weight.pmf i *
    ((post R (l.row i)).row z).pmf x) = (∑ i, l.weight.pmf i * (l.row i).pmf x) * _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,conditional_eq,mul_assoc,post_eq,mul_assoc]

lemma conditional_avg (l : Layer X) (R : DMC X T) (A : DMC X Y) :
    (after l R).avg A = ∑ z, (R.joint l.mix).snd.pmf z * (conditional l R z).avg A := by
  change (∑ i : l.U × T, (l.weight.pmf i.1 * (R.joint (l.row i.1)).snd.pmf i.2) *
    A.mutualInfo ((post R (l.row i.1)).row i.2)) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  change _ = _ * (∑ i : l.U, (conditional l R z).weight.pmf i *
    A.mutualInfo ((post R (l.row i)).row z))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,conditional_eq]

theorem info_chain (l : Layer X) (R : DMC X T) (A : DMC X Y) :
    l.info (together R A) = l.info R +
      ∑ z, (R.joint l.mix).snd.pmf z * (conditional l R z).info A := by
  rw [Layer.info,Layer.info,chain,after_avg,conditional_avg,add_sub_add_comm]
  congr 1
  change (∑ z : T, (R.joint l.mix).snd.pmf z * A.mutualInfo ((post R l.mix).row z)) - _ = _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : (R.joint l.mix).snd.pmf z = 0
  · simp [hz]
  rw [Layer.info,conditional_mix l R z hz,mul_sub]

open Lean in
run_cmd do
  for n in #[``conditional, ``output_cascade, ``conditional_eq, ``conditional_mix, ``conditional_avg, ``info_chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
