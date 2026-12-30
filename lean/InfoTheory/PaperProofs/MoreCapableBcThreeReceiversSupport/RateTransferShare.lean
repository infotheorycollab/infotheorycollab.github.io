import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPosterior
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def share (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X) : Layer X where
  U := l.U ⊕ r.U
  weight := {
    pmf := Sum.elim (fun i => t*l.weight.pmf i) (fun i => (1-t)*r.weight.pmf i)
    nonneg := by
      rintro (i|i)
      · exact mul_nonneg ht.1 (l.weight.nonneg i)
      · exact mul_nonneg (sub_nonneg.mpr ht.2) (r.weight.nonneg i)
    sum_one := by
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,
        l.weight.sum_one,r.weight.sum_one]
      ring }
  row := Sum.elim l.row r.row

lemma sum_share (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X)
    (f : l.U → ℝ) (g : r.U → ℝ) :
    (∑ i, (share t ht l r).weight.pmf i * Sum.elim f g i) =
    t*(∑ i, l.weight.pmf i * f i) + (1-t)*(∑ i, r.weight.pmf i * g i) := by
  refine (Fintype.sum_sum_type (fun i : l.U ⊕ r.U =>
    (share t ht l r).weight.pmf i * Sum.elim f g i)).trans ?_
  simp only [share,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]

lemma share_avg (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X) (A : DMC X Y) :
    (share t ht l r).avg A = t*l.avg A + (1-t)*r.avg A := by
  refine (Fintype.sum_sum_type (fun i : l.U ⊕ r.U =>
    (share t ht l r).weight.pmf i * A.mutualInfo ((share t ht l r).row i))).trans ?_
  simp only [Layer.avg,share,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]

def two (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X) : Layer X where
  U := Bool
  weight := ProbDist.bernoulli t ht.1 ht.2
  row i := if i then l.mix else r.mix

lemma share_mi (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X) (A : DMC X Y) :
    t*A.mutualInfo l.mix + (1-t)*A.mutualInfo r.mix ≤ A.mutualInfo (share t ht l r).mix := by
  have h : (share t ht l r).mix = (two t ht l r).mix := by
    unfold Layer.mix
    congr
    funext x
    refine (Fintype.sum_sum_type (fun i : l.U ⊕ r.U =>
      (share t ht l r).weight.pmf i * ((share t ht l r).row i).pmf x)).trans ?_
    refine Eq.trans ?_ (Fintype.sum_bool (fun i : Bool =>
      (two t ht l r).weight.pmf i * ((two t ht l r).row i).pmf x)).symm
    simp [share,two,ProbDist.bernoulli,Layer.mix,Finset.mul_sum,mul_assoc,add_comm]
  rw [h]
  refine le_trans (le_of_eq ?_) (avg_le (two t ht l r) A)
  symm
  refine (Fintype.sum_bool (fun i : Bool =>
    (two t ht l r).weight.pmf i * A.mutualInfo ((two t ht l r).row i))).trans ?_
  simp [two,ProbDist.bernoulli,add_comm]

lemma share_info (t : ℝ) (ht : t ∈ Icc 0 1) (l r : Layer X) (A : DMC X Y) :
    t*l.info A + (1-t)*r.info A ≤ (share t ht l r).info A := by
  simp only [Layer.info,share_avg]
  linarith only [share_mi t ht l r A]

open Lean in
run_cmd do
  for n in #[``share, ``sum_share, ``share_avg, ``two, ``share_mi, ``share_info] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
