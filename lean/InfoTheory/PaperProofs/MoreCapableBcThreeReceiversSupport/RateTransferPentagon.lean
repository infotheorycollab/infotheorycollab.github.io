import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferShare
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def fixed (P : ProbDist X) : Layer X where
  U := Unit
  weight := ProbDist.uniform
  row _ := P

@[simp] lemma fixed_mix (P : ProbDist X) : (fixed P).mix = P := by
  apply Split.dist_eq
  intro x
  change (∑ i : (fixed P).U, (fixed P).weight.pmf i * P.pmf x) = _
  rw [← Finset.sum_mul,(fixed P).weight.sum_one,one_mul]

@[simp] lemma fixed_avg (P : ProbDist X) (A : DMC X Y) :
    (fixed P).avg A = A.mutualInfo P := by
  change (∑ i : (fixed P).U, (fixed P).weight.pmf i * A.mutualInfo P) = _
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]

theorem pentagon (A : DMC X Y) (B : DMC X Z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : Layer X) (hw : b ≤ l.info B) (hp : a+b ≤ l.info B + l.avg A)
    (hs : a+b ≤ A.mutualInfo l.mix) : (a,b) ∈ pairRegion A B := by
  refine ⟨ha,hb,?_⟩
  by_cases h : a ≤ l.avg A
  · exact ⟨l,hw,h,hs⟩
  have hpos : 0 < l.info B := by linarith
  let t := b / l.info B
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb hpos.le, (div_le_iff₀ hpos).mpr (by simpa using hw)⟩
  have he : t * l.info B = b := div_mul_cancel₀ _ hpos.ne'
  let r := fixed l.mix
  have hr : r.info B = 0 := by simp [r,Layer.info]
  refine ⟨share t ht l r,?_,?_,?_⟩
  · exact le_trans (by rw [hr,he];simp) (share_info t ht l r B)
  · change a ≤ _
    rw [share_avg,show r.avg A = _ from fixed_avg l.mix A]
    linarith only [he,mul_le_mul_of_nonneg_left hp ht.1,
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.2)]
  · refine le_trans ?_ (share_mi t ht l r A)
    rw [show r.mix = l.mix from fixed_mix _]
    change a+b ≤ _
    linarith only [hs]

open Lean in
run_cmd do
  for n in #[``fixed, ``fixed_mix, ``fixed_avg, ``pentagon] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
