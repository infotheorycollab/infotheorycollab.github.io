import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferFlatten
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def erase (A : DMC X Y) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DMC X (Option Y) where
  trans x y := match y with
    | none => 1-t
    | some z => t*A.trans x z
  nonneg x y := by
    cases y with
    | none => exact sub_nonneg.mpr ht.2
    | some z => exact mul_nonneg ht.1 (A.nonneg x z)
  sum_one x := by
    rw [Fintype.sum_option]
    change 1-t + (∑ z, t*A.trans x z) = 1
    rw [← Finset.mul_sum,A.sum_one]
    ring

lemma entropy_option (P : ProbDist Y) (Q : ProbDist (Option Y)) {t : ℝ} (ht : 0 ≤ t)
    (hn : Q.pmf none = 1-t) (hs : ∀ y, Q.pmf (some y) = t*P.pmf y) :
    shannonEntropy Q = binaryEntropy t + t*shannonEntropy P := by
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_option,hn]
  simp_rw [hs,InfoTheory.Bridge.negPLogP_mul ht (P.nonneg _)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,P.sum_one]
  ring

lemma erase_info (A : DMC X Y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (P : ProbDist X) :
    (erase A t ht).mutualInfo P = t*A.mutualInfo P := by
  have ho : shannonEntropy (((erase A t ht).joint P).snd) =
      binaryEntropy t + t*shannonEntropy (A.joint P).snd := by
    apply entropy_option _ _ ht.1
    · change (∑ x, P.pmf x * (1-t)) = _
      rw [← Finset.sum_mul,P.sum_one,one_mul]
    · intro y
      change (∑ x, P.pmf x * (t*A.trans x y)) = t * ∑ x, P.pmf x * A.trans x y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have hr (x : X) : shannonEntropy (dmcRow (erase A t ht) x) =
      binaryEntropy t + t*shannonEntropy (dmcRow A x) :=
    entropy_option _ _ ht.1 rfl (fun _ => rfl)
  rw [expand,expand,ho]
  simp_rw [hr,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,P.sum_one]
  rw [mul_sub t,Finset.mul_sum]
  have h : (∑ x, P.pmf x * (t * shannonEntropy (dmcRow A x))) =
      ∑ x, t * (P.pmf x * shannonEntropy (dmcRow A x)) :=
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [h]
  ring

theorem equivalent_info (A : DMC X Y) (B : DMC X Z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h₁ : Degrades B (erase A t ht)) (h₂ : Degrades (erase A t ht) B) (P : ProbDist X) :
    B.mutualInfo P = t*A.mutualInfo P := by
  rw [← erase_info A ht P]
  exact le_antisymm (ClassA.ln_mc (ClassA.degrades_ln h₂) P)
    (ClassA.ln_mc (ClassA.degrades_ln h₁) P)

open Lean in
run_cmd do
  for n in #[``erase, ``entropy_option, ``erase_info, ``equivalent_info] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
