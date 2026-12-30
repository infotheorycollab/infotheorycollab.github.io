import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPosterior
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferUniform
import InfoTheory.Bridge.Mathlib
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer Split InfoTheory.Bridge

def sharp (P : ProbDist X) : Layer X where
  U := X
  weight := P
  row := point

lemma sharp_mix (P : ProbDist X) : (sharp P).mix = P := by
  cases P
  unfold Layer.mix
  congr
  funext x
  simp [sharp,point]
  exact fun h => (h (Finset.mem_univ x)).elim

lemma ln_mc {A : DMC X Y} {B : DMC X Z} (h : LN A B) : MC A B := by
  intro P
  have e := h (sharp P)
  rw [Layer.info,Layer.info,sharp_mix] at e
  simpa [sharp,Layer.avg,point_zero] using e

lemma output {A : DMC X Y} {B : DMC X Z} {Q : DMC Y Z}
    (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z)
    (P : ProbDist X) (z : Z) :
    (B.joint P).snd.pmf z = ∑ y, (A.joint P).snd.pmf y * Q.trans y z := by
  simp only [ProbDist.snd,DMC.joint,h,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem degrades_ln {A : DMC X Y} {B : DMC X Z} (h : Degrades A B) : LN A B := by
  obtain ⟨Q,hQ⟩ := h
  intro l
  rw [info_eq,info_eq]
  have e : ((dmcLiftRight (α := l.U) Q).joint ((cascade l A).joint l.weight)).snd =
      (cascade l B).joint l.weight := by
    unfold ProbDist.snd DMC.joint
    congr
    funext ⟨u,z⟩
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ y, (l.weight.pmf i * (A.joint (l.row i)).snd.pmf y) *
      (if i = u then Q.trans y z else 0)) = l.weight.pmf u * (B.joint (l.row u)).snd.pmf z
    rw [Finset.sum_eq_single u]
    · rw [output hQ,Finset.mul_sum]
      simp [mul_assoc]
    · intro i _ hi
      simp [hi]
    · simp
  have k := mutualInfo_channel_right_le ((cascade l A).joint l.weight) Q
  rw [e] at k
  exact k

/-- The posterior comparison behind the Nair–Wang past replacement. -/
lemma post_le {A : DMC X Y} {B : DMC X Z} (h : LN A B) (R : DMC X T) (P : ProbDist X) :
    (post A P).avg R ≤ (post B P).avg R := by
  have h₁ := h (post R P)
  rw [Layer.info,Layer.info,post_mix] at h₁
  linarith [chain A R P,chain B R P,chain R A P,chain R B P,swap A R P,swap B R P]

lemma after_le {A : DMC X Y} {B : DMC X Z} (h : LN A B) (R : DMC X T) (l : Layer X) :
    (after l A).avg R ≤ (after l B).avg R := by
  have e : l.avg (together A R) - l.avg A ≤ l.avg (together B R) - l.avg B := by
    unfold Layer.avg
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [chain,chain,mul_add,mul_add,add_sub_cancel_left,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (post_le h R _) (l.weight.nonneg i)
  simpa only [after_avg,add_sub_cancel_left] using e

open Lean in
run_cmd do
  for n in #[``sharp, ``sharp_mix, ``ln_mc, ``output, ``degrades_ln, ``post_le, ``after_le] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
