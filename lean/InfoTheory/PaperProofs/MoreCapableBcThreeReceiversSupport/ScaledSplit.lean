import InfoTheory.Known.Channels
import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Split
open InfoTheory.Bridge

lemma dist_eq {P Q : ProbDist X} (h : ∀ i, P.pmf i = Q.pmf i) : P = Q := by
  cases P
  cases Q
  have he := funext h
  dsimp only at he
  cases he
  rfl

def together (A : DMC X Y) (B : DMC X Z) : DMC X (Y × Z) where
  trans x yz := A.trans x yz.1 * B.trans x yz.2
  nonneg x yz := mul_nonneg (A.nonneg _ _) (B.nonneg _ _)
  sum_one x := by simp [Fintype.sum_prod_type,← Finset.mul_sum,B.sum_one,A.sum_one]

lemma term_le (A : DMC X Y) (P : ProbDist X) (x : X) (y : Y) :
    P.pmf x * A.trans x y ≤ (A.joint P).snd.pmf y :=
  Finset.single_le_sum (f := fun i => P.pmf i * A.trans i y)
    (fun i _ => mul_nonneg (P.nonneg _) (A.nonneg _ _)) (Finset.mem_univ x)

def post (A : DMC X Y) (P : ProbDist X) : Layer X where
  U := Y
  weight := (A.joint P).snd
  row y :=
    if h : (A.joint P).snd.pmf y = 0 then P else
    { pmf := fun x => P.pmf x * A.trans x y / (A.joint P).snd.pmf y
      nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg _) (A.nonneg _ _))
        ((A.joint P).snd.nonneg _)
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h }

lemma post_eq (A : DMC X Y) (P : ProbDist X) (y : Y) (x : X) :
    (A.joint P).snd.pmf y * ((post A P).row y).pmf x = P.pmf x * A.trans x y := by
  simp only [post]
  split
  · rename_i h
    rw [h,zero_mul]
    exact le_antisymm (mul_nonneg (P.nonneg x) (A.nonneg x y)) ((term_le A P x y).trans h.le)
  · rename_i h
    exact mul_div_cancel₀ _ h

lemma post_average (A : DMC X Y) (P : ProbDist X) (g : X → ℝ) :
    (∑ y : Y, (A.joint P).snd.pmf y * ∑ x, ((post A P).row y).pmf x * g x) =
      ∑ x, P.pmf x * g x := by
  simp_rw [Finset.mul_sum,← mul_assoc,post_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,A.sum_one,mul_one]

lemma output_chain (A : DMC X Y) (B : DMC X Z) (P : ProbDist X) :
    shannonEntropy ((together A B).joint P).snd = shannonEntropy (A.joint P).snd +
      ∑ y : Y, (A.joint P).snd.pmf y * shannonEntropy (B.joint ((post A P).row y)).snd := by
  let V : DMC Y Z := {
    trans := fun y => (B.joint ((post A P).row y)).snd.pmf
    nonneg := fun y => (B.joint ((post A P).row y)).snd.nonneg
    sum_one := fun y => (B.joint ((post A P).row y)).snd.sum_one }
  have e : ((together A B).joint P).snd = V.joint (A.joint P).snd := by
    apply dist_eq
    rintro ⟨y,z⟩
    change (∑ x, P.pmf x * (A.trans x y * B.trans x z)) =
      (A.joint P).snd.pmf y * ∑ x, ((post A P).row y).pmf x * B.trans x z
    simp_rw [Finset.mul_sum,← mul_assoc,post_eq]
  rw [e]
  exact Known.shannonEntropy_joint V _

lemma expand (A : DMC X Y) (P : ProbDist X) :
    A.mutualInfo P = shannonEntropy (A.joint P).snd -
      ∑ x, P.pmf x * shannonEntropy (dmcRow A x) :=
  Known.mutualInfo_eq_entropy_output_sub A P

lemma chain (A : DMC X Y) (B : DMC X Z) (P : ProbDist X) :
    (together A B).mutualInfo P = A.mutualInfo P + (post A P).avg B := by
  have h (x : X) : shannonEntropy (dmcRow (together A B) x) =
      shannonEntropy (dmcRow A x) + shannonEntropy (dmcRow B x) :=
    shannonEntropy_prod (dmcRow A x) (dmcRow B x)
  rw [expand,output_chain,expand]
  change _ = _ + ∑ y : Y, (A.joint P).snd.pmf y * B.mutualInfo ((post A P).row y)
  simp only [expand,h,mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [post_average A P (fun x => shannonEntropy (dmcRow B x))]
  ring

lemma relabel (A : DMC X Y) (B : DMC X Z) (P : ProbDist X) (e : Y ≃ Z)
    (h : ∀ x y, A.trans x y = B.trans x (e y)) :
    A.mutualInfo P = B.mutualInfo P := by
  rw [Known.mutualInfo_eq_entropy_output_sub,Known.mutualInfo_eq_entropy_output_sub]
  congr 1
  · unfold shannonEntropy
    apply Fintype.sum_equiv e
    intro y
    simp [Known.joint_snd_pmf,h]
  · exact Finset.sum_congr rfl fun x _ => congrArg (P.pmf x * ·)
      (Fintype.sum_equiv e _ _ fun y => congrArg negPLogP (h x y))

lemma swap (A : DMC X Y) (B : DMC X Z) (P : ProbDist X) :
    (together A B).mutualInfo P = (together B A).mutualInfo P :=
  relabel _ _ _ (Equiv.prodComm _ _) fun _x _y => mul_comm _ _

end Split

open Lean in
run_cmd do
  for n in #[``Split.chain, ``Split.swap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
