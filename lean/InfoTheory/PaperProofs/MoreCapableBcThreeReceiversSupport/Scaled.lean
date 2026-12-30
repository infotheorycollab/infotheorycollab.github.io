import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ScaledSplit

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

open InfoTheory.Bridge

namespace Split

lemma post_mix (A : DMC X Y) (P : ProbDist X) : (post A P).mix = P := by
  apply dist_eq
  intro x
  change (∑ y : Y, (A.joint P).snd.pmf y * ((post A P).row y).pmf x) = P.pmf x
  simp only [post_eq,← Finset.mul_sum,A.sum_one,mul_one]

def cascade (l : Layer X) (A : DMC X Y) : DMC l.U Y where
  trans u := (A.joint (l.row u)).snd.pmf
  nonneg u := (A.joint (l.row u)).snd.nonneg
  sum_one u := (A.joint (l.row u)).snd.sum_one

lemma info_eq (l : Layer X) (A : DMC X Y) :
    l.info A = (cascade l A).mutualInfo l.weight := by
  have he : ((cascade l A).joint l.weight).snd = (A.joint l.mix).snd := by
    apply dist_eq
    intro y
    simp only [Known.joint_snd_pmf,cascade,Layer.mix,Finset.mul_sum,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [Layer.info,Layer.avg,expand,expand,he]
  have h : ∀ u, shannonEntropy (dmcRow (cascade l A) u) =
      shannonEntropy (A.joint (l.row u)).snd := fun _ => rfl
  simp only [h,expand,mul_sub,Finset.sum_sub_distrib]
  have hw : ∑ x, l.mix.pmf x * shannonEntropy (dmcRow A x) =
      ∑ u, l.weight.pmf u * ∑ x, (l.row u).pmf x * shannonEntropy (dmcRow A x) := by
    simp only [Layer.mix,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [hw]
  ring

lemma avg_le (l : Layer X) (A : DMC X Y) : l.avg A ≤ A.mutualInfo l.mix :=
  sub_nonneg.mp ((info_eq l A).symm ▸ Known.dmc_mutualInfo_nonneg (cascade l A) l.weight :
    0 ≤ l.info A)

lemma avg_bound (l : Layer X) (A : DMC X Y) (B : DMC X Z) {t d : ℝ}
    (h : ∀ P, t*A.mutualInfo P-B.mutualInfo P ≤ d) :
    t*l.avg A ≤ l.avg B + d := by
  have hv := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (h (l.row u)) (l.weight.nonneg u)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,l.weight.sum_one,one_mul] at hv
  unfold Layer.avg
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm t]
  exact sub_le_iff_le_add'.mp hv

/-- The loss compared with independently replacing the second channel is
(1-t) times the mutual information between the mixed outputs. -/
theorem combine {V : Type} [Fintype V] (A : DMC X Y) (B : DMC X Z)
    (R : DMC X T) (S : DMC X V) {t d e : ℝ} (ht : t ≤ 1)
    (h : ∀ P, t*A.mutualInfo P-B.mutualInfo P ≤ d)
    (k : ∀ P, t*R.mutualInfo P-S.mutualInfo P ≤ e) (P : ProbDist X) :
    t*(together A R).mutualInfo P-(together B S).mutualInfo P ≤ d+e := by
  have c := swap B R P
  rw [chain,chain] at c
  have g := avg_le (post B P) R
  rw [post_mix] at g
  rw [swap A R,chain,chain]
  linarith only [c,avg_bound (post R P) A B h,avg_bound (post B P) R S k,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr g)]

lemma splitPower (A : DMC X Y) (n : ℕ) (P : ProbDist (Fin (n+1) → X)) :
    (A.power (n+1)).mutualInfo P =
    (together (dmcPrecomp A (fun x : Fin (n+1) → X => x 0))
      (dmcPrecomp (A.power n) (fun x : Fin (n+1) → X => fun i => x i.succ))).mutualInfo P := by
  symm
  apply relabel _ _ _ (Fin.consEquiv fun _ : Fin (n+1) => Y)
  intro x y
  simp [together,dmcPrecomp,DMC.power,Fin.prod_univ_succ,Fin.consEquiv]

end Split

theorem scaled (A : DMC X Y) (B : DMC X Z) {t d : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ P, t*A.mutualInfo P-B.mutualInfo P ≤ d)
    (n : ℕ) (P : ProbDist (Fin n → X)) :
    t*(A.power n).mutualInfo P ≤ (B.power n).mutualInfo P + n*d := by
  induction n with
  | zero =>
    have f := dmcPower_mutualInfo_le_sum A 0 P
    have g := Known.dmc_mutualInfo_nonneg (B.power 0) P
    simp at f
    simpa [DMC.mutualInfo] using le_trans (mul_nonpos_of_nonneg_of_nonpos ht.1 f) g
  | succ n ih =>
    rw [Split.splitPower,Split.splitPower B]
    have u := Split.combine (dmcPrecomp A (fun x : Fin (n+1) → X => x 0))
      (dmcPrecomp B (fun x : Fin (n+1) → X => x 0))
      (dmcPrecomp (A.power n) (fun x : Fin (n+1) → X => fun i => x i.succ))
      (dmcPrecomp (B.power n) (fun x : Fin (n+1) → X => fun i => x i.succ))
      (d:=d) (e:=(n:ℝ)*d) ht.2
      (fun Q => by
        simp only [DMC.mutualInfo,dmcPrecomp_mutualInfo_eq]
        exact h _)
      (fun Q => by
        simp only [DMC.mutualInfo,dmcPrecomp_mutualInfo_eq]
        exact sub_le_iff_le_add'.mpr (ih _)) P
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [u]

theorem scaled_cond (A : DMC X Y) (B : DMC X Z) {t d : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : ∀ P, t*A.mutualInfo P-B.mutualInfo P ≤ d)
    (n : ℕ) (l : Layer (Fin n → X)) :
    t*l.avg (A.power n) ≤ l.avg (B.power n) + n*d :=
  Split.avg_bound _ _ _ fun P => sub_le_iff_le_add'.mpr (scaled A B ht h n P)

open Lean in
run_cmd do
  for n in #[``scaled, ``scaled_cond, ``Split.info_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
