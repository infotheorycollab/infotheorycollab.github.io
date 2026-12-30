import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAOrder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer Split InfoTheory.Bridge

variable {A : DMC X Y} {B : DMC X Z} {Q : DMC Y Z}

def refineRow (m : Layer X) (A : DMC X Y) (Q : DMC Y Z) (z : Z) : Layer X where
  U := (after m A).U
  weight := (post (dmcPrecomp Q Prod.snd) (after m A).weight).row z
  row := (after m A).row

lemma refined_mass (m : Layer X)
    (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z) (z : Z) (x : X) :
    ∑ i : (after m A).U, ((after m A).weight.pmf i *
      (dmcPrecomp Q Prod.snd).trans i z) * ((after m A).row i).pmf x =
      m.mix.pmf x * B.trans x z := by
  change (∑ i : m.U × Y, m.weight.pmf i.1 * (A.joint (m.row i.1)).snd.pmf i.2 * Q.trans i.2 z *
    ((post A (m.row i.1)).row i.2).pmf x) = _
  rw [Fintype.sum_prod_type,h]
  unfold Layer.mix
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have he := post_eq A (m.row i) y x
  change m.weight.pmf i * (A.joint (m.row i)).snd.pmf y * Q.trans y z *
    ((post A (m.row i)).row y).pmf x = _
  rw [show m.weight.pmf i * (A.joint (m.row i)).snd.pmf y * Q.trans y z *
      ((post A (m.row i)).row y).pmf x =
      m.weight.pmf i * ((A.joint (m.row i)).snd.pmf y *
        ((post A (m.row i)).row y).pmf x) * Q.trans y z by ring,he]
  ring

lemma refined_weight (m : Layer X)
    (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z) (z : Z) :
    ((dmcPrecomp Q Prod.snd).joint (after m A).weight).snd.pmf z =
      (B.joint m.mix).snd.pmf z := by
  change (∑ i, (after m A).weight.pmf i * (dmcPrecomp Q Prod.snd).trans i z) =
    ∑ x, m.mix.pmf x * B.trans x z
  simp_rw [← refined_mass m h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one]

lemma refined_mix (m : Layer X)
    (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z) (z : Z) :
    (refineRow m A Q z).mix = (post B m.mix).row z := by
  by_cases hz : (B.joint m.mix).snd.pmf z = 0
  · have h₁ : (post B m.mix).row z = m.mix := by simp [post,hz]
    have h₂ : (refineRow m A Q z).weight = (after m A).weight := by
      simp only [refineRow,post,refined_weight m h,hz,↓reduceDIte]
      rfl
    rw [h₁]
    have he : refineRow m A Q z = after m A := by
      exact congrArg (fun w : ProbDist (after m A).U =>
        ({U := (after m A).U, weight := w, row := (after m A).row} : Layer X)) h₂
    rw [he,after_mix]
  suffices ∀ x, (refineRow m A Q z).mix.pmf x = ((post B m.mix).row z).pmf x by
    exact (show ∀ p q : ProbDist X, (∀ a, p.pmf a = q.pmf a) → p = q from by
      intro p q h; cases p; cases q; congr; exact funext h) _ _ this
  intro x
  apply mul_left_cancel₀ hz
  rw [post_eq,← refined_mass m h,← refined_weight m h]
  change _ * (∑ i, ((post (dmcPrecomp Q Prod.snd) (after m A).weight).row z).pmf i *
    ((after m A).row i).pmf x) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ((after m A).row i).pmf x)
    (post_eq (dmcPrecomp Q Prod.snd) (after m A).weight z i)

lemma refined_avg (m : Layer X) (R : DMC X T)
    (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z) :
    (∑ z, (B.joint m.mix).snd.pmf z * (refineRow m A Q z).avg R) = (after m A).avg R := by
  simp_rw [← refined_weight m h]
  exact post_average (dmcPrecomp Q Prod.snd) (after m A).weight
    (fun i => R.mutualInfo ((after m A).row i))

open Lean in
run_cmd do
  for n in #[``refineRow, ``refined_mass, ``refined_weight, ``refined_mix, ``refined_avg] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
