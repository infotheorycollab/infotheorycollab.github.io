import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPosterior
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


def pushLayer (f : X → Z) (l : Layer X) : Layer Z where
  U := l.U
  weight := l.weight
  row i := (l.row i).map f

lemma push_mix (f : X → Z) (l : Layer X) :
    (pushLayer f l).mix = l.mix.map f := by
  unfold Layer.mix ProbDist.map
  congr
  funext z
  simp only [pushLayer,ProbDist.map,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = z <;> simp [h] <;> rfl

lemma pre_mi (f : X → Z) (P : ProbDist X) (A : DMC Z Y) :
    (dmcPrecomp A f).mutualInfo P = A.mutualInfo (P.map f) :=
  dmcPrecomp_mutualInfo_eq A P f

lemma pre_avg (f : X → Z) (l : Layer X) (A : DMC Z Y) :
    l.avg (dmcPrecomp A f) = (pushLayer f l).avg A := by
  simp only [Layer.avg,pre_mi,pushLayer]
  rfl

lemma pre_info (f : X → Z) (l : Layer X) (A : DMC Z Y) :
    l.info (dmcPrecomp A f) = (pushLayer f l).info A := by
  rw [Layer.info,Layer.info,pre_mi,pre_avg,push_mix]

def head (n : ℕ) (x : Fin (n+1) → X) := x 0
def tail (n : ℕ) (x : Fin (n+1) → X) (i : Fin n) := x i.succ

lemma succ_avg (n : ℕ) (l : Layer (Fin (n+1) → X)) (A : DMC X Y) :
    l.avg (A.power (n+1)) =
      l.avg (together (dmcPrecomp A (head n)) (dmcPrecomp (A.power n) (tail n))) := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (l.weight.pmf i * ·) (splitPower A n (l.row i))

lemma succ_info (n : ℕ) (l : Layer (Fin (n+1) → X)) (A : DMC X Y) :
    l.info (A.power (n+1)) =
      l.info (together (dmcPrecomp A (head n)) (dmcPrecomp (A.power n) (tail n))) := by
  rw [Layer.info,Layer.info,succ_avg,splitPower]
  rfl

theorem split_block (A : DMC X Y) (B : DMC X Z) (n : ℕ) (l : Layer (Fin (n+1) → X)) :
    ∃ (a : Layer X) (b : Layer (Fin n → X)),
      l.info (B.power (n+1)) ≤ a.info B + b.info (B.power n) ∧
      l.info (B.power (n+1)) + l.avg (A.power (n+1)) ≤
        a.info B + a.avg A + (b.info (B.power n) + b.avg (A.power n)) ∧
      (A.power (n+1)).mutualInfo l.mix ≤ A.mutualInfo a.mix + (A.power n).mutualInfo b.mix := by
  have h := split_two l (dmcPrecomp A (head n)) (dmcPrecomp B (head n))
    (dmcPrecomp (A.power n) (tail n)) (dmcPrecomp (B.power n) (tail n))
  refine ⟨pushLayer (head n) (after l (dmcPrecomp (A.power n) (tail n))),
    pushLayer (tail n) (after l (dmcPrecomp B (head n))),?_⟩
  simp only [pre_info,pre_avg,pre_mi] at h
  rw [succ_info,succ_avg,splitPower,push_mix,push_mix]
  exact h

open Lean in
run_cmd do
  for n in #[``pushLayer, ``push_mix, ``pre_mi, ``pre_avg, ``pre_info, ``head, ``tail, ``succ_avg, ``succ_info, ``split_block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
