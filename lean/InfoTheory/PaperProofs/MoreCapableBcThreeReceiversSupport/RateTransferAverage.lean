import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferOrders
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]


variable {M : Type} [Fintype M]

def induced (A : DMC X Y) (p : M → ProbDist X) : DMC M Y where
  trans i y := ((A.joint (p i)).snd).pmf y
  nonneg i y := ((A.joint (p i)).snd).nonneg y
  sum_one i := ((A.joint (p i)).snd).sum_one

lemma bary (l : Layer X) (f : X → ℝ) :
    ∑ x, l.mix.pmf x * f x = ∑ u, l.weight.pmf u * ∑ x, (l.row u).pmf x * f x := by
  simp only [Layer.mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma info_induced (A : DMC X Y) (l : Layer X) :
    l.info A = (induced A l.row).mutualInfo l.weight := by
  have he : shannonEntropy (A.joint l.mix).snd =
      shannonEntropy ((induced A l.row).joint l.weight).snd := by
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    exact bary l (fun x => A.trans x y)
  rw [Layer.info,Layer.avg, mutualInfo_eq_entropy_output_sub,he,bary,
    mutualInfo_eq_entropy_output_sub]
  simp_rw [mutualInfo_eq_entropy_output_sub, mul_sub]
  rw [Finset.sum_sub_distrib]
  change _ - _ - ((∑ u, l.weight.pmf u * shannonEntropy (A.joint (l.row u)).snd) - _) =
    _ - ∑ u, l.weight.pmf u * shannonEntropy (A.joint (l.row u)).snd
  ring

def equal [Nonempty M] (p : M → ProbDist X) : Layer X :=
  ⟨M,ProbDist.uniform,p⟩

def error (A : DMC X Y) (x : X) (accept : Y → Prop) :=
  ∑ y, if accept y then 0 else A.trans x y

def miss (A : DMC X Y) (p : ProbDist X) (accept : Y → Prop) :=
  ∑ x, p.pmf x * error A x accept

lemma miss_mix (A : DMC X Y) (l : Layer X) (f : Y → Prop) :
    miss A l.mix f = ∑ i, l.weight.pmf i * miss A (l.row i) f :=
  bary l _

lemma miss_induced (A : DMC X Y) (p : M → ProbDist X) (f : Y → Prop) (i : M) :
    error (induced A p) i f = miss A (p i) f := by
  unfold error miss
  simp only [error,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := X))]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : f y <;> simp [h,induced,ProbDist.snd,DMC.joint]

def unif [Nonempty M] (f : M → ℝ) := ∑ i, (ProbDist.uniform : ProbDist M).pmf i * f i

set_option maxHeartbeats 600000 in
lemma layer_fano [Nonempty M] (A : DMC X Y) (p : M → ProbDist X) (dec : Y → M) :
    log2 (Fintype.card M) ≤ (equal p).info A + 1 +
      unif (fun i => miss A (p i) (fun y => dec y = i)) * log2 (Fintype.card M) := by
  let P := (induced A p).joint ProbDist.uniform
  have he : Bridge.estErrorProb P dec =
      unif (fun i => miss A (p i) (fun y => dec y = i)) := by
    rw [Bridge.estErrorProb,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [← miss_induced A p _ i,error, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : dec y = i <;> simp [h,P,DMC.joint]
  have hf := Bridge.fano_inequality_card P dec
  have hb := binaryEntropy_le_one (Bridge.estErrorProb_nonneg P dec) (Bridge.estErrorProb_le_one P dec)
  have hx : shannonEntropy P.fst = log2 (Fintype.card M) := by
    exact (shannonEntropy_joint_fst _ _).trans shannonEntropy_uniform
  rw [← he, info_induced]
  change _ ≤ mutualInfo P + 1 + _
  unfold mutualInfo
  unfold condEntropy at hf
  linarith

open Lean in
run_cmd do
  for n in #[``induced, ``bary, ``info_induced, ``equal, ``error, ``miss, ``miss_mix, ``miss_induced, ``unif, ``layer_fano] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
