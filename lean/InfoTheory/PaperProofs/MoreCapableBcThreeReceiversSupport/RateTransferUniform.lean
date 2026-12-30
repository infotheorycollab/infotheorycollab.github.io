import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferAverage
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

variable {M N K : Type} [Fintype M] [Fintype N] [Fintype K] [Nonempty M] [Nonempty N] [Nonempty K]


lemma unif_mono {f g : M → ℝ} (h : ∀ i, f i ≤ g i) : unif f ≤ unif g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ProbDist.uniform.nonneg _)

lemma unif_add (f g : M → ℝ) : unif (fun i => f i + g i) = unif f + unif g := by
  simp only [unif,mul_add,Finset.sum_add_distrib]

lemma unif_sub (f g : M → ℝ) : unif (fun i => f i - g i) = unif f - unif g := by
  simp only [unif,mul_sub,Finset.sum_sub_distrib]

lemma unif_const (c : ℝ) : unif (fun _ : M => c) = c := by
  rw [unif,← Finset.sum_mul,ProbDist.sum_one,one_mul]

lemma unif_mul (f : M → ℝ) (c : ℝ) : unif (fun i => f i * c) = unif f * c := by
  simp only [unif,Finset.sum_mul,mul_assoc]

lemma unif_comm (f : M → N → ℝ) :
    unif (fun i => unif (f i)) = unif (fun j => unif (fun i => f i j)) := by
  simp only [unif,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def point (a : X) : ProbDist X where
  pmf x := if x=a then 1 else 0
  nonneg x := by split <;> simp
  sum_one := by simp

lemma point_zero (A : DMC X Y) (a : X) : A.mutualInfo (point a) = 0 := by
  rw [mutualInfo_eq_entropy_output_sub]
  simp [point,shannonEntropy,ProbDist.snd,DMC.joint,ite_mul]

lemma point_miss (A : DMC X Y) (a : X) (accept : Y → Prop) :
    miss A (point a) accept = error A a accept := by
  simp [miss,point,ite_mul]

lemma fano_first (A : DMC X Y) (x : M → X) (dec : Y → M) :
    log2 (Fintype.card M) ≤ A.mutualInfo (equal (fun i => point (x i))).mix + 1 +
      unif (fun i => error A (x i) (fun y => dec y = i)) * log2 (Fintype.card M) := by
  have h := layer_fano A (fun i => point (x i)) dec
  have h0 : (equal (fun i => point (x i))).avg A = 0 := by
    change unif (fun i => A.mutualInfo (point (x i))) = 0
    simp_rw [point_zero]
    exact unif_const _
  simpa only [Layer.info,h0,sub_zero,point_miss] using h

lemma unif_fano {r : ℝ} (f g : M → ℝ) (h : ∀ i, r ≤ f i + 1 + g i * r) :
    r ≤ unif f + 1 + unif g * r := by
  have k := unif_mono (f := fun _ : M => r) (g := fun i => f i + 1 + g i * r) h
  simpa only [unif_const,unif_add,unif_mul] using k

open Lean in
run_cmd do
  for n in #[``unif_mono, ``unif_add, ``unif_sub, ``unif_const, ``unif_mul, ``unif_comm, ``point, ``point_zero, ``point_miss, ``fano_first, ``unif_fano] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
