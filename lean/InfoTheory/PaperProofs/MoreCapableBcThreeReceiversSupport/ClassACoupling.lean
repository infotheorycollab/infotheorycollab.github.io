import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAProjection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open InfoTheory.Problems.MoreCapableBcThreeReceivers

variable {U D : BroadcastChannel3 X Y Z T} {n : ℕ}

def sameMarginals (U D : BroadcastChannel3 X Y Z T) :=
  bc3Marg1 U = bc3Marg1 D ∧ bc3Marg2 U = bc3Marg2 D ∧ bc3Marg3 U = bc3Marg3 D

lemma joint_le (h : sameMarginals U D) (x : Fin n → X)
    (p : (Fin n → Y) → Prop) (q : (Fin n → Z) → Prop) (r : (Fin n → T) → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] :
    (∑ y : Fin n → Y × Z × T, if p (fun i => (y i).1) ∨ q (fun i => (y i).2.1) ∨ r (fun i => (y i).2.2)
      then (D.power n).trans x y else 0) ≤
    3 * (∑ y : Fin n → Y × Z × T, if p (fun i => (y i).1) ∨ q (fun i => (y i).2.1) ∨ r (fun i => (y i).2.2)
      then (U.power n).trans x y else 0) := by
  have e (B : BroadcastChannel3 X Y Z T) :
      (∑ y : Fin n → Y × Z × T, if p (fun i => (y i).1) ∨ q (fun i => (y i).2.1) ∨ r (fun i => (y i).2.2)
        then (B.power n).trans x y else 0) =
        mass B x (fun y => p (fun i => (y i).1) ∨ q (fun i => (y i).2.1) ∨
          r (fun i => (y i).2.2)) := by
    unfold mass
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> rfl
  rw [e D,e U]
  refine (union_bound D x p q r).1.trans ?_
  rw [← h.1,← h.2.1,← h.2.2]
  exact (union_bound U x p q r).2

theorem achievable_transfer (h : sameMarginals U D) {a b c : ℝ}
    (hu : IsBC3Achievable U a b c) : IsBC3Achievable D a b c := by
  obtain ⟨ha,hb,hc,hu⟩ := hu
  refine ⟨ha,hb,hc,fun ε he => ?_⟩
  obtain ⟨N,hn⟩ := hu (ε/3) (by positivity)
  refine ⟨N,fun n hN => ?_⟩
  obtain ⟨enc,d₁,d₂,d₃,herr⟩ := hn n hN
  refine ⟨enc,d₁,d₂,d₃,?_⟩
  dsimp only at herr ⊢
  refine le_trans ?_ (show 3 * _ ≤ ε from (mul_le_mul_of_nonneg_left herr
    (show (0:ℝ) ≤ 3 by norm_num)).trans (by linarith))
  rw [mul_left_comm (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact joint_le h (enc i j k) (fun y => d₁ y ≠ i) (fun y => d₂ y ≠ j) (fun y => d₃ y ≠ k)

theorem coupling_invariant (h : sameMarginals U D) : bc3CapacityRegion U = bc3CapacityRegion D := by
  have k : sameMarginals D U := ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
  exact Subset.antisymm (closure_mono fun _ hr => achievable_transfer h hr)
    (closure_mono fun _ hr => achievable_transfer k hr)

lemma channel_eq {A A' : DMC X Y} (h : ∀ x y, A.trans x y = A'.trans x y) :
    A = A' := by
  cases A; cases A'; congr; exact funext fun x => funext (h x)

lemma product_eq (A : DMC X Y) (B : DMC X Z) (C : DMC X T) :
    bc3Marg1 (product A B C) = A ∧ bc3Marg2 (product A B C) = B ∧
      bc3Marg3 (product A B C) = C := by
  refine ⟨?_,?_,?_⟩ <;> apply channel_eq <;> intro x y <;>
    simp only [bc3Marg1,bc3Marg2,bc3Marg3,product,← Finset.mul_sum,← Finset.sum_mul,
      DMC.sum_one,mul_one,one_mul]

/-- Capacity depends only on the marginal single-receiver channels, under the
joint average error criterion and the exact integer message convention. -/
theorem coupling (U : BroadcastChannel3 X Y Z T) :
    bc3CapacityRegion U = capacity (bc3Marg1 U) (bc3Marg2 U) (bc3Marg3 U) := by
  obtain ⟨a,b,c⟩ := product_eq (bc3Marg1 U) (bc3Marg2 U) (bc3Marg3 U)
  exact coupling_invariant ⟨a.symm,b.symm,c.symm⟩

open Lean in
run_cmd do
  for n in #[``sameMarginals, ``joint_le, ``achievable_transfer, ``coupling_invariant, ``channel_eq, ``product_eq, ``coupling] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
