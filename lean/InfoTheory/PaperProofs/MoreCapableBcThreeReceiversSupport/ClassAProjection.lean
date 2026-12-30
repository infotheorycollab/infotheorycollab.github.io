import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open InfoTheory.Problems.MoreCapableBcThreeReceivers

/-- Error of a single codeword on an event in the block output alphabet. -/
def mass (D : DMC X Y) {n : ℕ} (x : Fin n → X) (p : (Fin n → Y) → Prop) :=
  ∑ y, if p y then (D.power n).trans x y else 0

def projects (D : DMC X Y) (f : Y → Z) (A : DMC X Z) :=
  ∀ x z, (∑ y, if f y = z then D.trans x y else 0) = A.trans x z

lemma project_word {D : DMC X Y} {f : Y → Z} {A : DMC X Z}
    (h : projects D f A) {n : ℕ} (x : Fin n → X) (z : Fin n → Z) :
    (∑ y, if (fun i => f (y i)) = z then (D.power n).trans x y else 0) =
      (A.power n).trans x z := by
  let g (i : Fin n) (y : Y) := if f y = z i then D.trans (x i) y else 0
  have he : (A.power n).trans x z = ∏ i, ∑ y, g i y :=
    by
      change (∏ i, A.trans (x i) (z i)) = _
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (h (x i) (z i)).symm
  rw [he,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · rename_i hy
    change (∏ i, D.trans (x i) (y i)) = _
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [g,show f (y i) = z i from congrFun hy i]
  · rename_i hy
    obtain ⟨i,hi⟩ : ∃ i, f (y i) ≠ z i := by
      by_contra! e
      exact hy (funext e)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

lemma project_mass {D : DMC X Y} {f : Y → Z} {A : DMC X Z}
    (h : projects D f A) {n : ℕ} (x : Fin n → X) (p : (Fin n → Z) → Prop) :
    mass D x (fun y => p (fun i => f (y i))) = mass A x p := by
  unfold mass
  simp_rw [← project_word h,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun i => f (y i))]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

lemma marginals (D : BroadcastChannel3 X Y Z T) :
    projects D Prod.fst (bc3Marg1 D) ∧
    projects D (fun y => y.2.1) (bc3Marg2 D) ∧
    projects D (fun y => y.2.2) (bc3Marg3 D) := by
  refine ⟨?_,?_,?_⟩ <;> intro x z <;>
    simp [Fintype.sum_prod_type,bc3Marg1,bc3Marg2,bc3Marg3]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy; simp [hy]
    · simp

lemma union_bound (D : BroadcastChannel3 X Y Z T) {n : ℕ} (x : Fin n → X)
    (p : (Fin n → Y) → Prop) (q : (Fin n → Z) → Prop) (r : (Fin n → T) → Prop) :
    let E := mass D x fun y => p (fun i => (y i).1) ∨ q (fun i => (y i).2.1) ∨
      r (fun i => (y i).2.2)
    E ≤ mass (bc3Marg1 D) x p + mass (bc3Marg2 D) x q + mass (bc3Marg3 D) x r ∧
    mass (bc3Marg1 D) x p + mass (bc3Marg2 D) x q + mass (bc3Marg3 D) x r ≤ 3*E := by
  obtain ⟨h,k,l⟩ := marginals D
  dsimp only
  rw [← project_mass h,← project_mass k,← project_mass l]
  unfold mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun y _ => ?_ <;>
    have hy := (D.power n).nonneg x y <;>
    by_cases a : p (fun i => (y i).1) <;>
    by_cases b : q (fun i => (y i).2.1) <;>
    by_cases c : r (fun i => (y i).2.2) <;> simp [a,b,c] <;> linarith

open Lean in
run_cmd do
  for n in #[``mass, ``projects, ``project_word, ``project_mass, ``marginals, ``union_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
