import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferPermute
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

variable {M N K : Type} [Fintype M] [Fintype N] [Fintype K] [Nonempty M] [Nonempty N] [Nonempty K]


def regroup (n : ℕ) : (Fin n → Y × Z × T) ≃ ((Fin n → Y) × (Fin n → Z) × (Fin n → T)) where
  toFun y := ((fun i => (y i).1),(fun i => (y i).2.1),(fun i => (y i).2.2))
  invFun y i := (y.1 i,y.2.1 i,y.2.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

lemma split_product {n : ℕ} (x : Fin n → X)
    (g : (Fin n → Y) → (Fin n → Z) → (Fin n → T) → Prop) :
    error ((product A B C).power n) x
      (fun y => g (fun i => (y i).1) (fun i => (y i).2.1) (fun i => (y i).2.2)) =
      ∑ y, ∑ z, ∑ w, if g y z w then 0 else
        (A.power n).trans x y * ((B.power n).trans x z * (C.power n).trans x w) := by
  rw [error,← (regroup (Y:=Y) (Z:=Z) (T:=T) n).symm.sum_comp]
  simp only [Fintype.sum_prod_type,regroup,Equiv.coe_fn_symm_mk,DMC.power,product,
    Finset.prod_mul_distrib]

lemma sum_middle {a : X} (f : Z → ℝ) :
    ∑ y, ∑ z, ∑ w, A.trans a y * (f z * C.trans a w) = ∑ z, f z := by
  simp only [← Finset.mul_sum,DMC.sum_one,mul_one,← Finset.sum_mul,one_mul]

lemma marginal_errors {n : ℕ} (x : Fin n → X)
    (p : (Fin n → Y) → Prop) (q : (Fin n → Z) → Prop) (r : (Fin n → T) → Prop) :
    let E := error ((product A B C).power n) x
      (fun y => p (fun i => (y i).1) ∧ q (fun i => (y i).2.1) ∧ r (fun i => (y i).2.2))
    error (A.power n) x p ≤ E ∧ error (B.power n) x q ≤ E ∧ error (C.power n) x r ≤ E := by
  intro E
  let joint := fun y z w => (A.power n).trans x y *
    ((B.power n).trans x z * (C.power n).trans x w)
  let s := fun g : (Fin n → Y) → (Fin n → Z) → (Fin n → T) → Prop =>
    ∑ y, ∑ z, ∑ w, if g y z w then 0 else joint y z w
  have le (g : (Fin n → Y) → (Fin n → Z) → (Fin n → T) → Prop)
      (hg : ∀ y z w, p y ∧ q z ∧ r w → g y z w) : s g ≤ E := by
    unfold E
    rw [split_product A B C x (fun y z w => p y ∧ q z ∧ r w)]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    by_cases h : p y ∧ q z ∧ r w
    · rw [if_pos h,if_pos (hg y z w h)]
    rw [if_neg h]
    split
    · exact mul_nonneg ((A.power n).nonneg _ _)
        (mul_nonneg ((B.power n).nonneg _ _) ((C.power n).nonneg _ _))
    exact le_rfl
  refine ⟨le_trans ?_ (le (fun y _ _ => p y) fun _ _ _ h => h.1),
    le_trans ?_ (le (fun _ z _ => q z) fun _ _ _ h => h.2.1),
    le_trans ?_ (le (fun _ _ w => r w) fun _ _ _ h => h.2.2)⟩
  · unfold s joint error
    apply Finset.sum_le_sum
    intro y _
    by_cases h : p y <;> simp [h,← Finset.mul_sum,DMC.sum_one]
  · have e := sum_middle (A.power n) (C.power n) (a:=x)
      (fun z => if q z then 0 else (B.power n).trans x z)
    unfold s joint error
    simp only [ite_mul,mul_ite,mul_zero,zero_mul] at e
    exact e.ge
  · unfold s joint error
    have e (a b c : ℝ) (h : Prop) :
        (if h then 0 else a*(b*c)) = a*(b*(if h then 0 else c)) := by split <;> simp
    simp only [e,← Finset.mul_sum,← Finset.sum_mul,DMC.sum_one,one_mul,le_refl]

open Lean in
run_cmd do
  for n in #[``regroup, ``split_product, ``sum_middle, ``marginal_errors] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
