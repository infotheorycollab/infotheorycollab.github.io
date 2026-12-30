import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChooseSignal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B] [Nonempty B]

def weight (D : Fin n → A → Finset B) (U : Finset (Fin n)) (x : Fin n → A) : ℝ :=
  ∏ i ∈ U, ((D i (x i)).card:ℝ)

def fixedOn (f : Fin n → (Fin n → A) → B) (U : Finset (Fin n))
    (T : Finset (Fin n → A)) :=
  ∀ i ∈ U, ∀ x ∈ T, ∀ y ∈ T, x i = y i → f i x = f i y

theorem choose_many (D : Fin n → A → Finset B) (f : Fin n → (Fin n → A) → B)
    (U : Finset (Fin n)) (S : Finset (Fin n → A))
    (hf : ∀ i, ∀ x ∈ S, f i x ∈ D i (x i)) :
    ∃ T ⊆ S, fixedOn f U T ∧ (∑ x ∈ S, (weight D U x)⁻¹) ≤ (T.card:ℝ) := by
  induction U using Finset.induction_on generalizing S with
  | empty => exact ⟨S,Subset.rfl,by simp [fixedOn],by simp [weight]⟩
  | @insert i U hi ih =>
    obtain ⟨R,hr,hm,hc⟩ := choose_signal S (fun x => x i) (f i) (D i) (hf i)
      (fun x => (weight D U x)⁻¹)
    obtain ⟨T,ht,hg,hd⟩ := ih R (fun j x hx => hf j x (hr hx))
    refine ⟨T,ht.trans hr,?_,le_trans ?_ (hc.trans hd)⟩
    · intro j hj x hx y hy
      rcases mem_insert.mp hj with rfl|hj
      · exact hm x (ht hx) y (ht hy)
      exact hg j hj x hx y hy
    apply le_of_eq
    apply sum_congr rfl
    intro x _
    simp [weight,hi,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 450000 in
theorem weight_bound (D : Fin n → A → Finset B) (U : Finset (Fin n))
    (S : Finset (Fin n → A)) (hd : ∀ i, ∑ a, (D i a).card ≤ Fintype.card B) :
    (∑ x ∈ S, weight D U x) ≤
      (Fintype.card B:ℝ)^U.card * (Fintype.card A:ℝ)^(n-U.card) := by
  let w (i : Fin n) (a : A) : ℝ := if i ∈ U then (D i a).card else 1
  have hw (x : Fin n → A) : weight D U x = ∏ i, w i (x i) := by
    simp [w,weight]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => show 0 ≤ weight D U x from prod_nonneg fun i _ => Nat.cast_nonneg _))
  simp_rw [hw]
  rw [← Fintype.prod_sum,← prod_mul_prod_compl U]
  have hw0 (i : Fin n) : 0 ≤ ∑ a, w i a := by
    apply sum_nonneg
    intro a _
    unfold w
    split
    · exact Nat.cast_nonneg _
    exact zero_le_one
  refine mul_le_mul ?_ ?_ (prod_nonneg fun i _ => hw0 i) (pow_nonneg (Nat.cast_nonneg _) _)
  · calc
      _ ≤ ∏ _i ∈ U, (Fintype.card B:ℝ) := by
        apply prod_le_prod₀
        · exact fun i _ => hw0 i
        intro i hi
        simpa [w,hi] using (Nat.cast_le (α := ℝ)).mpr (hd i)
      _ = _ := by simp
  · apply le_of_eq
    calc
      _ = ∏ _i ∈ Uᶜ, (Fintype.card A:ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [w,mem_compl.mp hi]
      _ = _ := by simp [Finset.card_compl U]

open Lean in
run_cmd do
  for n in #[``weight, ``fixedOn, ``choose_many, ``weight_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
