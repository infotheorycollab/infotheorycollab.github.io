import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CrossEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {A : Finset α} {B : Finset G}

def coverMass (A : Finset α) (B : Finset G) (z : G) :=
  if z ∈ B then (2*(B.card:ℝ))⁻¹ else (2*(A.card:ℝ))⁻¹

theorem cover_sum (ha : A.Nonempty) (hb : B.Nonempty) (f : α → G) :
    ∑ z ∈ A.image f, coverMass A B z ≤ 1 := by
  have h₁ : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have h₂ : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  let C := A.image f
  have hu : ((C.filter (· ∈ B)).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (show C.filter (· ∈ B) ⊆ B from
      fun _ h => (Finset.mem_filter.mp h).2)
  have hv : ((C.filter (· ∉ B)).card : ℝ) ≤ A.card := by
    exact_mod_cast (Finset.card_filter_le C (· ∉ B)).trans Finset.card_image_le
  change ∑ z ∈ C, coverMass A B z ≤ 1
  rw [← Finset.sum_filter_add_sum_filter_not C (· ∈ B)]
  have hh (z) (hz : z ∈ C.filter (· ∈ B)) : coverMass A B z = (2*(B.card:ℝ))⁻¹ :=
    if_pos (Finset.mem_filter.mp hz).2
  have hk (z) (hz : z ∈ C.filter (· ∉ B)) : coverMass A B z = (2*(A.card:ℝ))⁻¹ :=
    if_neg (Finset.mem_filter.mp hz).2
  rw [Finset.sum_congr rfl hh,Finset.sum_congr rfl hk,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right hu (by positivity))
    (mul_le_mul_of_nonneg_right hv (by positivity)))
  exact le_of_eq (by field_simp; ring)

theorem few_labels (ha : A.Nonempty) (hb : B.Nonempty) (f : α → G) :
    ((flat A ha).map f).entropy ≤ log 2 + log B.card +
      ((A.filter (fun x => f x ∉ B)).card : ℝ)/A.card * log A.card := by
  have h₁ : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
  have h₂ : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  have h₃ : 0 ≤ log B.card := log_nonneg (by exact_mod_cast hb.card_pos)
  have he (x : α) : -log (coverMass A B (f x)) ≤ log 2 + log B.card +
      (if f x ∉ B then log A.card else 0) := by
    unfold coverMass
    by_cases h : f x ∈ B
    · rw [if_pos h,if_neg (not_not.mpr h),add_zero,log_inv,neg_neg,log_mul (by norm_num) h₂.ne']
    simp only [if_neg h,if_pos h,log_inv,neg_neg,log_mul (by norm_num : (2:ℝ) ≠ 0) h₁.ne']
    linarith
  refine (cross_entropy ha f (coverMass A B) (by intros; unfold coverMass; split <;> positivity)
    (cover_sum ha hb f)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := A) (fun x _ => he x))
    (by positivity : 0 ≤ (A.card:ℝ)⁻¹)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

open Lean in
run_cmd do
  for n in #[``coverMass, ``cover_sum, ``few_labels] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
