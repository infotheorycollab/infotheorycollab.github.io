import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Exceptions
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {α : Type} [DecidableEq α]

def degree (S : Finset α) (E : Finset (α × α)) (x : α) :=
  (S.filter fun y => (x,y) ∈ E).card

def trim (S : Finset α) (E : Finset (α × α)) (r : ℝ) :=
  S.filter fun x => (degree S E x : ℝ) ≤ r

theorem degree_sum (S : Finset α) (E : Finset (α × α)) :
    ∑ x ∈ S, degree S E x ≤ E.card := by
  have he : ∑ x ∈ S, degree S E x =
      ∑ p ∈ S ×ˢ S, if p ∈ E then (1:ℕ) else 0 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp [degree]
  rw [he,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2

theorem trim_sub (S : Finset α) (E : Finset (α × α)) (r : ℝ) : trim S E r ⊆ S :=
  Finset.filter_subset _ _

theorem trim_bound (S : Finset α) (E : Finset (α × α)) (r : ℝ) :
    ((S.card:ℝ) - (trim S E r).card) * r ≤ E.card := by
  have h (x : α) (hx : x ∈ S \ trim S E r) : r ≤ (degree S E x : ℝ) := by
    have he := Finset.mem_sdiff.mp hx
    exact le_of_not_ge (fun h => he.2 (Finset.mem_filter.mpr ⟨he.1,h⟩))
  have hu := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset (trim_sub S E r),
      Nat.cast_sub (Finset.card_le_card (trim_sub S E r))] at hu
  apply hu.trans
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.sum_le_sum_of_subset (Finset.sdiff_subset)).trans (degree_sum _ _))

open Lean in
run_cmd do
  for n in #[``degree, ``trim, ``degree_sum, ``trim_sub, ``trim_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
