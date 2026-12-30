import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Sample
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Equiv
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {q : ℝ}

def miss (s b : Finset α) (p : Perm α) : ℝ :=
  if ∀ i ∈ s, p i ∈ b then 1 else 0

theorem miss_nonneg (s b : Finset α) (p : Perm α) : 0 ≤ miss s b p := by
  unfold miss
  split <;> norm_num

theorem miss_swap {s b : Finset α} {i j : α} (hi : i ∉ s) (hj : j ∉ s) (p : Perm α) :
    miss (insert i s) b (p * swap i j) = if p j ∈ b then miss s b p else 0 := by
  have h : (∀ x ∈ s, p (swap i j x) ∈ b) ↔ ∀ x ∈ s, p x ∈ b := by
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    rw [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi) (ne_of_mem_of_not_mem hx hj)]
  simp only [miss,forall_mem_insert,Perm.mul_apply,swap_apply_left,h]
  by_cases he : p j ∈ b <;> simp [he]

theorem miss_step {s b : Finset α} {i : α} (hi : i ∉ s) (p : Perm α)
    (hq : q ≤ 1) (hb : (b.card : ℝ) ≤ q*Fintype.card α) :
    (∑ j ∈ sᶜ, miss (insert i s) b (p * swap i j)) ≤
      ((sᶜ.card : ℝ)*q)*miss s b p := by
  rw [sum_congr rfl (fun j hj => miss_swap hi (mem_compl.mp hj) p (b := b)),← sum_filter,
    sum_const,nsmul_eq_mul]
  by_cases h : ∀ i ∈ s, p i ∈ b
  · simp only [miss,if_pos h,mul_one]
    let U := sᶜ.filter (fun j => p j ∈ b)
    have he : U ∪ s ⊆ b.image p.symm := by
      intro j hj
      refine mem_image.mpr ⟨p j,?_,p.symm_apply_apply _⟩
      rcases mem_union.mp hj with hu|hs
      · exact (mem_filter.mp hu).2
      exact h j hs
    have hd : Disjoint U s := disjoint_left.mpr fun _ hj => mem_compl.mp (mem_filter.mp hj).1
    have hc := card_le_card he
    rw [card_union_of_disjoint hd,card_image_of_injective _ p.symm.injective] at hc
    have hc' : (U.card:ℝ) + s.card ≤ b.card := by exact_mod_cast hc
    change (U.card:ℝ) ≤ _
    rw [card_compl,Nat.cast_sub (card_le_univ s)]
    nlinarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) s.card)]
  simp [miss,h]

open Lean in
run_cmd do
  for n in #[``miss, ``miss_nonneg, ``miss_swap, ``miss_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
