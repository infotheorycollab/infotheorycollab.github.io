import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]

def avg (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

theorem avg_congr {f g : α → ℝ} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem avg_add (f g : α → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_mul (c : ℝ) (f : α → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  rw [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem avg_swap (f : α → β → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]

theorem avg_sum (s : Finset β) (f : α → β → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg (fun i => f i j) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem avg_pow (n : ℕ) (f : α → ℝ) :
    avg (fun w : Fin n → α => ∏ i, f (w i)) = avg f ^ n := by
  unfold avg
  rw [div_pow,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  congr 1
  simpa using (Fintype.prod_sum (fun (_ : Fin n) i => f i)).symm

theorem some_le_avg [Nonempty α] (f : α → ℝ) : ∃ x, f x ≤ avg f := by
  by_contra h
  have ht := sum_lt_sum_of_nonempty (s := (univ : Finset α)) univ_nonempty
    (f := fun _ => avg f) (g := f) (fun i _ => lt_of_not_ge fun he => h ⟨i,he⟩)
  have hp : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [sum_const,card_univ,nsmul_eq_mul,avg,mul_div_cancel₀ _ hp] at ht
  exact lt_irrefl _ ht

open Lean in
run_cmd do
  for n in #[``avg, ``avg_congr, ``avg_mono, ``avg_add, ``avg_mul, ``avg_const, ``avg_swap, ``avg_sum, ``avg_pow, ``some_le_avg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
