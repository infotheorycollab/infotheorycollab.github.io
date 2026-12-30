import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Score
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]
variable {t : ℕ} {γ : ℝ}

theorem mean_A {x u : α} (h : u ≠ x) :
    avg (fun w : Book t α β => costA w x u) = (1/2)^t := by
  have ht := avg_pow t (fun c : Column α β => matchBit (c.1 x) (c.1 u))
  rw [avg_first (β := β) h] at ht
  exact ht

theorem mean_B {y v : β} (h : v ≠ y) :
    avg (fun w : Book t α β => costB w y v) = (1/2)^t := by
  have ht := avg_pow t (fun c : Column α β => matchBit (c.2 y) (c.2 v))
  rw [avg_second (α := α) h] at ht
  exact ht

theorem mean_AB {x u : α} {y v : β} (h : u ≠ x) (k : v ≠ y) (γ : ℝ) :
    avg (fun w : Book t α β => costAB γ w x y u v) = ((2:ℝ)^(γ-3/2))^t := by
  have ht := avg_pow t (fun c : Column α β => tilt γ (c.1 x) (c.2 y) (c.1 u) (c.2 v))
  rw [avg_joint h k] at ht
  exact ht

theorem mean_tail (x : α) (y : β) (γ : ℝ) :
    avg (fun w : Book t α β => tailCost γ w x y) ≤ exp (-2*γ^2)^t := by
  let f := fun c : Column α β => tailFactor γ (c.1 x) (c.2 y)
  have hf : 0 ≤ avg f := by
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun _ _ => (exp_pos _).le
  exact (avg_pow t f).trans_le (pow_le_pow_left₀ hf (avg_signed x y γ) t)

theorem erase_bound (i : α) (f : α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, j ≠ i → f j ≤ b) :
    ∑ j ∈ univ.erase i, f j ≤ Fintype.card α * b := by
  apply le_trans (sum_le_sum (fun j hj => h j (mem_erase.mp hj).1))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hb

open Lean in
run_cmd do
  for n in #[``mean_A, ``mean_B, ``mean_AB, ``mean_tail, ``erase_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
