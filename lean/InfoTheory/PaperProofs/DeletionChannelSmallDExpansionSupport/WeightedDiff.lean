import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FixedDisk

/-! Pair the mixed log count difference with a complex cylinder law bounded by a slowly increasing multiple of fair-input mass. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Mask Stretch Spectral

def term (w : List Bool → ℂ) (z : ℂ) (n : ℕ) :=
  ∑ x : Word n, w (List.ofFn x) * averageDiff z x

theorem weighted {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℂ) {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ x, ‖f x‖ ≤ B / Fintype.card α) :
    ‖∑ x, f x * g x‖ ≤ B * rms g := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, B / Fintype.card α * ‖g x‖ := by
      apply sum_le_sum
      intro x _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖g i‖) (fun _ => 1)
      simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul] at hh
      refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ B / Fintype.card α)).trans_eq ?_
      rw [rms]
      field_simp
      rw [sq_sqrt (by positivity),mul_right_comm]

theorem decay {w : List Bool → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ x, ‖w x‖ ≤ B * exp ((x.length:ℝ)/10000) / 2^x.length)
    {z : ℂ} (hz : ‖z‖ ≤ 1/10000) (hn : 1000 ≤ n) :
    ‖term w z n‖ ≤ B * (4*n) * exp (-(n:ℝ)/2000) := by
  have he (x : Word n) : ‖w (List.ofFn x)‖ ≤
      B * exp ((n:ℝ)/10000) / Fintype.card (Word n) := by
    simpa [Word] using hw (List.ofFn x)
  refine (weighted _ _ (by positivity) he).trans ?_
  refine (mul_le_mul_of_nonneg_left (fixed_norm hn hz) (by positivity :
    0 ≤ B * exp ((n:ℝ)/10000))).trans_eq ?_
  rw [show -(n:ℝ)/2000 = n/10000 + -3*n/5000 by ring,exp_add]
  ring

open Lean in
run_cmd do
  for nm in #[``weighted,``decay] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
