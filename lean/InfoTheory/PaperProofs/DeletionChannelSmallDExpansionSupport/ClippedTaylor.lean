import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TaylorBounds

/-! Approximate each analytic piece only on a quadratic subdisk. Outside it the zero extension still admits a polynomially weighted Taylor error. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {a B : ℝ} {f : ℂ → ℂ}

def clipped (f : ℂ → ℂ) (a x : ℝ) (k : ℕ) :=
  if x * ((k:ℝ)+1)^2 ≤ a then f x else 0

theorem clipped_bound (ha : 0 < a) {k : ℕ} (h : DiskBound f (2*a/(k+1:ℝ)) B)
    {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ‖clipped f a x k - trunc f m x‖ ≤ (m+2:ℝ)*B*(x*((k:ℝ)+1)^2/a)^m := by
  have hb := h.nonneg
  have hv : ‖(x:ℂ)‖ / (2*a/(k+1:ℝ)) ≤ x*((k:ℝ)+1)^2/a := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    field_simp
    nlinarith [show (0:ℝ) ≤ k by positivity]
  rw [clipped]
  split
  · rename_i ht
    have hh : ‖(x:ℂ)‖ ≤ 2*a/(k+1:ℝ)/2 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,le_div_iff₀ (by norm_num),
        le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (show (k+1:ℝ) ≤ (k+1:ℝ)^2 by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]) hx]
    refine (h.remainder hh m).trans ?_
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · rename_i ht
    have hu : 1 ≤ x*((k:ℝ)+1)^2 / a := (le_div_iff₀ ha).mpr (by linarith)
    rw [zero_sub,norm_neg,trunc]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
      B * (x*((k:ℝ)+1)^2/a)^m) ?_).trans ?_)
    · intro j hj
      refine (h.term _ _).trans (mul_le_mul_of_nonneg_left ?_ hb)
      exact (pow_le_pow_left₀ (by positivity) hv j).trans
        (pow_le_pow_right₀ hu (mem_range.mp hj).le)
    · rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
      gcongr
      linarith

open Lean in
run_cmd do
  for nm in #[``clipped_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
