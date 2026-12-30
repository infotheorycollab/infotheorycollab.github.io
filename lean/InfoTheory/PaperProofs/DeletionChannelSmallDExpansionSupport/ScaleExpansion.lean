import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScaleModel

/-! Restricting the actual approximation region to the quadratic cutoff gives an expansion of the limiting real function. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {P : ℕ → ℂ → ℂ} {E : ℝ → ℂ} {N : ℕ} {b c B : ℝ}

theorem quadratic_radius (hb : 0 < b) (hn : 6 ≤ N) (k : ℕ) {x : ℝ} (hx : 0 < x)
    (hu : x*((k:ℝ)+1)^2 ≤ radius b N) :
    x ≤ b / (((N+k:ℕ):ℝ) * log ((N+k:ℕ):ℝ)) := by
  have ht : (6:ℝ) ≤ N := by exact_mod_cast hn
  have hs : (N:ℝ)+k ≤ N*(k+1:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have hh : 1 < (N:ℝ)+k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp := log_pos hh
  have hg := log_le_sub_one_of_pos (show 0 < (N:ℝ)+k by positivity)
  rw [Nat.cast_add,le_div_iff₀ (by positivity)]
  unfold radius at hu
  rw [le_div_iff₀ (by positivity)] at hu
  calc
    _ ≤ x * ((N:ℝ)*(k+1:ℝ) * ((N:ℝ)*(k+1:ℝ))) := by gcongr; linarith
    _ ≤ b := by linarith

theorem ScaleModel.asymptotic (h : ScaleModel P E N b c B) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x → x ≤ radius b N →
      ‖E x - piecePolynomial (pieces (fun k => P (N+k))) m x‖ ≤ D*x^m := by
  apply expansion h.to_pieces
  intro k x hx hu
  refine (h.real_bound (N+k) (by omega) x hx.le
    (quadratic_radius h.pos h.start k hx hu)).trans ?_
  have hb := h.bound
  have hc := h.decay
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by linarith)
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast (show k ≤ N+k by omega)) (by linarith)

open Lean in
run_cmd do
  for nm in #[``quadratic_radius,``ScaleModel.asymptotic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
