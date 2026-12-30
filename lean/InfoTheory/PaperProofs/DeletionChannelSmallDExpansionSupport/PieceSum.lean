import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PieceCoefficients
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ClippedTaylor

/-! Termwise summation of Taylor polynomials and the error of the quadratically clipped sum. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {P : ℕ → ℂ → ℂ} {a c B x : ℝ}

def piecePolynomial (P : ℕ → ℂ → ℂ) (m : ℕ) (z : ℂ) :=
  ∑ j ∈ range m, seriesCoeff P j * z^j

def remainderFactor (a c B : ℝ) (m : ℕ) :=
  ((m+2:ℝ) * B / a^m) * ∑' k, moment c (2*m) k

theorem Pieces.sum_trunc (h : Pieces P a c B) (m : ℕ) (z : ℂ) :
    HasSum (fun k => trunc (P k) m z) (piecePolynomial P m z) := by
  unfold piecePolynomial seriesCoeff trunc
  exact hasSum_sum fun j _ => (h.coeff_summable j).of_norm.hasSum.mul_right (z^j)

theorem Pieces.clipped_error (h : Pieces P a c B) (hx : 0 ≤ x) {F : ℂ}
    (hF : HasSum (fun k => clipped (P k) a x k) F) (m : ℕ) :
    ‖F - piecePolynomial P m x‖ ≤ remainderFactor a c B m * x^m := by
  have hs := (moment_sum h.decay (2*m)).1
  apply (hF.sub (h.sum_trunc m x)).norm_le_of_bounded
    ((hs.hasSum.mul_left ((m+2:ℝ)*B/a^m)).mul_right (x^m))
  intro k
  refine (clipped_bound h.pos (h.disk k) hx m).trans_eq ?_
  unfold moment
  rw [pow_mul,div_pow,mul_pow]
  ring

open Lean in
run_cmd do
  for nm in #[``Pieces.sum_trunc,``Pieces.clipped_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
