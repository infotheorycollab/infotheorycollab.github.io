import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BitCoefficients
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Variational

/-! Convert the conditional asymptotic expansion in nats into the capacity expansion in bits. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {P : ℕ → ℂ → ℂ} {N : ℕ} {b c B : ℝ}

theorem ScaleModel.bit_poly (h : ScaleModel P (fun x => excess x) N b c B)
    (m : ℕ) (x : ℝ) :
    piecePolynomial (pieces (fun k => P (N+k))) (m+1) x =
      (((∑ j ∈ range m, bitCoeff P N (j+1) * x^(j+1)) * log 2 : ℝ):ℂ) := by
  have hz : seriesCoeff (pieces (fun k => P (N+k))) 0 = 0 := h.to_pieces.zero_coeff
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [piecePolynomial,sum_range_succ',hz,zero_mul,add_zero,sum_mul,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [bitCoeff,mul_right_comm,div_mul_cancel₀ _ hl.ne',Complex.ofReal_mul,h.coeff_real,
    Complex.ofReal_pow]
  rfl

theorem ScaleModel.bit_remainder (h : ScaleModel P (fun x => excess x) N b c B) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 0 < x → x ≤ radius b N →
      |binaryDeletionCapacity x - (1-binaryEntropy x +
        ∑ j ∈ range m, bitCoeff P N (j+1)*x^(j+1))| ≤ D*x^(m+1) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨D,hD,hh⟩ := h.asymptotic (m+1)
  refine ⟨D / log 2,by positivity,?_⟩
  intro x hx hu
  have ht := hh x hx hu
  rw [h.bit_poly m x,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    excess,← sub_mul,abs_mul,abs_of_pos hl] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  convert ht using 3
  ring

open Lean in
run_cmd do
  for nm in #[``ScaleModel.bit_poly,``ScaleModel.bit_remainder] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
