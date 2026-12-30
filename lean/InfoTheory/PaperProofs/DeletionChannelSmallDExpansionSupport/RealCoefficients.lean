import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScaleExpansion
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SeriesLimit

/-! The limiting coefficients of an expansion of a real function are real, without any identification of the first two coefficients. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {P : ℕ → ℂ → ℂ} {Y : ℝ → ℝ} {N : ℕ} {b c B : ℝ}

theorem ScaleModel.imaginary_zero (h : ScaleModel P (fun x => Y x) N b c B) (j : ℕ) :
    (scaleCoeff P N j).im = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let Q := pieces (fun k => P (N+k))
    have hr := h.to_pieces.pos
    obtain ⟨D,hD,hh⟩ := h.asymptotic (j+1)
    by_contra hne
    have ha : 0 < |(scaleCoeff P N j).im| := abs_pos.mpr hne
    let x := min (radius b N) (|(scaleCoeff P N j).im|/(2*D))
    have hx : 0 < x := lt_min hr (by positivity)
    have hu : x ≤ radius b N := min_le_left _ _
    have hl : x*(2*D) ≤ |(scaleCoeff P N j).im| :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hz (i : ℕ) (hi : i ∈ range j) : (seriesCoeff Q i * (x:ℂ)^i).im = 0 := by
      have ht : (seriesCoeff Q i).im = 0 := ih i (mem_range.mp hi)
      rw [← Complex.ofReal_pow,Complex.mul_im,ht,Complex.ofReal_im]
      simp
    have he : (piecePolynomial Q (j+1) x).im = (scaleCoeff P N j).im * x^j := by
      rw [piecePolynomial,sum_range_succ,Complex.add_im,Complex.im_sum,
        sum_eq_zero hz,zero_add,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
      simp [Q,scaleCoeff]
    have hv := (Complex.abs_im_le_norm _).trans (hh x hx hu)
    change |((Y x:ℂ) - piecePolynomial Q (j+1) x).im| ≤ D*x^(j+1) at hv
    rw [Complex.sub_im,Complex.ofReal_im,he,zero_sub,abs_neg,abs_mul,
      abs_of_pos (pow_pos hx j),pow_succ,mul_comm (x^j),← mul_assoc] at hv
    have ht := (mul_le_mul_iff_left₀ (pow_pos hx j)).mp hv
    linarith

open Lean in
run_cmd do
  for nm in #[``ScaleModel.imaginary_zero] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
