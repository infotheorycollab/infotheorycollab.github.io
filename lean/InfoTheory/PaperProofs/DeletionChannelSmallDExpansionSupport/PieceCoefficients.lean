import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PowerWeights

/-! Taylor coefficients of a sum of analytic pieces whose disk radii shrink inversely with the index. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

structure Pieces (P : ℕ → ℂ → ℂ) (a c B : ℝ) : Prop where
  pos : 0 < a
  decay : 0 < c
  bound : 0 < B
  disk : ∀ k : ℕ, DiskBound (P k) (2*a/(k+1:ℝ)) (B*exp (-c*k))
  zero : ∀ k, P k 0 = 0

variable {P : ℕ → ℂ → ℂ} {a c B : ℝ}

def seriesCoeff (P : ℕ → ℂ → ℂ) (j : ℕ) := ∑' k, coefficient (P k) j

theorem Pieces.coeff_major (h : Pieces P a c B) (j k : ℕ) :
    ‖coefficient (P k) j‖ ≤ (B / (2*a)^j) * moment c j k := by
  refine ((h.disk k).cauchy j).trans_eq ?_
  rw [moment,div_pow,div_div_eq_mul_div]
  ring

theorem Pieces.coeff_summable (h : Pieces P a c B) (j : ℕ) :
    Summable (fun k => ‖coefficient (P k) j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.coeff_major j)
    ((moment_sum h.decay j).1.mul_left _)

theorem Pieces.coeff_bound (h : Pieces P a c B) (j : ℕ) :
    ‖seriesCoeff P j‖ ≤ (B * exp (c/2) * (1 - exp (-c/2))⁻¹) *
      (1/(a*c))^j * j.factorial := by
  have ha := h.pos
  have hb := h.bound
  have hc := h.decay
  obtain ⟨hs,ht⟩ := moment_sum hc j
  have hh := h.coeff_summable j
  refine (norm_tsum_le_tsum_norm hh).trans
    ((hh.tsum_le_tsum (h.coeff_major j) (hs.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  have he : 1/(a*c) = (2/c)/(2*a) := by field_simp
  rw [he,div_pow,major]
  ring

theorem Pieces.zero_coeff (h : Pieces P a c B) : seriesCoeff P 0 = 0 := by
  simp [seriesCoeff,coefficient,h.zero]

open Lean in
run_cmd do
  for nm in #[``Pieces.coeff_major,``Pieces.coeff_summable,``Pieces.coeff_bound,``Pieces.zero_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
