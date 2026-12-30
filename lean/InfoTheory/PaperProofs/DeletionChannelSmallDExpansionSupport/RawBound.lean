import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawComplex

/-! Geometric summability of complex shortened lengths, uniformly on a bidisk shrinking as the spatial radius approaches two. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

def rowMajor (a b : ℝ) (n : ℕ) :=
  (1 + (1+|a|)*(n+1:ℝ)^2)*b^(n+1)

theorem major_sum (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (hu : b < 1) :
    Summable (rowMajor a b) := by
  have ht := summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖b‖ < 1 by rwa [norm_of_nonneg hb])
  have hh := (summable_geometric_of_lt_one hb hu).add (ht.mul_left (1+|a|))
  refine ((summable_nat_add_iff 1).mpr hh).congr ?_
  intro n
  simp only [rowMajor,Nat.cast_add,Nat.cast_one]
  ring

theorem raw_major (a : ℝ) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n : ℕ) :
    (∑ k ∈ range (n+2), ‖rawCTerm a t z n k‖ * R^k) ≤ rowMajor a b n := by
  have hh : ‖(1:ℂ)+t*centered a n‖ ≤ 1 + (1+|a|)*(n+1:ℝ)^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ht).trans (centered_bound a n))
  rw [row_norm,affine,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (fairRun.nonneg n)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (fairRun.nonneg n))
    (pow_le_pow_left₀ (by positivity) hz (n+1)) (by positivity) (by
      have := fairRun.nonneg n; positivity)).trans_eq ?_
  rw [rowMajor,mul_right_comm]
  change (1/2:ℝ)^(n+1)*(2*b)^(n+1)*_ = _
  rw [← mul_pow,show (1/2:ℝ)*(2*b)=b by ring,mul_comm]

theorem coeff_major (a : ℝ) {t z : ℂ} (ht : ‖t‖ ≤ 1) {R b : ℝ}
    (hr : 0 ≤ R) (hz : ‖1-z‖*R + ‖z‖ ≤ 2*b) (n k : ℕ) :
    ‖rawCTerm a t z n k‖ * R^k ≤ rowMajor a b n := by
  refine (single_norm a t z hr n k).trans ?_
  rw [← row_norm]
  exact raw_major a ht hr hz n

open Lean in
run_cmd do
  for nm in #[``major_sum,``raw_major,``coeff_major] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
