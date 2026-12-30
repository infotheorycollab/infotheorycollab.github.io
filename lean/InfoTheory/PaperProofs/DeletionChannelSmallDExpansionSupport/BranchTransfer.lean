import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Coherent
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LogBranch

/-! A uniform signed Taylor estimate for an analytic prefactor times the model branch, plus an analytic remainder. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey Filter
open scoped Topology

def signedCoeff (f : ℂ → ℂ) (k : ℕ) := (coefficient f k * (-1:ℂ)^k).re

variable {M L : ℂ → ℂ} {C : ℝ}

theorem signed_bound (h : DiskBound M 2 C) (k : ℕ) :
    |signedCoeff M k| ≤ C * envelope k := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa [norm_mul,norm_pow,envelope,div_pow,div_eq_mul_inv] using h.cauchy k

theorem signed_total (h : DiskBound M 2 C) :
    (∑' k, signedCoeff M k) = (M (-1)).re :=
  (Complex.hasSum_re (h.series (z := -1) (by norm_num))).tsum_eq

theorem signed_product (h : AnalyticAt ℂ M 0) (m : ℕ) :
    signedCoeff (M*branch) m = signedConv (signedCoeff M) m := by
  rw [signedCoeff,coeff_mul h branch_analytic,sum_mul]
  change Complex.reCLM _ = _
  rw [map_sum,signedConv]
  apply sum_congr rfl
  intro k hk
  have hn : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hs : (-1:ℂ)^(m-k)*(-1)^m = (-1)^k := by
    conv_rhs => rw [← one_mul ((-1:ℂ)^k)]
    rw [show (-1:ℂ)^m = (-1)^(m-k)*(-1)^k by rw [← pow_add,Nat.sub_add_cancel hn],
      ← mul_assoc,← mul_pow]
    simp
  rw [branch_coeff,show coefficient M k * ((-1:ℂ)^(m-k) * (logKernel (m-k):ℂ)) * (-1)^m =
      coefficient M k * (-1)^k * logKernel (m-k) by
    calc
      _ = coefficient M k * ((-1:ℂ)^(m-k)*(-1)^m) * logKernel (m-k) := by ring
      _ = _ := by rw [hs]]
  simp [signedCoeff,Complex.mul_re]

theorem branch_transfer {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ M L : ℂ → ℂ, DiskBound M 2 C → DiskBound L 2 C →
      a ≤ (M (-1)).re → a/2 ≤ (m:ℝ)^2 * signedCoeff (M*branch+L) m ∧
        (m:ℝ)^2 * signedCoeff (M*branch+L) m ≤ C+a/2 := by
  filter_upwards [coherent_sign ha C] with m hm M L hM hL hp
  have hm' := hM.analytic 0 (by norm_num)
  have hl := hL.analytic 0 (by norm_num)
  have he : signedCoeff (M*branch+L) m = signedConv (signedCoeff M) m + signedCoeff L m := by
    rw [← signed_product hm',signedCoeff,coeff_add (hm'.mul branch_analytic) hl,
      add_mul,Complex.add_re]
    rfl
  rw [he]
  apply hm _ _ (signed_bound hM) (signed_bound hL)
  · rwa [signed_total hM]
  rw [signed_total hM]
  exact (Complex.re_le_norm _).trans (hM.bound _ (by norm_num))

open Lean in
run_cmd do
  for nm in #[``signed_bound,``signed_total,``signed_product,``branch_transfer] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
