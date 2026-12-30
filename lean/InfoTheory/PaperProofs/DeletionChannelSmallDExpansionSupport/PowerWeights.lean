import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TaylorBounds

/-! Summability of every polynomial moment of exponentially decaying scale errors, with explicit factorial dependence. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {c : ℝ}

def moment (c : ℝ) (j k : ℕ) := exp (-c*k) * ((k:ℝ)+1)^j

def major (c : ℝ) (j : ℕ) :=
  exp (c/2) * (j.factorial:ℝ) * (2/c)^j

theorem major_bound (hc : 0 < c) (j k : ℕ) :
    moment c j k ≤ major c j * exp (-c/2)^k := by
  have hh := pow_div_factorial_le_exp _
    (show (0:ℝ) ≤ c/2 * ((k:ℝ)+1) by positivity) j
  rw [div_le_iff₀ (by positivity)] at hh
  have hv : ((k:ℝ)+1)^j ≤ exp (c/2*((k:ℝ)+1))*j.factorial*(2/c)^j := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (by positivity))
    rw [← mul_pow]
    field_simp
  refine (mul_le_mul_of_nonneg_left hv (exp_pos (-c*k)).le).trans_eq ?_
  rw [major,← exp_nat_mul]
  have he : exp (-c*k) * exp (c/2*((k:ℝ)+1)) = exp (c/2) * exp ((k:ℝ)*(-c/2)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  linear_combination (j.factorial:ℝ)*(2/c)^j * he

theorem moment_sum (hc : 0 < c) (j : ℕ) :
    Summable (moment c j) ∧
      ∑' k, moment c j k ≤ major c j * (1 - exp (-c/2))⁻¹ := by
  have hh := (hasSum_geometric_of_lt_one (exp_pos (-c/2)).le
    (exp_lt_one_iff.mpr (by linarith : -c/2 < 0))).mul_left (major c j)
  have hs := Summable.of_nonneg_of_le (fun k => by unfold moment; positivity)
    (major_bound hc j) hh.summable
  exact ⟨hs,(hs.tsum_le_tsum (major_bound hc j) hh.summable).trans_eq hh.tsum_eq⟩

open Lean in
run_cmd do
  for nm in #[``major_bound,``moment_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
