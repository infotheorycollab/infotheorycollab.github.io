import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Block-reset positivity for signed cylinder weights in Lemma 2.
Use the homogeneous cone ‖v‖₁ ≤ 2 ∑ v, so normalization after each
block is unnecessary. -/
noncomputable section
open Finset Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
namespace Reset

variable {ι : Type*} [Fintype ι]

def mass (v : ι → ℝ) := ∑ i, v i
def variation (v : ι → ℝ) := ∑ i, |v i|
def Good (v : ι → ℝ) : Prop := 0 < mass v ∧ variation v ≤ 2 * mass v

variable {v : ι → ℝ} {A Q : Matrix ι ι ℝ} {r : ℝ}

theorem variation_bound (v : ι → ℝ) (A : Matrix ι ι ℝ) (r : ℝ)
    (ha : ∀ i, variation (A i) ≤ r) :
    variation (v ᵥ* A) ≤ variation v * r := by
  unfold variation
  simp_rw [vecMul_apply_eq_sum]
  refine le_trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp_rw [abs_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)

theorem mass_bound (v : ι → ℝ) (Q : Matrix ι ι ℝ) (r : ℝ)
    (hq : ∀ i, |mass (Q i) - r| ≤ r/32) :
    |mass (v ᵥ* Q) - mass v * r| ≤ variation v * (r/32) := by
  unfold mass variation
  simp_rw [vecMul_apply_eq_sum]
  rw [sum_comm, sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sum, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)

theorem single_column (v : ι → ℝ) (Q : Matrix ι ι ℝ)
    (hcol : ∃ c, ∀ i j, j ≠ c → Q i j = 0) :
    variation (v ᵥ* Q) = |mass (v ᵥ* Q)| := by
  obtain ⟨c,hc⟩ := hcol
  have h (j : ι) (hj : j ≠ c) : (v ᵥ* Q) j = 0 := by
    simp [vecMul_apply_eq_sum, fun i => hc i j hj]
  unfold variation mass
  rw [sum_eq_single_of_mem c (mem_univ _) (fun j _ hj => by rw [h j hj, abs_zero]),
    sum_eq_single_of_mem c (mem_univ _) (fun j _ hj => h j hj)]

/-- For an arbitrary short block the mass is positive. A full block
also resets the variation ratio to at most 9/7. -/
theorem block_step (hv : Good v) (hr : 0 < r)
    (hq : ∀ i, |mass (Q i) - r| ≤ r/32)
    (ha : ∀ i, variation ((A-Q) i) ≤ r/32) :
    7/8 * (mass v * r) ≤ mass (v ᵥ* A) ∧
    mass (v ᵥ* A) ≤ 9/8 * (mass v * r) ∧
    ((∃ c, ∀ i j, j ≠ c → Q i j = 0) →
      variation (v ᵥ* A) ≤ 9/7 * mass (v ᵥ* A)) := by
  have hc := mul_le_mul_of_nonneg_right hv.2 hr.le
  have hp := mul_pos hv.1 hr
  have hq' := abs_le.mp (mass_bound v Q r hq)
  have he := variation_bound v (A-Q) _ ha
  rw [vecMul_sub] at he
  have hd : |mass (v ᵥ* A) - mass (v ᵥ* Q)| ≤ variation v * (r/32) := by
    unfold mass
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans he
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  refine ⟨by linarith, by linarith, fun hcol => ?_⟩
  have ht : variation (v ᵥ* A) ≤ variation (v ᵥ* A - v ᵥ* Q) + variation (v ᵥ* Q) := by
    unfold variation
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [Pi.sub_apply]
      simpa using abs_add_le ((v ᵥ* A) i - (v ᵥ* Q) i) ((v ᵥ* Q) i)
  rw [single_column v Q hcol, abs_of_nonneg (by linarith : 0 ≤ mass (v ᵥ* Q))] at ht
  linarith

open Lean in
run_cmd do
  for nm in #[``variation_bound, ``mass_bound, ``single_column, ``block_step] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Reset
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
