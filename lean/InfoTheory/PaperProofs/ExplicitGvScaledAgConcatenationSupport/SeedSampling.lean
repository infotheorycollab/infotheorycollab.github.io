import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Geometric rejection sampling for the independent nonzero field multipliers. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Each nonzero symbol is returned with the same probability. The summand
is the probability of exactly `j` zero draws followed by that symbol. -/
theorem rejectionSampling_symbol_mass {Q : ℕ} (hQ : 2 ≤ Q) :
    (∑' j : ℕ, ((Q : ℝ)⁻¹) ^ j * (Q : ℝ)⁻¹) = ((Q : ℝ) - 1)⁻¹ := by
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hq0 : 0 ≤ (Q : ℝ)⁻¹ := inv_nonneg.mpr hQ0.le
  have hq1 : (Q : ℝ)⁻¹ < 1 := (inv_lt_one₀ hQ0).mpr (by linarith)
  have hQm : 0 < (Q : ℝ) - 1 := by linarith
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  field_simp [hQ0.ne', hQm.ne', (sub_pos.mpr hq1).ne']

/-- Each attempt uses `k` bits. Summing the survival probabilities of one
rejection loop bounds the expected cost of `n` independent loops by `2kn`. -/
theorem rejectionSampling_expected_bits_le {Q : ℕ} (hQ : 2 ≤ Q) (k n : ℕ) :
    (n : ℝ) * k * (∑' j : ℕ, ((Q : ℝ)⁻¹) ^ j) ≤ 2 * (n : ℝ) * k := by
  have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : 0 ≤ (Q : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hqHalf : (Q : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hQ2
  have hq1 : (Q : ℝ)⁻¹ < 1 := hqHalf.trans_lt (by norm_num)
  have hRecip : (1 - (Q : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ 1 - (Q : ℝ)⁻¹ by linarith only [hqHalf])
    norm_num at h ⊢
    exact h
  rw [tsum_geometric_of_lt_one hq0 hq1]
  calc
    _ ≤ (n : ℝ) * k * 2 := mul_le_mul_of_nonneg_left hRecip (by positivity)
    _ = _ := by ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``rejectionSampling_symbol_mass, ``rejectionSampling_expected_bits_le] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
