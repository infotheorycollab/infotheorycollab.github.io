import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationLabelBits

/-! Exact output probability and bit cost for independent rejection draws. -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Every output label has its uniform mass after summing over all numbers
of rejected blocks. -/
theorem labelRejection_output_mass {n : ℕ} (hn : 0 < n) (_j : Fin n) :
    ∑' k : ℕ, (1 - (n : ℝ) / (2 : ℝ) ^ labelBitWidth n) ^ k *
      (1 / (2 : ℝ) ^ labelBitWidth n) = 1 / (n : ℝ) := by
  let p := (n : ℝ) / (2 : ℝ) ^ labelBitWidth n
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := by dsimp only [p]; positivity
  have hDen : (n : ℝ) ≤ (2 : ℝ) ^ labelBitWidth n := by exact_mod_cast (labelBitWidth_bounds hn).1
  have hp' : p ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hDen)
  change (∑' k : ℕ, (1 - p) ^ k * (1 / (2 : ℝ) ^ labelBitWidth n)) = 1 / (n : ℝ)
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr hp') (by linarith only [hp]), sub_sub_cancel]
  rw [mul_comm, ← div_eq_mul_inv]
  exact label_with_rejection_normalized hn

/-- The number of fair bits drawn is the fixed block width times the
expected number of attempts. -/
theorem labelRejection_expected_bits_le {n : ℕ} (hn : 0 < n) :
    (labelBitWidth n : ℝ) * (∑' k : ℕ, (1 - (n : ℝ) / (2 : ℝ) ^ labelBitWidth n) ^ k) ≤ 2 * n := by
  have hWidth : (labelBitWidth n : ℝ) ≤ n := by exact_mod_cast (labelBitWidth_bounds hn).2.2
  have hSum := labelExpectedBitBlocks_le hn
  exact (mul_le_mul hWidth hSum (by
    apply tsum_nonneg
    intro k
    apply pow_nonneg
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [one_mul] using (by exact_mod_cast (labelBitWidth_bounds hn).1 : (n : ℝ) ≤ (2 : ℝ) ^ labelBitWidth n))
    (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
