import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.AcyclicBrooks
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.SparsePackingABGMM

/-! Exact exponent and seed hypotheses for the printed sparse-packing theorem. -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-- Theorem 6(1) with precisely the printed seed hypotheses and exponent. -/
theorem thm6_part1_sparse_packing_exact {m : ℕ} {F : Type} [Field F]
    (B : Matrix (Fin m) (Fin m) F) (hB : IsFoolingMatrix B) (hrm : B.rank < m) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      randomTournamentProb n (fun ori =>
        expSpernerCapacity (tournamentOfBits n ori) ≤
          (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ∧
        (fittingRank (F := F) (tournamentOfBits n ori) : ℝ) ≤
          C * (n : ℝ) / (Real.log (n : ℝ)) ^ packingExponent B) ≥ 1 - 1 / (n : ℝ) := by
  have hmpos : 0 < m := (Nat.zero_le B.rank).trans_lt hrm
  haveI : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  have hcard := (prop1_part1_acyclic_obstruction hB).2.2.1
  rw [Fintype.card_fin] at hcard
  have hr : 1 ≤ B.rank := by
    by_contra! h
    rw [Nat.lt_one_iff.mp h, mul_zero] at hcard
    omega
  have hmin : 2 ≤ min (maxRowWeight B) (maxColWeight B) := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right B.rank (show min (maxRowWeight B) (maxColWeight B) ≤ 1 by omega)
    rw [one_mul] at hmul
    exact (Nat.not_le_of_gt hrm) (hcard.trans hmul)
  have hprod : 2 ≤ maxRowWeight B * maxColWeight B := by
    obtain ⟨hrow, hcol⟩ := le_min_iff.mp hmin
    exact (by decide : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hrow hcol)
  have htheta : Real.log ((m : ℝ) / (B.rank : ℝ)) /
      Real.log (Real.sqrt ((maxRowWeight B * maxColWeight B : ℕ) : ℝ)) = packingExponent B := by
    rw [Real.log_sqrt (by positivity), packingExponent, Fintype.card_fin, Nat.cast_mul]
    rw [div_div_eq_mul_div]
    ring
  simpa only [htheta] using thm6_part1_sparse_packing B hB (by omega) hr hrm hprod

/-- The three explicit identities in the FHLT comparison. -/
theorem fhltTheta_small_prime_values :
    fhltTheta 2 = Real.log 2 / Real.log 3 ∧
    fhltTheta 3 = Real.log 3 / Real.log 6 ∧
    fhltTheta 5 = Real.log 5 / Real.log 15 := by
  norm_num [fhltTheta]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
