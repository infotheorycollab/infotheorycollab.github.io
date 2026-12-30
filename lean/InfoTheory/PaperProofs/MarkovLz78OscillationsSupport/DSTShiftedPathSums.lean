import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTInfinitePathWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTShiftedProduct

/-! At integer shifts the full path weights recover the known ordered
inverse products that give the canonical Poisson Taylor coefficients. -/

noncomputable section

open Filter
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem tiltedEdgeMat_nat_eq {s : ℕ} (M : PosMarkov s) (k : ℕ) :
    tiltedEdgeMat M (k : ℝ) = M.entryPowMat k := by
  ext i j
  simp only [tiltedEdgeMat, PosMarkov.entryPowMat, Matrix.of_apply, Real.rpow_natCast]

/-- At a natural shift, the cutoff product is the corresponding tail
of the ordered inverse product `U`. -/
theorem dstLevelInverseProduct_natShift {s : ℕ} (M : PosMarkov s) (k start n : ℕ) :
    dstLevelInverseProduct M (dstConsecutiveLevels (k : ℝ) start n) =
      shiftedProdUPartial M (k + start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hGrades : dstConsecutiveLevels (k : ℝ) start (n + 1) =
        dstConsecutiveLevels (k : ℝ) start n ++ [((start + n : ℕ) : ℝ) + 2 + (k : ℝ)] := by
      rw [dstConsecutiveLevels_add]
      rfl
    rw [hGrades, dstLevelInverseProduct, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    change dstLevelInverseProduct M (dstConsecutiveLevels (k : ℝ) start n) *
      PosMarkov.neumannInv (tiltedEdgeMat M (((start + n : ℕ) : ℝ) + 2 + (k : ℝ))) = _
    rw [ih, shiftedProdUPartial]
    have hGrade : ((start + n : ℕ) : ℝ) + 2 + (k : ℝ) = ((k + start + n + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hGrade, tiltedEdgeMat_nat_eq]

/-- The infinite path sum at every natural shift has the exact matrix
entry in the canonical Taylor recurrence. -/
theorem dstPathWeight_hasSum_natShift {s : ℕ} (M : PosMarkov s) (k : ℕ) (i j : Fin s) :
    HasSum (dstPathWeight M (k : ℝ) i j) ((M.prodUInvPartial k * M.prodU) i j) := by
  have hShift : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hT : Tendsto (fun n => dstLevelInverseProduct M (dstConsecutiveLevels (k : ℝ) 0 n) i j)
      atTop (𝓝 ((M.prodUInvPartial k * M.prodU) i j)) := by
    simpa only [dstLevelInverseProduct_natShift, add_zero] using tendsto_shiftedProdUPartial M k i j
  exact dstPathWeight_hasSum_of_cutoff_limit M hShift i j
    (dstLevelInverseProduct_entry_le M hShift i j) hT

end InfoTheory.PaperProofs.MarkovLz78Oscillations
