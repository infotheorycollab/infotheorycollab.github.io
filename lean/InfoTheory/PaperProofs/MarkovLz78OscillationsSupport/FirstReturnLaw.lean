import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ReturnWordLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovRenewalPaths

/-! The law of a complete first-return word and its scalar cost. -/

noncomputable section

open Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The number and values of letters strictly before the final return.
The initial state and the final return state are both fixed. -/
abbrev FirstReturnWord (s : ℕ) := Σ n : ℕ, Fin n → Fin s

/-- Probability mass for a candidate first-return word. -/
def firstReturnWordWeight {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (w : FirstReturnWord s) : ℝ≥0∞ :=
  if ∀ k, w.2 k ≠ j then markovSuffixPMF M (w.1 + 1) j (Fin.snoc w.2 j) else 0

private theorem firstReturnAtMass_summable {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    Summable (firstReturnAtMass M j) := by
  have hEq : firstReturnAtMass M j = fun n => ∑ i, returnSurvivor M j n i * M.P i j :=
    funext fun n => firstReturnAtMass_eq_incoming M j n
  rw [hEq]
  exact summable_sum fun i _ => (returnSurvivor_summable M j i).mul_right (M.P i j)

private theorem firstReturnAtMass_nonneg {s : ℕ} (M : PosMarkov s) (j : Fin s) (n : ℕ) :
    0 ≤ firstReturnAtMass M j n := by
  apply Finset.sum_nonneg
  intro w _
  split_ifs <;> positivity

/-- The weights over all finite first-return words sum to one. -/
theorem firstReturnWordWeight_total {s : ℕ} (M : PosMarkov s) (j : Fin s) :
    (∑' w, firstReturnWordWeight M j w) = 1 := by
  rw [tsum_sigma']
  have hInner (n : ℕ) :
      (∑' w : Fin n → Fin s, firstReturnWordWeight M j ⟨n, w⟩) =
        ENNReal.ofReal (firstReturnAtMass M j n) := by
    rw [tsum_fintype, firstReturnAtMass, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun w _ => ?_
      unfold firstReturnWordWeight
      split_ifs with h
      · exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
      · simp
    · intro w _
      split_ifs <;> positivity
  simp_rw [hInner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (firstReturnAtMass_nonneg M j)
    (firstReturnAtMass_summable M j), firstReturnAtMass_total, ENNReal.ofReal_one]

/-- The law of the first-return word. -/
def firstReturnWordPMF {s : ℕ} (M : PosMarkov s) (j : Fin s) : PMF (FirstReturnWord s) :=
  ⟨firstReturnWordWeight M j, by
    simpa only [firstReturnWordWeight_total] using
      (CompleteLattice.summable : Summable (firstReturnWordWeight M j)).hasSum⟩

/-- The scalar renewal increment for the return state. -/
def firstReturnCostPMF {s : ℕ} (M : PosMarkov s) (j : Fin s) : PMF ℝ :=
  (firstReturnWordPMF M j).map (fun w => markovWalkCost M j (List.ofFn w.2 ++ [j]))

private theorem markovWalkCost_nonneg {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : List (Fin s)) : 0 ≤ markovWalkCost M i w := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons j w ih => exact add_nonneg (M.cost_pos i j).le (ih j)

/-- Each return contains at least one transition and so costs at least
minus the logarithm of the largest transition probability. -/
theorem firstReturnCostPMF_apply_eq_zero_of_lt_step {s : ℕ} (M : PosMarkov s) (j : Fin s)
    {x : ℝ} (hx : x < -Real.log M.pMax) : firstReturnCostPMF M j x = 0 := by
  rw [firstReturnCostPMF, PMF.map_apply]
  have hne (w : FirstReturnWord s) : x ≠ markovWalkCost M j (List.ofFn w.2 ++ [j]) := by
    have hLo : -Real.log M.pMax ≤ markovWalkCost M j (List.ofFn w.2 ++ [j]) := by
      rw [markovWalkCost_append]
      simp only [markovWalkCost, add_zero]
      exact (neg_le_neg (Real.log_le_log (M.pos _ _) (M.le_pMax _ _))).trans
        (le_add_of_nonneg_left (markovWalkCost_nonneg M j _))
    exact (hx.trans_le hLo).ne
  simp [hne]

/-- All scalar return increments are strictly positive. -/
theorem firstReturnCostPMF_apply_eq_zero_of_nonpos {s : ℕ} (M : PosMarkov s) (j : Fin s)
    {x : ℝ} (hx : x ≤ 0) : firstReturnCostPMF M j x = 0 :=
  firstReturnCostPMF_apply_eq_zero_of_lt_step M j
    (hx.trans_lt (neg_pos.mpr (Real.log_neg M.pMax_pos M.pMax_lt_one)))

end InfoTheory.PaperProofs.MarkovLz78Oscillations
