import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! Expected operation counts for sequential randomized degree-reduction stages. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Expected cumulative cost of at most `stages` transitions. The price is
the conditional expected cost of one transition in the current state. -/
def expectedSequentialCost {State : Type*} (step : State → PMF State)
    (price : State → ℝ≥0∞) : ℕ → State → ℝ≥0∞
  | 0, _ => 0
  | m + 1, state => price state + ∑' next, step state next * expectedSequentialCost step price m next

/-- A cap on the number of stages multiplies the uniform conditional cost,
even when the demand graph at a stage depends on all prior random draws. -/
theorem expectedSequentialCost_le {State : Type*} (step : State → PMF State)
    (price : State → ℝ≥0∞) {budget : ℝ≥0∞} (hPrice : ∀ state, price state ≤ budget) :
    ∀ (m : ℕ) (state : State), expectedSequentialCost step price m state ≤ (m : ℝ≥0∞) * budget := by
  intro m
  induction m with
  | zero => simp [expectedSequentialCost]
  | succ m ih =>
    intro state
    rw [expectedSequentialCost]
    have hNext : (∑' next, step state next * expectedSequentialCost step price m next) ≤
        (m : ℝ≥0∞) * budget := by
      calc
        _ ≤ ∑' next, step state next * ((m : ℝ≥0∞) * budget) := by
          exact tsum_le_tsum (fun next => by gcongr; exact ih next)
        _ = _ := by rw [ENNReal.tsum_mul_right, (step state).tsum_coe, one_mul]
    calc
      _ ≤ budget + (m : ℝ≥0∞) * budget := add_le_add (hPrice state) hNext
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
