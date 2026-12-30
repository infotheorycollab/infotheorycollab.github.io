import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalDependency
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Convert the two actual dependence sums into the critical Poisson limit. -/

noncomputable section

open Filter
open scoped BigOperators Classical Topology
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem lengthTwoPoisson_zero_error (n : ℕ) (Z : TournamentBits n → ℕ) (μ : ℝ) :
    |randomTournamentProb n (fun ω => Z ω = 0) - Real.exp (-μ)| ≤ 2 * tvDistPoisson n Z μ := by
  let a (j : ℕ) := randomTournamentProb n (fun ω => Z ω = j)
  let b (j : ℕ) := Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)
  have ha : Summable a := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image Z) ?_
    intro j hj
    have hNone (ω : TournamentBits n) : Z ω ≠ j := fun h => hj (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, h⟩)
    simp [a, randomTournamentProb, hNone]
  have hb : Summable b := by
    simpa only [b, mul_div_assoc] using (Real.summable_pow_div_factorial μ).mul_left (Real.exp (-μ))
  have hAbs : Summable (fun j => |a j - b j|) := by
    simpa only [Real.norm_eq_abs] using (ha.sub hb).norm
  have hTerm := hAbs.le_tsum 0 (fun j _ => abs_nonneg (a j - b j))
  change |a 0 - Real.exp (-μ)| ≤ 2 * ((1 / 2) * ∑' j, |a j - b j|)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  simpa only [b, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] using hTerm

/-- The distinct dependent-pair sum in the Chen–Stein estimate, with the
diagonal removed from each true dependency neighborhood. -/
def lengthTwoB2 (n m : ℕ) : ℝ :=
  ∑ a : lengthTwoCandidates n m, ∑ b ∈ (lengthTwoNeighbor a).erase a,
    randomTournamentProb n (fun ω => lengthTwoCandidateEvent a.1 ω ∧ lengthTwoCandidateEvent b.1 ω)

theorem eventually_lengthTwo_tv_lt (hCS : ChenSteinInput)
    (hB2 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoB2 n m < δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      tvDistPoisson n (lengthTwoZ n m) (lengthTwoMu n m) < δ := by
  have hHalf : 0 < δ / 2 := by positivity
  filter_upwards [eventually_lengthTwo_b1_lt_of_window hHalf, hB2 hHalf] with n h₁ h₂ m hm
  have hTV := lengthTwoZ_tv_le hCS (n := n) (m := m)
  have hSum := h₁ m hm
  have hPairs := h₂ m hm
  unfold lengthTwoB2 at hPairs
  linarith only [hTV, hSum, hPairs]

/-- Along every critical sequence, the exact candidate count converges to
the Poisson law in total variation once the distinct pair sum vanishes. -/
theorem lengthTwo_critical_poisson_limit (hCS : ChenSteinInput)
    (hB2 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoB2 n m < δ)
    (n m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hWindow : ∀ᶠ i in atTop, |(m i : ℝ) - lengthTwoXn (n i)| ≤ lengthTwoEtaN (n i)) :
    Tendsto (fun i => tvDistPoisson (n i) (lengthTwoZ (n i) (m i)) (lengthTwoMu (n i) (m i))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [hn.eventually (eventually_lengthTwo_tv_lt hCS hB2 hδ), hWindow] with i hi hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDistPoisson_nonneg _ _ _)]
  exact hi (m i) hw

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
