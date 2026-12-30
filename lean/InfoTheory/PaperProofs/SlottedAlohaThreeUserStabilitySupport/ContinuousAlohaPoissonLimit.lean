import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds
import Lean.Util.CollectAxioms

/-! The Poisson limit of bounded test expectations in Bernoulli
Euler approximations. -/

open Filter ProbabilityTheory
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def harrisEulerWeight (r : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (r / n) ^ k * (1 - r / n) ^ (n - k)

def harrisPoissonWeight (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * r ^ k / k.factorial

/-- Pointwise binomial-to-Poisson convergence extends to every bounded
test of the number of events. The exponential series dominates the
Euler weights uniformly once the step probability is at most one. -/
theorem harris_euler_weighted_expectation_limit (r : ℝ) (hr : 0 ≤ r)
    (v : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ k, |v k| ≤ C) :
    Tendsto (fun n => ∑' k, harrisEulerWeight r n k * v k) atTop
      (𝓝 (∑' k, harrisPoissonWeight r k * v k)) := by
  have hn_mul : Tendsto (fun n : ℕ => (n : ℝ) * (r / n)) atTop (𝓝 r) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp [hn₀]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => (r ^ k / k.factorial) * C)
    ((Real.summable_pow_div_factorial r).mul_right C) ?_ ?_
  · intro k
    exact (tendsto_choose_mul_pow_of_tendsto_mul_atTop k hn_mul).mul_const (v k)
  · have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hnat.eventually (eventually_ge_atTop r)] with n hn hnr k
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hp₀ : 0 ≤ r / (n : ℝ) := div_nonneg hr hnpos.le
    have hp₁ : r / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr hnr
    have hb₀ : 0 ≤ harrisEulerWeight r n k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
        (pow_nonneg (sub_nonneg.mpr hp₁) _)
    have hb₁ : harrisEulerWeight r n k ≤ r ^ k / k.factorial := by
      unfold harrisEulerWeight
      calc
        _ ≤ (n.choose k : ℝ) * (r / n) ^ k :=
          mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
            (pow_le_one₀ (sub_nonneg.mpr hp₁) (sub_le_self _ hp₀))
        _ ≤ ((n : ℝ) ^ k / k.factorial) * (r / n) ^ k :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (pow_nonneg hp₀ _)
        _ = _ := by
          have hc : (n : ℝ) * (r / n) = r := by field_simp [hnpos.ne']
          rw [div_mul_eq_mul_div, ← mul_pow, hc]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb₀]
    exact mul_le_mul hb₁ (hv k) (abs_nonneg _) (div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _))

open Lean Elab Command in
run_cmd do
  let n := ``harris_euler_weighted_expectation_limit
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
