import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BesselComputability
import Mathlib.Topology.Algebra.Order.Floor

/-! Draft: factorial domination of the rational Bessel remainder. -/
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem bessel_rational_remainder_tendsto_zero {z : ℚ} (hz : 0 ≤ z) :
    Tendsto (fun M : ℕ => (besselRationalRemainder z M : ℝ)) atTop (𝓝 0) := by
  have hz' : 0 ≤ (z : ℝ) := by exact_mod_cast hz
  have hnonneg (M : ℕ) : 0 ≤ (besselRationalRemainder z M : ℝ) := by
    unfold besselRationalRemainder
    push_cast
    positivity
  have hbound (M : ℕ) : (besselRationalRemainder z M : ℝ) ≤
      2*(z : ℝ)^M/(M.factorial : ℝ) := by
    have hfac : (1 : ℝ) ≤ (M.factorial : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos M))
    unfold besselRationalRemainder
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (z : ℝ)).const_mul 2
  apply squeeze_zero hnonneg hbound
  simpa [mul_div_assoc] using hlim

/-- Draft: a single rational remainder at the largest argument bounds all
nonnegative smaller arguments. -/
theorem bessel_rational_remainder_mono {z w : ℚ} (hz : 0 ≤ z) (hzw : z ≤ w) (M : ℕ) :
    besselRationalRemainder z M ≤ besselRationalRemainder w M := by
  unfold besselRationalRemainder
  apply div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzw _) (by norm_num)

/-- Draft: the geometric-remainder hypothesis eventually holds at any
fixed rational argument. -/
theorem bessel_geometric_condition_eventually (z : ℚ) :
    ∀ᶠ M : ℕ in atTop, 2*z ≤ ((M : ℚ)+1)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2*z)
  filter_upwards [eventually_ge_atTop N] with M hMN
  have hcast : (N : ℚ) ≤ M := by exact_mod_cast hMN
  have hnonneg : (0 : ℚ) ≤ M := by positivity
  nlinarith [sq_nonneg (M : ℚ)]

run_cmd do
  for declaration in #[``bessel_rational_remainder_tendsto_zero, ``bessel_rational_remainder_mono, ``bessel_geometric_condition_eventually] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
