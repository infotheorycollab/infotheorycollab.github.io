import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableBudgetAccuracy
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ExecutableTailConvergence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformSpatialGrid

/-! Draft: simultaneous approximation of both executable budget bounds. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem executable_budgets_precise_after {l u : ℚ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (a : List ℚ) (minimumGrid : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℚ, 0 < R ∧ ∃ N : ℕ, minimumGrid ≤ N ∧ 0 < N ∧ ∃ n k : ℕ, 1 ≤ k ∧
      let g := computableSpectrumInverse l u (rationalPolynomialOfList a)
      (executableBudgetUpper l u R a N n k 0 : ℝ) < (∫ r, |g r|) + ε ∧
      (executableBudgetUpper l u R a N n k 2 : ℝ) < (∫ r, r^2 * |g r|) + ε := by
  have htail0 := (executable_tail_tendsto_zero l u a 0 (Or.inl rfl)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε/6 by linarith))
  have htail2 := (executable_tail_tendsto_zero l u a 2 (Or.inr rfl)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε/6 by linarith))
  have hpos : ∀ᶠ R : ℕ in atTop, 0 < R := eventually_gt_atTop 0
  obtain ⟨R, ⟨⟨ht0, ht2⟩, hR⟩⟩ := ((htail0.and htail2).and hpos).exists
  have hRrat : (0 : ℚ) < R := by exact_mod_cast hR
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hgrid0 := (executable_grid_error_tendsto_zero l u R a 0).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε/12 by linarith))
  have hgrid2 := (executable_grid_error_tendsto_zero l u R a 2).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε/12 by linarith))
  obtain ⟨Nmin, hNmin⟩ := Filter.eventually_atTop.mp (hgrid0.and hgrid2)
  let d : ℝ := ε / (12 * (1 + (R : ℝ) + (R : ℝ)^3))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hNmin', hN, n, k, hk, hp⟩ :=
    spatial_grid_point_errors_small hl hlu hRrat.le a (max minimumGrid Nmin) hd
  have hg := hNmin N ((le_max_right _ _).trans hNmin')
  have hacc := executable_budget_accuracy hl hlu hRrat a hN n k hk hd.le
    (fun i hi => (hp i hi).le)
  refine ⟨R, hRrat, N, (le_max_left _ _).trans hNmin', hN, n, k, hk, ?_⟩
  dsimp only at hacc ⊢
  have hden : 0 < 12*(1+(R : ℝ)+(R : ℝ)^3) := by positivity
  have hdeq : d * (12*(1+(R : ℝ)+(R : ℝ)^3)) = ε := by
    dsimp [d]
    exact div_mul_cancel₀ ε (ne_of_gt hden)
  have hd0 : 4*(R : ℝ)*d < ε/3 := by
    nlinarith [mul_pos hd (show (0 : ℝ) < 1+(R : ℝ)^3 by positivity)]
  have hd2 : 4*(R : ℝ)^3*d < ε/3 := by
    nlinarith [mul_pos hd (show (0 : ℝ) < 1+(R : ℝ) by positivity)]
  push_cast at hacc
  constructor <;> nlinarith [hacc.1, hacc.2, hg.1, hg.2]

run_cmd do
  for declaration in #[``executable_budgets_precise_after] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
