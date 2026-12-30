import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BesselRemainderConvergence

/-! Uniform rational Bessel remainder on a fixed nonnegative argument interval. -/
open Filter Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem uniform_bessel_rational_remainder {Z : ℚ} (hZ : 0 ≤ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ z : ℚ, 0 ≤ z → z ≤ Z →
      2*z ≤ ((M : ℚ)+1)^2 ∧ (besselRationalRemainder z M : ℝ) < ε := by
  have hlim := bessel_rational_remainder_tendsto_zero hZ
  have herr : ∀ᶠ M : ℕ in atTop, (besselRationalRemainder Z M : ℝ) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  have hgeom := bessel_geometric_condition_eventually Z
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (herr.and hgeom)
  refine ⟨M₀, ?_⟩
  intro M hM z hz hzZ
  obtain ⟨hbound, hcond⟩ := hM₀ M hM
  have hm : (besselRationalRemainder z M : ℝ) ≤ (besselRationalRemainder Z M : ℝ) := by
    exact_mod_cast bessel_rational_remainder_mono hz hzZ M
  exact ⟨by linarith, hm.trans_lt hbound⟩

run_cmd do
  for declaration in #[``uniform_bessel_rational_remainder] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
