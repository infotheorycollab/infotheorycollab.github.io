import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PointUpperAccuracy
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteCosineErrorConvergence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiWidthConvergence
import Mathlib.Order.Filter.Finite

/-! Uniformly small sample errors up to the explicit frequency-grid remainder. -/
open Filter Polynomial Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_point_error_uniform (l u : ℚ) (a : List ℚ) (N : ℕ) (r : ℕ → ℚ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n k : ℕ, 1 ≤ k ∧ ∀ i ∈ Finset.range N,
      (executablePointError l u (r i) a N n k : ℝ) <
        (((derivativeCoefficientMajorant (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) u +
          polynomialCoefficientMajorant (executableSpectrumPolynomial l u (rationalPolynomialOfList a)) u*|r i|)*
            (u-l)^2/N : ℚ) : ℝ)+ε := by
  let p := executableSpectrumPolynomial l u (rationalPolynomialOfList a)
  let D : ℝ := ((u-l : ℚ) : ℝ)
  have hn : ∃ n : ℕ, ∀ i ∈ Finset.range N,
      D*(finiteCosineSampleError p l u (r i) N n : ℝ) < ε/2 := by
    have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range N,
        D*(finiteCosineSampleError p l u (r i) N n : ℝ) < ε/2 := by
      apply (eventually_all_finset (Finset.range N)).2
      intro i hi
      have ht := (finiteCosineSampleError_tendsto_zero p l u (r i) N).const_mul D
      have ht' : Tendsto (fun n : ℕ => D*(finiteCosineSampleError p l u (r i) N n : ℝ)) atTop (𝓝 0) := by simpa using ht
      exact ht'.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/2))
    exact h.exists
  obtain ⟨n, hn⟩ := hn
  let A (i : ℕ) : ℝ := ((|computableFrequencyApprox p l u (r i) N n| : ℚ) : ℝ)
  have hk : ∃ k : ℕ, 1 ≤ k ∧ ∀ i ∈ Finset.range N,
      A i*((piUpperRational k-piLowerRational k : ℚ) : ℝ) < ε/2 := by
    have h : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range N,
        A i*((piUpperRational k-piLowerRational k : ℚ) : ℝ) < ε/2 := by
      apply (eventually_all_finset (Finset.range N)).2
      intro i hi
      have ht := pi_rational_width_tendsto_zero.const_mul (A i)
      have ht' : Tendsto (fun k : ℕ => A i*((piUpperRational k-piLowerRational k : ℚ) : ℝ)) atTop (𝓝 0) := by simpa using ht
      exact ht'.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/2))
    have hk' : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
    exact (h.and hk').exists.imp fun k h => ⟨h.2,h.1⟩
  obtain ⟨k, hk, hpi⟩ := hk
  refine ⟨n,k,hk,?_⟩
  intro i hi
  have hni := hn i hi
  have hki := hpi i hi
  unfold executablePointError computableFrequencyError
  push_cast
  dsimp [p, D, A] at hni hki
  push_cast at hni hki
  linarith

run_cmd do
  for declaration in #[``finite_point_error_uniform] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
