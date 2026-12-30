import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FiniteCosineErrorConvergence
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiWidthConvergence

/-! Arbitrarily fine rational point enclosures. -/
open Filter Polynomial Set
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem point_enclosure_error_arbitrarily_small (p : ℚ[X]) (l u r : ℚ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ n k : ℕ, 1 ≤ k ∧
      ((computableFrequencyError p l u r (finiteCosineSampleError p l u r N n) N +
        |computableFrequencyApprox p l u r N n| * (piUpperRational k-piLowerRational k) : ℚ) : ℝ) < ε := by
  let K : ℝ := ((derivativeCoefficientMajorant p u + polynomialCoefficientMajorant p u*|r| : ℚ) : ℝ)
  let D : ℝ := ((u-l : ℚ) : ℝ)
  have hgrid : Tendsto (fun N : ℕ => K*D^2/(N : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K*D^2)
    simpa [div_eq_mul_inv] using h
  have hN : ∃ N : ℕ, 0 < N ∧ K*D^2/(N : ℝ) < ε/3 := by
    have he : ∀ᶠ N : ℕ in atTop, K*D^2/(N : ℝ) < ε/3 :=
      hgrid.eventually (Iio_mem_nhds (by linarith))
    have hp : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
    exact (he.and hp).exists.imp fun N h => ⟨h.2, h.1⟩
  obtain ⟨N,hN,hNg⟩ := hN
  have hcos : Tendsto (fun n : ℕ => D*(finiteCosineSampleError p l u r N n : ℝ)) atTop (𝓝 0) := by
    simpa using (finiteCosineSampleError_tendsto_zero p l u r N).const_mul D
  have hn : ∃ n : ℕ, D*(finiteCosineSampleError p l u r N n : ℝ) < ε/3 :=
    (hcos.eventually (Iio_mem_nhds (by linarith))).exists
  obtain ⟨n,hn⟩ := hn
  let A : ℝ := ((|computableFrequencyApprox p l u r N n| : ℚ) : ℝ)
  have hpi : Tendsto (fun k : ℕ => A*((piUpperRational k-piLowerRational k : ℚ) : ℝ)) atTop (𝓝 0) := by
    simpa using pi_rational_width_tendsto_zero.const_mul A
  have hk : ∃ k : ℕ, 1 ≤ k ∧ A*((piUpperRational k-piLowerRational k : ℚ) : ℝ) < ε/3 := by
    have he := hpi.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε/3))
    have hp : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
    exact (he.and hp).exists.imp fun k h => ⟨h.2,h.1⟩
  obtain ⟨k,hk,hkp⟩ := hk
  refine ⟨N,hN,n,k,hk,?_⟩
  simp only [computableFrequencyError, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  change K*D^2/(N : ℝ)+D*(finiteCosineSampleError p l u r N n : ℝ)+
    A*((piUpperRational k-piLowerRational k : ℚ) : ℝ) < ε
  linarith

run_cmd do
  for declaration in #[``point_enclosure_error_arbitrarily_small] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
