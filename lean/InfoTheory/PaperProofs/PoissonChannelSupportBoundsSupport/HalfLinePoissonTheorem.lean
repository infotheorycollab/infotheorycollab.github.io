import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineContact
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineKKTModel
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineRootCoordinate

/-! The Poisson convergence assertions of the Gaussian half-line edge limit. -/

open scoped Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Along every sequence whose root width tends to infinity, the normalized
Poisson optimizer converges to the unique half-line measure in both inward
coordinates, including convergence of the normalized endpoint weight. -/
theorem theorem4_poisson_edge_convergence {μ : Measure ℝ} (hμ : HalfLineGaussianKKT μ)
    {lam₀ A : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hSroot : Tendsto (fun n => 2 * (Real.sqrt (A n + lam₀ n) - Real.sqrt (lam₀ n))) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)) :
    (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ x, f x ∂peakMeasure (opt n)) atTop (𝓝 (∫ x, f x ∂μ)) ∧
      Tendsto (fun n => ∫ x, f x ∂rootPeakMeasure (opt n)) atTop (𝓝 (∫ x, f x ∂μ))) ∧
    Tendsto (fun n => (peakMeasure (opt n)).real ({0} : Set ℝ)) atTop (𝓝 (μ.real {0})) ∧
    (∀ i : (n : ℕ) → Fin (opt n).k, (∀ n, (opt n).pts (i n) = A n) →
      Tendsto (fun n => Real.exp (dtpcCapNats (lam₀ n) (A n) (A n)) * (opt n).w.pmf (i n))
        atTop (𝓝 (μ.real {0}))) := by
  have hS := peak_scale_tendsto_of_root_width hlam hA hSroot
  obtain ⟨sol, _, _, hFneg, hconv, _⟩ := theorem4_edge_limit_complete.1 hlam hA hS opt
  have heq : sol.μ = μ := halfLineGaussianKKT_unique sol.satisfies_halfLineGaussianKKT hμ
  have hendpoint : Tendsto (fun n => (peakMeasure (opt n)).real ({0} : Set ℝ)) atTop
      (𝓝 (μ.real {0})) := by
    rw [← heq]
    exact theorem4_poisson_endpoint_mass hlam hA hSroot opt sol hFneg hconv
  refine ⟨?_, hendpoint, ?_⟩
  · intro f hf hcompact
    rw [← heq]
    exact ⟨peakMeasure_tendsto_compact_test hlam hA hS opt hconv hf hcompact,
      rootPeakMeasure_tendsto_compact_test hlam hA hS opt hconv hf hcompact⟩
  · intro i hi
    exact hendpoint.congr fun n =>
      peakMeasure_endpoint_weight (hlam n) (hA n) (opt n) (i n) (hi n)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
