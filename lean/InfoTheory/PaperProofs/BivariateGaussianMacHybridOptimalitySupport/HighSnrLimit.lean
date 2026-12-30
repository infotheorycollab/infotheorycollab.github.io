import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra
import Mathlib.Analysis.Convex.Continuous

/-! The two interior limits and the boundary step for the high-SNR result. -/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem continuousAt_highSnrValue {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    ContinuousAt (Φ ρ) p := by
  have hp' : 1 + 2 * p ≠ 0 := by positivity
  have hp'' : 2 * (1 + ρ) * (1 + 2 * p) ≠ 0 :=
    mul_ne_zero (by positivity) hp'
  unfold Φ
  fun_prop

theorem highSnr_of_hybrid_mixtures {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {D : ℝ → ℝ} (hConvex : ConvexOn ℝ (Ioi 0) D)
    (hLower : ∀ p, hybridThreshold ρ ≤ p → Φ ρ p ≤ D p)
    (hMixture : ∀ p q, hybridThreshold ρ < q → q < p →
      ∀ weight ε : ℝ, 0 < weight → weight < 1 → 0 < ε →
        D p ≤ (1 - weight) * Φ ρ q + weight + ε) :
    ∀ p, hybridThreshold ρ ≤ p → D p = Φ ρ p := by
  let threshold := hybridThreshold ρ
  have hThreshold : 0 < threshold := hybridThreshold_pos hρ hρ₁
  have hΦ (p : ℝ) (hp : 0 < p) : ContinuousAt (Φ ρ) p := continuousAt_highSnrValue hρ hp
  have hInterior (p : ℝ) (hp : threshold < p) : D p = Φ ρ p := by
    apply le_antisymm _ (hLower p hp.le)
    have hUpper (q : ℝ) (ht : threshold < q) (hqp : q < p) : D p ≤ Φ ρ q := by
      have hElimEpsilon (weight : ℝ) (hWeight : weight ∈ Ioo 0 1) : D p ≤ (1 - weight) * Φ ρ q + weight := by
        by_contra! hBad
        let ε := (D p - ((1 - weight) * Φ ρ q + weight)) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        have h := hMixture p q ht hqp weight ε hWeight.1 hWeight.2 hε
        dsimp [ε] at h
        linarith
      have hLimit : Tendsto (fun weight : ℝ => (1 - weight) * Φ ρ q + weight)
          (𝓝[>] (0 : ℝ)) (𝓝 (Φ ρ q)) := by
        have hCont : ContinuousAt (fun weight : ℝ => (1 - weight) * Φ ρ q + weight) 0 := by fun_prop
        have hWithin := hCont.continuousWithinAt (s := Ioi 0)
        change Tendsto (fun weight : ℝ => (1 - weight) * Φ ρ q + weight)
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (0 : ℝ)) * Φ ρ q + 0)) at hWithin
        simpa only [sub_zero, one_mul, add_zero] using hWithin
      apply ge_of_tendsto hLimit
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with weight hWeight hWeightOne
      exact hElimEpsilon weight ⟨hWeight, hWeightOne⟩
    apply ge_of_tendsto ((hΦ p (hThreshold.trans hp)).continuousWithinAt (s := Iio p))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with q hqp ht
    exact hUpper q ht hqp
  intro p hp
  rcases eq_or_lt_of_le hp with heq | hlt
  · subst p
    have hOpen := hConvex.continuousOn isOpen_Ioi
    have hAt : ContinuousAt D threshold :=
      (hOpen threshold hThreshold).continuousAt (Ioi_mem_nhds hThreshold)
    apply tendsto_nhds_unique_of_eventuallyEq (hAt.continuousWithinAt (s := Ioi threshold))
      ((hΦ threshold hThreshold).continuousWithinAt (s := Ioi threshold))
    filter_upwards [self_mem_nhdsWithin (s := Ioi threshold) (a := threshold)] with q hq
    exact hInterior q hq
  · exact hInterior p hlt

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
