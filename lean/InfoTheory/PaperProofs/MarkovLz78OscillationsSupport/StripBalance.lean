import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Holomorphic limit of balance iterations

A uniform contraction on a closed ball gives uniform geometric convergence.
Continuity on the closed strip and holomorphy on its interior then pass to the
fixed point once established for the iterates.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A uniform bound on the first displacement controls the fixed-point
iteration uniformly across the parameter domain. -/
theorem exists_holomorphic_fixedPoint_of_iterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {X : Set E} (hX : IsClosed X) (x₀ : X)
    {S U : Set ℂ} (hUS : U ⊆ S) (hU : IsOpen U)
    (Φ : ℂ → X → X) (K : NNReal) (hΦ : ∀ z, ContractingWith K (Φ z))
    (B : ℝ) (hB : ∀ z ∈ S, dist x₀ (Φ z x₀) ≤ B)
    (hcont : ∀ n : ℕ, ContinuousOn (fun z => (((Φ z)^[n] x₀ : X) : E)) S)
    (hhol : ∀ n : ℕ, DifferentiableOn ℂ (fun z => (((Φ z)^[n] x₀ : X) : E)) U) :
    ∃ q : ℂ → X, (∀ z, Φ z (q z) = q z) ∧
      ContinuousOn (fun z => (q z : E)) S ∧ DifferentiableOn ℂ (fun z => (q z : E)) U := by
  have : CompleteSpace X := hX.isComplete.completeSpace_coe
  have : Nonempty X := ⟨x₀⟩
  let q (z : ℂ) : X := ContractingWith.fixedPoint (Φ z) (hΦ z)
  have hk : (K : ℝ) < 1 := by exact_mod_cast (hΦ 0).1
  have ht : Tendsto (fun n : ℕ => B * (K : ℝ) ^ n / (1 - (K : ℝ))) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hk
    simpa using (hp.const_mul B).div_const (1 - (K : ℝ))
  have hconv : TendstoUniformlyOn (fun n z => (((Φ z)^[n] x₀ : X) : E))
      (fun z => (q z : E)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn z hz
    rw [dist_comm]
    change dist ((Φ z)^[n] x₀) (q z) < ε
    refine ((hΦ z).apriori_dist_iterate_fixedPoint_le x₀ n).trans_lt ?_
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB z hz) (pow_nonneg K.coe_nonneg n)) (sub_nonneg.mpr hk.le)).trans_lt hn
  exact ⟨q, fun z => (hΦ z).fixedPoint_isFixedPt,
    hconv.continuousOn (Frequently.of_forall hcont),
    (hconv.mono hUS).tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hhol) hU⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
