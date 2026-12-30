import Mathlib.InformationTheory.Coding.PrefixFree
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ClippedFano
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ContraPolymatroid
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.EntropyHelpers
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.AllReduceConverse
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.RingAllToAll
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.AnisotropicGain
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusNetwork
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusDimensionOrder
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusAllReduceConverse
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.TorusAllReduceAchieve
import InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacitySupport.ConcurrentCapacity

/-!
# Exact Concurrent Collective Capacity on Torus Interconnects

Guarded entry module for `paper/torus-compute-rack-collective-capacity/main.tex`
(complete §1.6 closure of every numbered analytical result with zero `CitedInputs`
and zero non-standard axioms):

- **Proposition 1 (`prop:quasimetric`, necessity):**
  `quasimetric_flow_lb`, `quasimetric_necessity`
- **Lemma 1 (`lem:clipped-fano`):**
  `clippedFano_continuousOn`, `clippedFano_contDiffOn`, `clippedFano_monotoneOn`,
  `clippedFano_concaveOn`, `clippedFano_zero`, `clippedFano_eq_fanoDelta`,
  `fanoDelta_le_clippedFano`, `clippedFano_le_log2`, `clippedFano_le_one_add`
- **Lemma 2 (`lem:rect`):**
  `InteractiveAllReduceProtocol.fullTranscript_eq_iff_rectSlice`,
  `InteractiveAllReduceProtocol.rect_cond_indep_entropy`,
  `InteractiveAllReduceProtocol.rect_residual_uncertainty_lb`
- **Theorem 1 (`thm:allreduce`):**
  `InteractiveAllReduceProtocol.allreduce_per_r_converse`,
  `InteractiveAllReduceProtocol.allreduce_entropy_converse`,
  `InteractiveAllReduceProtocol.allreduce_stepBitCode_converse`,
  `InteractiveAllReduceProtocol.allreduce_fixed_budget_converse`,
  `InteractiveAllReduceProtocol.allreduce_prefix_free_converse`,
  `InteractiveAllReduceProtocol.allreduce_prefix_free_extended`
- **Lemma 3 (`lem:edmonds`):**
  `greedyVertex_mem_contraPolymatroid`, `greedyVertex_minimizes`,
  `contraPolymatroid_eq_convexHull_add_nonneg`, `contraPolymatroid_minkowski_sum`,
  `gSubtorus_isSupermodularRank`, `greedyVertex_gSubtorus`
- **Theorem 2 (`thm:3dpar`):**
  `torus_3dpar_capacity_region_case1`, `torus_3dpar_capacity_region_case2`
- **Corollary 1 (`cor:aniso`):**
  `anisoFiniteRegionN_iff_concurrentFeasible`, `aniso_standalone_endpoints`,
  `anisoFiniteRegionN_subset_unitSquare`, `aniso_facet_eval`,
  `aniso_finite_kappa_tendsto`, `aniso_finite_kappa_not_mem_tendsto`,
  `aniso_finite_n_coeff_tendsto_mem`, `aniso_finite_n_coeff_tendsto_not_mem`,
  `anisoFiniteMaxGainN_attained`,
  `aniso_finite_n_max_gain_tendsto`, `aniso_finite_n_maximizers_tendsto`,
  `aniso_finite_max_gain_tendsto`, `aniso_finite_maximizers_tendsto`,
  `aniso_opt_mem_region`, `aniso_unique_maximizer`,
  `aniso_intermediate_strict_slack`, `aniso_gain_tendsto_as_m_infty`
- **Lemma 4 (`lem:1d-ring`):**
  `ring_allToAll_converse`, `ring_allToAll_achievable`, `ringThetaFlowFn_translation`,
  `ring_symmetric_collapse`
- **Theorem 3 (`thm:asym`):**
  `torus_allToAll_axis_converse`, `torus_allreduce_converse`,
  `torus_allreduce_achievable`, `torus_asym_capacity_region`
-/

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity.InteractiveAllReduceProtocol

open InfoTheory MeasureTheory

/-- Theorem 1 for nonempty prefix codes, with the expectation in the extended
nonnegative reals. No finite first moment of the code lengths is assumed. -/
theorem allreduce_prefix_free_extended {N : ℕ} {G R : Type*} [Group G] [Fintype G]
    (P : InteractiveAllReduceProtocol N G R)
    [MeasurableSpace R] (μ : Measure R) [IsProbabilityMeasure μ]
    (hN : 2 ≤ N) (hG : 2 ≤ Fintype.card G)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hmeas_err : ∀ v : Fin N, AEMeasurable (fun r => P.errProbAt v r) μ)
    (herr : ∀ v : Fin N, P.errProb μ v ≤ ε)
    (code : (t : Fin P.T) → P.Msg t → List Bool)
    (hinj : ∀ t, Function.Injective (code t))
    (hprefix : ∀ t, InformationTheory.IsPrefixFree (Set.range (code t)))
    (hnil : ∀ t, [] ∉ Set.range (code t))
    (hmeas_len : ∀ t, AEMeasurable (P.expectedLenAt t (code t)) μ) :
    ENNReal.ofReal (2 * ((N : ℝ) - 1) * log2 (Fintype.card G : ℝ) -
      2 * (N : ℝ) * clippedFano (Fintype.card G) ε) ≤
      ∑ t, ∫⁻ r, ENNReal.ofReal (P.expectedLenAt t (code t) r) ∂μ := by
  let f := fun t => P.expectedLenAt t (code t)
  have hnn : ∀ t r, 0 ≤ f t r := by
    intro t r
    letI : Nonempty G := ⟨1⟩
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ((ProbDist.uniform : ProbDist (Fin N → G)).nonneg x) (Nat.cast_nonneg _)
  have hae : ∀ t, 0 ≤ᵐ[μ] f t := fun t => Filter.Eventually.of_forall (hnn t)
  by_cases h : ∀ t, Integrable (f t) μ
  · have lb := P.allreduce_prefix_free_converse μ hN hG hε0 hε1 hmeas_err herr code hinj
      (fun t => (hprefix t).isUniquelyDecodable (hnil t)) h
    refine (ENNReal.ofReal_le_ofReal lb).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun t => ∫ r, f t r ∂μ)
      (fun t _ => integral_nonneg (hnn t))]
    exact le_of_eq (Finset.sum_congr rfl fun t _ =>
      ofReal_integral_eq_lintegral_ofReal (h t) (hae t))
  · obtain ⟨t, ht⟩ := not_forall.mp h
    have heq : (∫⁻ r, ENNReal.ofReal (f t r) ∂μ) = ⊤ := by
      by_contra hne
      exact ht ((lintegral_ofReal_ne_top_iff_integrable
        (hmeas_len t).aestronglyMeasurable (hae t)).mp hne)
    exact le_trans (le_top.trans (le_of_eq heq.symm))
      (Finset.single_le_sum (f := fun i => ∫⁻ r, ENNReal.ofReal (f i r) ∂μ)
        (fun _ _ => bot_le) (Finset.mem_univ t))

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity.InteractiveAllReduceProtocol

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

/-- Translating the endpoints and link together preserves the commodity flow
used in the construction of Lemma 4, including ties and zero demand. -/
theorem ringThetaFlowFn_translation {m : ℕ} [NeZero m] (D : ℝ) (θ : ℕ → ℝ)
    (s t u v a : ZMod m) :
    ringThetaFlowFn m D θ (a + s) (a + t) (a + u, a + v) = ringThetaFlowFn m D θ s t (u, v) := by
  simp only [ringThetaFlowFn, add_sub_add_left_eq_sub, add_left_cancel_iff]
  simp [add_assoc, add_sub_assoc]

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

open Lean InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity in
run_cmd do
  for result in [
      -- Proposition 1 (prop:quasimetric, necessity)
      ``quasimetric_flow_lb,
      ``quasimetric_necessity,
      -- Lemma 1 (lem:clipped-fano)
      ``clippedFano_continuousOn,
      ``clippedFano_contDiffOn,
      ``clippedFano_monotoneOn,
      ``clippedFano_concaveOn,
      ``clippedFano_zero,
      ``clippedFano_eq_fanoDelta,
      ``fanoDelta_le_clippedFano,
      ``clippedFano_le_log2,
      ``clippedFano_le_one_add,
      -- Lemma 2 (lem:rect)
      ``InteractiveAllReduceProtocol.fullTranscript_eq_iff_rectSlice,
      ``InteractiveAllReduceProtocol.rect_cond_indep_entropy,
      ``InteractiveAllReduceProtocol.rect_residual_uncertainty_lb,
      -- Theorem 1 (thm:allreduce)
      ``InteractiveAllReduceProtocol.allreduce_per_r_converse,
      ``InteractiveAllReduceProtocol.allreduce_entropy_converse,
      ``InteractiveAllReduceProtocol.allreduce_stepBitCode_converse,
      ``InteractiveAllReduceProtocol.allreduce_fixed_budget_converse,
      ``InteractiveAllReduceProtocol.allreduce_prefix_free_converse,
      ``InteractiveAllReduceProtocol.allreduce_prefix_free_extended,
      -- Lemma 3 (lem:edmonds)
      ``greedyVertex_mem_contraPolymatroid,
      ``greedyVertex_minimizes,
      ``contraPolymatroid_eq_convexHull_add_nonneg,
      ``contraPolymatroid_minkowski_sum,
      ``gSubtorus_isSupermodularRank,
      ``greedyVertex_gSubtorus,
      -- Theorem 2 (thm:3dpar)
      ``torus_3dpar_capacity_region_case1,
      ``torus_3dpar_capacity_region_case2,
      -- Corollary 1 (cor:aniso)
      ``anisoFiniteRegionN_iff_concurrentFeasible,
      ``aniso_standalone_endpoints,
      ``anisoFiniteRegionN_subset_unitSquare,
      ``aniso_finite_kappa_tendsto,
      ``aniso_finite_kappa_not_mem_tendsto,
      ``aniso_finite_n_coeff_tendsto_mem,
      ``aniso_finite_n_coeff_tendsto_not_mem,
      ``anisoFiniteMaxGainN_attained,
      ``aniso_finite_n_max_gain_tendsto,
      ``aniso_finite_n_maximizers_tendsto,
      ``aniso_finite_max_gain_tendsto,
      ``aniso_finite_maximizers_tendsto,
      ``aniso_facet_eval,
      ``aniso_opt_mem_region,
      ``aniso_unique_maximizer,
      ``aniso_intermediate_strict_slack,
      ``aniso_gain_tendsto_as_m_infty,
      -- Lemma 4 (lem:1d-ring) & Remark 3
      ``ring_allToAll_converse,
      ``ring_allToAll_achievable,
      ``ring_symmetric_collapse,
      ``ringThetaFlowFn_translation,
      -- Theorem 3 (thm:asym) & supporting torus converse/achievability
      ``torus_allToAll_axis_converse,
      ``torus_contraction_finite_lb,
      ``torus_allreduce_converse,
      ``torus_allreduce_achievable,
      ``torus_asym_capacity_region] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
