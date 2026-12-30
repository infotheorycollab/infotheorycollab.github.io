import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalTickIterate
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltConvergence
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Lean.Util.CollectAxioms

/-! Physical queue balance from the actual empty-start weak limit. -/

open MeasureTheory Filter Finset Set unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_limit_lower_cdf {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (S : Set (AlohaCTState m)) (hS : IsLowerSet S) :
    Tendsto (fun n => (alohaCTPhysicalTickIterate rates p n).toMeasure.real S) atTop
      (𝓝 ((π : Measure (AlohaCTState m)).real S)) := by
  let P := alohaCTPhysicalTickIterate rates p
  let a := fun n => (P n).toMeasure.real S
  let G := S.indicator (fun _ => (1 : ℝ))
  let w := fun z => (alohaCTMarkLaw rates 0 p z).toReal
  let K := harrisMarkStep w alohaCTUpdate
  let R := (alohaCTClockRate rates : ℝ)
  have hR : 0 < R := by unfold R alohaCTClockRate; positivity
  have hG (q : AlohaCTState m) : |G q| ≤ 1 := by
    by_cases hq : q ∈ S <;> simp [G, hq]
  have hₐ : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf
    (aloha_ct_physical_tick_order rates p S hS) ⟨0, by rintro _ ⟨n, rfl⟩; exact measureReal_nonneg⟩
  have hStep (n : ℕ) : a n = K^[n] G 0 := by
    unfold a
    rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
    exact aloha_ct_physical_tick_iterate_test rates p n G hG
  have hV : Tendsto (fun n => K^[n] G 0) atTop (𝓝 (⨅ n, a n)) := by
    exact hₐ.congr hStep
  have hB (n : ℕ) : |K^[n] G 0| ≤ 1 := aloha_ct_mark_iterate_abs_bound w alohaCTUpdate
    (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates 0 p) G hG n 0
  have hPois := aloha_ct_poissonize_bounded_limit R hR _ hB hV
  have hT : Tendsto (fun t => ∫ q, G q ∂(alohaCTLaw rates 0 p t 0).toMeasure) atTop
      (𝓝 (⨅ n, a n)) := by
    simp_rw [aloha_ct_law_integral_poisson_marks rates 0 p _ 0 G hG]
    exact hPois
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete G 1 (fun q => by
    simpa only [Real.norm_eq_abs] using hG q)
  have hW : Tendsto (fun t => ∫ q, G q ∂(alohaCTLaw rates 0 p t 0).toMeasure) atTop
      (𝓝 (∫ q, G q ∂(π : Measure (AlohaCTState m)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hEq := tendsto_nhds_unique hT hW
  change Tendsto a atTop (𝓝 ((π : Measure (AlohaCTState m)).real S))
  rw [← integral_indicator_one (show MeasurableSet S from .of_discrete)]
  change Tendsto a atTop (𝓝 (∫ q, G q ∂(π : Measure (AlohaCTState m))))
  rw [← hEq]
  exact hₐ

private theorem ct_limit_singleton_identity {m : ℕ} (μ : Measure (AlohaCTState m)) [IsFiniteMeasure μ]
    (q : AlohaCTState m) : μ.real {q} = μ.real (Iic q) - μ.real (Iio q) := by
  have hEq : Iic q \ Iio q = {q} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, mem_singleton_iff]
    exact ⟨fun h => eq_of_le_of_not_lt h.1 h.2, fun h => h ▸ ⟨le_rfl, lt_irrefl _⟩⟩
  have hSub : Iio q ⊆ Iic q := fun _ h => le_of_lt (Set.mem_Iio.mp h)
  rw [← hEq, measureReal_sdiff hSub .of_discrete]

/-- The empty-start physical tick singleton probabilities converge to
the actual continuous-time weak limit. -/
theorem aloha_ct_physical_tick_limit_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π))
    (q : AlohaCTState m) :
    Tendsto (fun n => (alohaCTPhysicalTickIterate rates p n q).toReal) atTop
      (𝓝 (((π : Measure (AlohaCTState m)).toPMF q).toReal)) := by
  have hIic := ct_limit_lower_cdf rates p π hWeak (Iic q) (fun _ _ hxy hy => hxy.trans hy)
  have hIio := ct_limit_lower_cdf rates p π hWeak (Iio q) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)
  have h := hIic.sub hIio
  simp only [← ct_limit_singleton_identity _ q] at h
  simpa only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.toPMF_apply] using h

/-- Weak convergence of the actual physical law from empty implies
stationary balance for its generator. -/
theorem aloha_ct_physical_flux_of_weak_limit {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (π : ProbabilityMeasure (AlohaCTState m)) (hWeak : Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π)) :
    AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p) := by
  let P := alohaCTPhysicalTickIterate rates p
  let ν := (π : Measure (AlohaCTState m)).toPMF
  let K := alohaCTPhysicalTickLaw rates 0 p
  have hPoint := aloha_ct_physical_tick_limit_of_weak_limit rates p π hWeak
  apply (aloha_ct_physical_tick_invariant_iff rates 0 p π).mp
  change ν.bind K = ν
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((ν.bind K).apply_ne_top y) (ν.apply_ne_top y)).mp
  exact tendsto_nhds_unique
    (aloha_pmf_bind_tendsto_pointwise P ν (fun _ => K) K hPoint (fun _ _ => tendsto_const_nhds) y)
    ((hPoint y).comp (tendsto_add_atTop_nat 1))

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_physical_tick_limit_of_weak_limit, ``aloha_ct_physical_flux_of_weak_limit] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
