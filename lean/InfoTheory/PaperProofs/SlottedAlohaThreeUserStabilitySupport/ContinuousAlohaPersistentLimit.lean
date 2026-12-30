import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPersistentTightness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaPhysicalTickIterate
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaOrderedTightLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltConvergence
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Mathlib.Data.Pi.Interval
import Lean.Util.CollectAxioms

/-! Construction of the physical stationary law under strict persistent slack. -/

open MeasureTheory Filter Finset Set ProbabilityTheory unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem ct_physical_tick_tight {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (hload : ∀ i, (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set (AlohaCTState m), S.Finite ∧
      ∀ n, (alohaCTPhysicalTickIterate rates p n).toMeasure Sᶜ ≤ ε := by
  intro ε hε
  by_cases hεtop : ε = ∞
  · exact ⟨∅, Set.finite_empty, fun _ => by rw [hεtop]; exact le_top⟩
  have hεreal := ENNReal.toReal_pos hε.ne' hεtop
  choose r B hr hB hTail using fun i => aloha_ct_persistent_tick_coordinate_tail rates p i (hload i)
  have hGeom (i : Fin m) : Tendsto (fun k : ℕ => B i / r i ^ k) atTop (𝓝 0) := by
    have hInv : 0 ≤ (r i)⁻¹ := inv_nonneg.mpr ((zero_lt_one.trans (hr i)).le)
    have hInv' : (r i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hr i)
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hInv hInv').const_mul (B i)
    simpa only [inv_pow, ← div_eq_mul_inv, mul_zero] using h
  have hSum : Tendsto (fun k : ℕ => ∑ i, B i / r i ^ k) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hGeom i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hSum.eventually (Iio_mem_nhds hεreal))
  let S := Set.Iic (fun _ : Fin m => k)
  have he : Sᶜ = ⋃ i : Fin m, {q : AlohaCTState m | k < q i} := by
    ext q
    simp [S, Pi.le_def, not_le]
  refine ⟨S, Set.finite_Iic _, fun n => ?_⟩
  let P := (alohaCTPhysicalTickIterate rates p n).toMeasure
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) hεtop).mp
  change P.real Sᶜ ≤ ε.toReal
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (hk k le_rfl).le)
  let T := {q : AlohaCTState m | k < q i}
  rw [← integral_indicator_one (μ := P) (show MeasurableSet T from .of_discrete)]
  exact (aloha_ct_physical_tick_iterate_test rates p n (T.indicator (fun _ => 1)) (B := 1) (fun q => by
    by_cases hq : q ∈ T <;> simp [Set.indicator, hq])).le.trans (hTail i k n)

private theorem ct_pmf_bounded_expectation_limit {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : ℕ → PMF X) (π : PMF X)
    (hPoint : ∀ x, Tendsto (fun n => (P n x).toReal) atTop (𝓝 (π x).toReal))
    (f : X → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => ∫ x, f x ∂(P n).toMeasure) atTop (𝓝 (∫ x, f x ∂π.toMeasure)) := by
  have hInt (P : PMF X) : Integrable f P.toMeasure := Integrable.of_bound AEStronglyMeasurable.of_discrete B
    (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hf q)
  have hDist := aloha_pmf_total_variation_of_pointwise P π hPoint
  have hAbs (n : ℕ) : |(∫ x, f x ∂(P n).toMeasure) - ∫ x, f x ∂π.toMeasure| ≤
      B * ∑' x, |(P n x).toReal - (π x).toReal| := by
    rw [PMF.integral_eq_tsum _ _ (hInt _), PMF.integral_eq_tsum _ _ (hInt _)]
    simp only [smul_eq_mul]
    have hs (ν : PMF X) : Summable (fun x => (ν x).toReal * f x) := by
      refine ((ENNReal.summable_toReal ν.tsum_coe_ne_top).mul_right B).of_norm_bounded fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg
    have hsDiff : Summable (fun x => ((P n x).toReal - (π x).toReal) * f x) := by
      simpa only [sub_mul] using (hs (P n)).sub (hs π)
    rw [← Summable.tsum_sub (hs (P n)) (hs π)]
    simp_rw [← sub_mul]
    calc
      _ ≤ ∑' x, ‖((P n x).toReal - (π x).toReal) * f x‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsDiff.norm
      _ ≤ ∑' x, B * |(P n x).toReal - (π x).toReal| := by
        refine hsDiff.norm.tsum_le_tsum (fun x => ?_) (((ENNReal.summable_toReal (P n).tsum_coe_ne_top).sub
          (ENNReal.summable_toReal π.tsum_coe_ne_top)).abs.mul_left B)
        rw [Real.norm_eq_abs, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
      _ = _ := tsum_mul_left
  have ht := hDist.const_mul B
  rw [mul_zero, Metric.tendsto_atTop] at ht
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hAbs n).trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hN n hn))

/-- Strict persistent-throughput slack gives an empty-start physical weak
limit with stationary generator flux. -/
theorem aloha_ct_persistent_stationary_limit {m : ℕ} (rates : Fin m → ℝ≥0) (p : Fin m → I)
    (hload : ∀ i, (rates i : ℝ) < alohaThroughput (fun j => (p j : ℝ)) i) :
    ∃ π : ProbabilityMeasure (AlohaCTState m),
      Tendsto (alohaCTEmptyLaw rates 0 p) atTop (𝓝 π) ∧
      AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath 0 p) := by
  let P := alohaCTPhysicalTickIterate rates p
  let K := alohaCTPhysicalTickLaw rates 0 p
  obtain ⟨ν, hPoint⟩ := aloha_ct_ordered_tight_pmf_limit P
    (aloha_ct_physical_tick_order rates p) (ct_physical_tick_tight rates p hload)
  let π : ProbabilityMeasure (AlohaCTState m) := ⟨ν.toMeasure, inferInstance⟩
  have hInv : ν.bind K = ν := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((ν.bind K).apply_ne_top y) (ν.apply_ne_top y)).mp
    exact tendsto_nhds_unique
      (aloha_pmf_bind_tendsto_pointwise P ν (fun _ => K) K hPoint (fun _ _ => tendsto_const_nhds) y)
      ((hPoint y).comp (tendsto_add_atTop_nat 1))
  refine ⟨π, ?_, (aloha_ct_physical_tick_invariant_iff rates 0 p π).mp ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hB (q : AlohaCTState m) : |f q| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm q
    have hTick := (ct_pmf_bounded_expectation_limit P ν hPoint f hB).congr
      (fun n => aloha_ct_physical_tick_iterate_test rates p n f hB)
    have hR : 0 < (alohaCTClockRate rates : ℝ) := by unfold alohaCTClockRate; positivity
    have hBound (n : ℕ) : |(harrisMarkStep (fun z => (alohaCTMarkLaw rates 0 p z).toReal)
        alohaCTUpdate)^[n] f 0| ≤ ‖f‖ := aloha_ct_mark_iterate_abs_bound _ _
      (fun _ => ENNReal.toReal_nonneg) (aloha_ct_mark_weights_sum rates 0 p) f hB n 0
    have h := aloha_ct_poissonize_bounded_limit _ hR _ hBound hTick
    simpa only [alohaCTEmptyLaw, ProbabilityMeasure.coe_mk, aloha_ct_law_integral_poisson_marks rates 0 p _ 0 f hB,
      harrisPoissonWeight, NNReal.coe_mul, π] using h
  · simpa only [π, ProbabilityMeasure.coe_mk, PMF.toMeasure_toPMF] using hInv

open Lean Elab Command in
run_cmd do
  let n := ``aloha_ct_persistent_stationary_limit
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
