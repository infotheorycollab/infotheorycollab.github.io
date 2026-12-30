import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawOptimality
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Every finite set of output coordinates, the mean, and the conditional
entropy of a general schedule law can be approximated by a finite mixture. -/

noncomputable section

open scoped BigOperators ENNReal
open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

private lemma integrable_pathFlow_series (q : ℝ) (μ : Measure (Continuation 0))
    [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ) (hA : ∀ i j, i < j → 0 ≤ A i j)
    (hs : Summable (fun j => ∑ i ∈ Finset.range j, (flowOfMeasure q μ).pi i j * A i j)) :
    Integrable (fun C : Continuation 0 => ∑' j : ℕ,
      ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * A i j) μ := by
  let f (j : ℕ) (C : Continuation 0) := ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * A i j
  have hnonneg (C : Continuation 0) (j : ℕ) : 0 ≤ f j C :=
    Finset.sum_nonneg (fun i hi => mul_nonneg ((C.pathFlow q).nonneg i j)
      (hA i j (Finset.mem_range.mp hi)))
  have hInt (j : ℕ) : Integrable (f j) μ := integrable_pathFlow_column q μ A j
  change Integrable (fun C => ∑' j, f j C) μ
  refine ⟨(AEMeasurable.tsum (fun j => (hInt j).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    (fun C => tsum_nonneg (hnonneg C)))]
  have heq : (fun C => ENNReal.ofReal (∑' j, f j C)) =ᵐ[μ]
      fun C => ∑' j, ENNReal.ofReal (f j C) := by
    filter_upwards [ae_summable_pathFlow_series q μ A hA hs] with C hC
    exact ENNReal.ofReal_tsum_of_nonneg (hnonneg C) hC
  rw [lintegral_congr_ae heq, lintegral_tsum (fun j => (hInt j).aemeasurable.ennreal_ofReal)]
  have hCol (j : ℕ) :
      (∫⁻ C, ENNReal.ofReal (f j C) ∂μ) =
        ENNReal.ofReal (∑ i ∈ Finset.range j, (flowOfMeasure q μ).pi i j * A i j) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt j)
      (Filter.Eventually.of_forall (fun C => hnonneg C j))]
    exact congrArg ENNReal.ofReal (integral_pathFlow_column q μ A j)
  simp_rw [hCol]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => Finset.sum_nonneg (fun i hi =>
    mul_nonneg ((flowOfMeasure q μ).nonneg i j) (hA i j (Finset.mem_range.mp hi)))) hs]
  exact ENNReal.ofReal_lt_top

private lemma integrable_pathFlow_mean_condEnt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ]
    (hμ : (flowOfMeasure q μ).FiniteMean) :
    Integrable (fun C : Continuation 0 => (C.pathFlow q).mean) μ ∧
      Integrable (fun C : Continuation 0 => (C.pathFlow q).margEnt) μ := by
  constructor
  · let A (i j : ℕ) := (j : ℝ) * edgeWeight q i j
    have hA (i j : ℕ) (hij : i < j) : 0 ≤ A i j :=
      mul_nonneg (Nat.cast_nonneg j) (edgeWeight_pos hq0 hq1 hij).le
    have hcol (F : DAGFlow q) (j : ℕ) :
        (∑ i ∈ Finset.range j, F.pi i j * A i j) = (j : ℝ) * F.outP j := by
      unfold DAGFlow.outP
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by dsimp [A]; ring)
    have hs : Summable (fun j => ∑ i ∈ Finset.range j, (flowOfMeasure q μ).pi i j * A i j) := by
      simpa only [hcol, DAGFlow.FiniteMean] using hμ
    simpa only [hcol, DAGFlow.mean] using integrable_pathFlow_series q μ A hA hs
  · let A (i j : ℕ) := negMulLog (edgeWeight q i j)
    have hA (i j : ℕ) (hij : i < j) : 0 ≤ A i j :=
      negMulLog_nonneg (edgeWeight_pos hq0 hq1 hij).le (edgeWeight_lt_one hq0 hq1 hij).le
    have heq (C : Continuation 0) : (C.pathFlow q).margEnt = (C.pathFlow q).condEnt :=
      sub_eq_zero.mp (C.pathFlow_mutualInfo q)
    simp_rw [heq]
    exact integrable_pathFlow_series q μ A hA ((flowOfMeasure q μ).condEnt_summable hq0 hq1 hμ)

/-- Mean, entropy and initial output probabilities of a deterministic schedule,
in a single finite-dimensional vector. -/
private def scheduleFeatures (q : ℝ) (N : ℕ) (C : Continuation 0) (j : Fin (N + 2)) : ℝ :=
  if j.val = 0 then (C.pathFlow q).mean else
  if j.val = 1 then (C.pathFlow q).margEnt else (C.pathFlow q).outP (j.val - 2)

private def flowFeatures {q : ℝ} (N : ℕ) (F : DAGFlow q) (j : Fin (N + 2)) : ℝ :=
  if j.val = 0 then F.mean else if j.val = 1 then F.condEnt else F.outP (j.val - 2)

private lemma scheduleFeatures_integrable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ]
    (hμ : (flowOfMeasure q μ).FiniteMean) (N : ℕ) :
    Integrable (scheduleFeatures q N) μ := by
  apply Integrable.of_eval
  intro j
  obtain ⟨hm, hH⟩ := integrable_pathFlow_mean_condEnt hq0 hq1 μ hμ
  by_cases hj0 : j.val = 0
  · simpa only [scheduleFeatures, hj0, ite_true] using hm
  by_cases hj1 : j.val = 1
  · simpa only [scheduleFeatures, hj0, hj1, Nat.one_ne_zero, ite_false, ite_true] using hH
  simpa only [scheduleFeatures, hj0, hj1, ite_false, DAGFlow.outP] using
    integrable_pathFlow_column q μ (edgeWeight q) (j.val - 2)

private lemma integral_scheduleFeatures {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ]
    (hμ : (flowOfMeasure q μ).FiniteMean) (N : ℕ) :
    (∫ C, scheduleFeatures q N C ∂μ) = flowFeatures N (flowOfMeasure q μ) := by
  ext j
  rw [eval_integral (fun i => (scheduleFeatures_integrable hq0 hq1 μ hμ N).eval i)]
  obtain ⟨hm, hH⟩ := scheduleLaw_mean_and_condEnt hq0 hq1 μ hμ
  by_cases hj0 : j.val = 0
  · simpa only [scheduleFeatures, flowFeatures, hj0, ite_true] using hm
  by_cases hj1 : j.val = 1
  · simpa only [scheduleFeatures, flowFeatures, hj0, hj1, Nat.one_ne_zero, ite_false, ite_true] using hH
  simpa only [scheduleFeatures, flowFeatures, hj0, hj1, ite_false] using
    integral_pathFlow_outP q μ (j.val - 2)

/-- Finite weighted families of finite-mean schedules approximate the mean,
conditional entropy, and any specified initial output coordinates. -/
theorem exists_finite_schedule_features {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ]
    (hμ : (flowOfMeasure q μ).FiniteMean) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (C : ι → Continuation 0),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, ((C i).pathFlow q).FiniteMean) ∧
      |(∑ i, a i * ((C i).pathFlow q).mean) - (flowOfMeasure q μ).mean| < ε ∧
      |(∑ i, a i * ((C i).pathFlow q).margEnt) - (flowOfMeasure q μ).condEnt| < ε ∧
      ∀ j < N, |(∑ i, a i * ((C i).pathFlow q).outP j) - (flowOfMeasure q μ).outP j| < ε := by
  let B : Set (Fin (N + 2) → ℝ) :=
    scheduleFeatures q N '' {C : Continuation 0 | (C.pathFlow q).FiniteMean}
  let m := flowFeatures N (flowOfMeasure q μ)
  have hB : m ∈ closure (convexHull ℝ B) := by
    change flowFeatures N (flowOfMeasure q μ) ∈ _
    rw [← integral_scheduleFeatures hq0 hq1 μ hμ N]
    refine (convex_convexHull ℝ B).closure.integral_mem isClosed_closure ?_
      (scheduleFeatures_integrable hq0 hq1 μ hμ N)
    filter_upwards [ae_pathFlow_finiteMean hq0 hq1 μ hμ] with C hC
    exact subset_closure (subset_convexHull ℝ B ⟨C, hC, rfl⟩)
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hB ε hε
  obtain ⟨ι, hι, a, z, ha, ha_sum, hz, hy_sum⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose C hC hrec using hz
  have hclose (j : Fin (N + 2)) : |(∑ i, a i * scheduleFeatures q N (C i) j) - m j| < ε := by
    have hcoord := norm_le_pi_norm (y - m) j
    have hn : ‖y - m‖ < ε := by
      rwa [dist_comm, dist_eq_norm] at hd
    have hyj : y j = ∑ i, a i * scheduleFeatures q N (C i) j := by
      rw [← hy_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrec]
    exact (by simpa only [Pi.sub_apply, Real.norm_eq_abs, hyj] using hcoord.trans_lt hn)
  refine ⟨ι, hι, a, C, ha, ha_sum, hC, ?_, ?_, ?_⟩
  · simpa [m, flowFeatures, scheduleFeatures] using hclose ⟨0, by omega⟩
  · simpa [m, flowFeatures, scheduleFeatures] using hclose ⟨1, by omega⟩
  · intro j hj
    simpa [m, flowFeatures, scheduleFeatures, show j + 2 ≠ 0 by omega,
      show j + 2 ≠ 1 by omega] using hclose ⟨j + 2, by omega⟩

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.exists_finite_schedule_features
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.exists_finite_schedule_features depends on disallowed axioms: {extra}"
