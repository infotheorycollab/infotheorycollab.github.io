import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import Lean.Util.CollectAxioms

/-! Product-law identities for the independent access and arrival coordinates. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private def mprSingleAccess {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (mprAttemptWeight p b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => mprAttemptWeight_nonneg _ hp b),
      mprAttemptWeight_sum]
    simp)

private theorem mprAttempts_toMeasure_pi {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprAttemptsPMF p hp).toMeasure = Measure.pi (fun i => (mprSingleAccess (hp i)).toMeasure) := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro B
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), Measure.pi_singleton,
    mprAttemptsPMF_apply]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mprSingleAccess,
    PMF.ofFintype_apply]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => mprAttemptWeight_nonneg _ (hp i) _)

/-- Exact probability of prescribing finitely many independent access bits. -/
theorem mpr_attempts_pattern_mass {N : ℕ} (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (U : Finset (Fin N)) (B₀ : Fin N → Bool) :
    (mprAttemptsPMF p hp).toMeasure.real {B | ∀ i ∈ U, B i = B₀ i} =
      ∏ i ∈ U, mprAttemptWeight (p i) (B₀ i) := by
  have hset : {B | ∀ i ∈ U, B i = B₀ i} =
      (U : Set (Fin N)).pi (fun i => {B₀ i}) := by
    ext B
    simp [Set.mem_pi]
  rw [hset, measureReal_def, mprAttempts_toMeasure_pi, Measure.pi_pi_finset, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  exact ENNReal.toReal_ofReal (mprAttemptWeight_nonneg _ (hp i) _)

/-- Arrival law for independent, possibly different arrival distributions. -/
def mprProductArrivals {N : ℕ} (A : Fin N → PMF ℕ) : PMF (Fin N → ℕ) :=
  (Measure.pi fun i => (A i).toMeasure).toPMF

/-- A coordinate of the product arrival law has its original marginal. -/
theorem mpr_productArrivals_measure_coordinate {N : ℕ} (A : Fin N → PMF ℕ) (i : Fin N) :
    (mprProductArrivals A).toMeasure.map (fun a => a i) = (A i).toMeasure := by
  rw [mprProductArrivals, Measure.toPMF_toMeasure]
  change (Measure.pi (fun j => (A j).toMeasure)).map (Function.eval i) = _
  simp [Measure.pi_map_eval]

theorem mpr_productArrivals_integrable_coordinate {N : ℕ} (A : Fin N → PMF ℕ)
    (i : Fin N) (h : Integrable (fun a : ℕ => (a : ℝ)) (A i).toMeasure) :
    Integrable (fun a => (a i : ℝ)) (mprProductArrivals A).toMeasure := by
  rw [← mpr_productArrivals_measure_coordinate A i] at h
  exact h.comp_measurable (measurable_pi_apply i)

theorem mpr_productArrivals_mean_coordinate {N : ℕ} (A : Fin N → PMF ℕ) (i : Fin N) :
    (∫ a, (a i : ℝ) ∂(mprProductArrivals A).toMeasure) =
      ∫ a : ℕ, (a : ℝ) ∂(A i).toMeasure := by
  rw [← mpr_productArrivals_measure_coordinate A i, integral_map
    (measurable_pi_apply i).aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- The arrival law factors exactly on coordinate events. -/
theorem mpr_productArrivals_event_mass {N : ℕ} (A : Fin N → PMF ℕ)
    (U : Finset (Fin N)) (E : Fin N → Set ℕ) :
    (mprProductArrivals A).toMeasure.real {a | ∀ i ∈ U, a i ∈ E i} =
      ∏ i ∈ U, (A i).toMeasure.real (E i) := by
  change (mprProductArrivals A).toMeasure.real ((U : Set (Fin N)).pi E) = _
  rw [measureReal_def, mprProductArrivals, Measure.toPMF_toMeasure, Measure.pi_pi_finset,
    ENNReal.toReal_prod]
  rfl

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_attempts_pattern_mass, ``mprProductArrivals,
      ``mpr_productArrivals_measure_coordinate, ``mpr_productArrivals_integrable_coordinate,
      ``mpr_productArrivals_mean_coordinate,
      ``mpr_productArrivals_event_mass] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
