import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Function.L2Space
import Lean.Util.CollectAxioms

/-! A rate family with positive probability of no arrivals at every rate. -/

open Set Filter MeasureTheory unitInterval
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def arrivalBatch (r : ℝ) : ℕ := ⌊max r 0⌋₊ + 1

private theorem arrivalBatch_pos (r : ℝ) : 0 < (arrivalBatch r : ℝ) := by
  have hb : 0 < arrivalBatch r := by simp [arrivalBatch]
  exact_mod_cast hb

private theorem arrivalBatch_gt (r : ℝ) : max r 0 < (arrivalBatch r : ℝ) := by
  simpa [arrivalBatch] using Nat.lt_floor_add_one (max r 0)

private def arrivalProbability (r : ℝ) : I :=
  ⟨max r 0 / (arrivalBatch r : ℝ), div_nonneg (le_max_right _ _) (arrivalBatch_pos r).le,
    ((div_lt_one (arrivalBatch_pos r)).mpr (arrivalBatch_gt r)).le⟩

/-- Below rate one the batch is a single packet. At larger rates a larger
finite batch keeps the mean equal to the rate while preserving positive
mass on a zero arrival. -/
def mprBernoulliRateArrival (r : ℝ) : PMF ℕ :=
  (mprBernoulli (arrivalProbability r)).map (fun b => if b then arrivalBatch r else 0)

def mprBernoulliRateFamily {N : ℕ} (lam : Fin N → ℝ) : PMF (Fin N → ℕ) :=
  mprProductArrivals (fun i => mprBernoulliRateArrival (lam i))

theorem mpr_bernoulli_rate_arrival_unit (r : I) (hr : (r : ℝ) < 1) :
    mprBernoulliRateArrival r = (mprBernoulli r).map Bool.toNat := by
  have hmax : max (r : ℝ) 0 = r := max_eq_left r.2.1
  have hbatch : arrivalBatch r = 1 := by
    simp [arrivalBatch, hmax, Nat.floor_eq_zero.mpr hr]
  have hparam : arrivalProbability r = r := Subtype.ext (by simp [arrivalProbability, hmax, hbatch])
  rw [mprBernoulliRateArrival, hparam]
  congr 1
  funext b
  cases b <;> simp [hbatch]

private theorem mpr_bernoulli_rate_arrival_integrable (r : ℝ) :
    Integrable (fun n : ℕ => (n : ℝ)) (mprBernoulliRateArrival r).toMeasure := by
  rw [mprBernoulliRateArrival, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

private theorem mpr_bernoulli_rate_arrival_mean (r : ℝ) (hr : 0 ≤ r) :
    (∫ n : ℕ, (n : ℝ) ∂(mprBernoulliRateArrival r).toMeasure) = r := by
  rw [mprBernoulliRateArrival, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    PMF.integral_eq_tsum _ _ Integrable.of_finite, tsum_fintype, Fintype.sum_bool]
  simp only [mpr_bernoulli_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal (arrivalProbability r).2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (arrivalProbability r).2.2),
    smul_eq_mul, Nat.cast_zero, mul_zero, add_zero]
  change max r 0 / (arrivalBatch r : ℝ) * (arrivalBatch r : ℝ) = r
  rw [div_mul_cancel₀ _ (arrivalBatch_pos r).ne', max_eq_left hr]

private theorem mpr_bernoulli_rate_arrival_zero_support (r : ℝ) :
    0 ∈ (mprBernoulliRateArrival r).support := by
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨false, ?_, rfl⟩
  have hh : (arrivalProbability r : ℝ) < 1 :=
    (div_lt_one (arrivalBatch_pos r)).mpr (arrivalBatch_gt r)
  simpa [PMF.mem_support_iff, mpr_bernoulli_apply] using (ENNReal.ofReal_pos.mpr (sub_pos.mpr hh)).ne'

theorem mpr_bernoulli_rate_family_moments {N : ℕ} (lam : Fin N → ℝ) (h : ∀ i, 0 ≤ lam i) :
    (∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) (mprBernoulliRateFamily lam).toMeasure) ∧
    (∀ i, (∫ a, (a i : ℝ) ∂(mprBernoulliRateFamily lam).toMeasure) = lam i) := by
  exact ⟨fun i => mpr_productArrivals_integrable_coordinate _ i
      (mpr_bernoulli_rate_arrival_integrable (lam i)),
    fun i => (mpr_productArrivals_mean_coordinate _ i).trans (mpr_bernoulli_rate_arrival_mean (lam i) (h i))⟩

theorem mpr_bernoulli_rate_family_unit {N : ℕ} (lam : Fin N → I) (hl : ∀ i, (lam i : ℝ) < 1) :
    mprBernoulliRateFamily (fun i => (lam i : ℝ)) =
      mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat) := by
  unfold mprBernoulliRateFamily
  congr 1
  funext i
  exact mpr_bernoulli_rate_arrival_unit (lam i) (hl i)

/-- The Bernoulli family with its literal deterministic one-packet endpoint.
At rates above one the batch extension preserves the declared arrival mean. -/
def mprLiteralBernoulliRateFamily {N : ℕ} (lam : Fin N → ℝ) : PMF (Fin N → ℕ) :=
  mprProductArrivals (fun i => if lam i = 1 then PMF.pure 1 else mprBernoulliRateArrival (lam i))

/-- Both rate families agree with Bernoulli arrivals below one. The choice
only affects rates with a coordinate equal to one. -/
def mprBernoulliRateFamilyAt {N : ℕ} (includeUnit : Bool) (lam : Fin N → ℝ) : PMF (Fin N → ℕ) :=
  if includeUnit then mprLiteralBernoulliRateFamily lam else mprBernoulliRateFamily lam

theorem mpr_literal_bernoulli_rate_family_unit {N : ℕ} (lam : Fin N → I) :
    mprLiteralBernoulliRateFamily (fun i => (lam i : ℝ)) =
      mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat) := by
  unfold mprLiteralBernoulliRateFamily
  congr 1
  funext i
  by_cases h : (lam i : ℝ) = 1
  · have hOne : lam i = 1 := Subtype.ext h
    rw [if_pos h, hOne]
    have hb : mprBernoulli (1 : I) = PMF.pure true := by
      ext b
      cases b <;> norm_num [mpr_bernoulli_apply, PMF.pure_apply]
    rw [hb, PMF.pure_map] <;> rfl
  · rw [if_neg h, mpr_bernoulli_rate_arrival_unit (lam i) (lt_of_le_of_ne (lam i).2.2 h)]

theorem mpr_bernoulli_rate_family_at_unit_lt {N : ℕ} (includeUnit : Bool) (lam : Fin N → I)
    (hl : ∀ i, (lam i : ℝ) < 1) :
    mprBernoulliRateFamilyAt includeUnit (fun i => (lam i : ℝ)) =
      mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat) := by
  cases includeUnit
  · exact mpr_bernoulli_rate_family_unit lam hl
  · exact mpr_literal_bernoulli_rate_family_unit lam

theorem mpr_bernoulli_rate_family_at_moments {N : ℕ} (includeUnit : Bool)
    (lam : Fin N → ℝ) (h : ∀ i, 0 ≤ lam i) :
    (∀ i, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) (mprBernoulliRateFamilyAt includeUnit lam).toMeasure) ∧
    (∀ i, (∫ a, (a i : ℝ) ∂(mprBernoulliRateFamilyAt includeUnit lam).toMeasure) = lam i) := by
  cases includeUnit
  · exact mpr_bernoulli_rate_family_moments lam h
  · let A (i : Fin N) := if lam i = 1 then PMF.pure 1 else mprBernoulliRateArrival (lam i)
    have hInt (i : Fin N) : Integrable (fun a : ℕ => (a : ℝ)) (A i).toMeasure := by
      by_cases hi : lam i = 1
      · simp only [A, if_pos hi, PMF.toMeasure_pure]
        exact integrable_dirac (by simp)
      · simpa only [A, if_neg hi] using mpr_bernoulli_rate_arrival_integrable (lam i)
    have hMean (i : Fin N) : (∫ a : ℕ, (a : ℝ) ∂(A i).toMeasure) = lam i := by
      by_cases hi : lam i = 1
      · simp [A, hi, PMF.toMeasure_pure, integral_dirac]
      · simpa only [A, if_neg hi] using mpr_bernoulli_rate_arrival_mean (lam i) (h i)
    exact ⟨fun i => mpr_productArrivals_integrable_coordinate A i (hInt i),
      fun i => (mpr_productArrivals_mean_coordinate A i).trans (hMean i)⟩

theorem mpr_bernoulli_rate_family_zero_support {N : ℕ} (lam : Fin N → ℝ) :
    (0 : Fin N → ℕ) ∈ (mprBernoulliRateFamily lam).support := by
  rw [PMF.mem_support_iff, ← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    mprBernoulliRateFamily, mprProductArrivals, Measure.toPMF_toMeasure, Measure.pi_singleton]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  exact ((mprBernoulliRateArrival (lam i)).mem_support_iff 0).mp
    (mpr_bernoulli_rate_arrival_zero_support (lam i))

/-- The physical rate law has a finite second moment. -/
theorem mpr_bernoulli_rate_arrival_square_integrable (r : ℝ) :
    Integrable (fun n : ℕ => (n : ℝ)^2) (mprBernoulliRateArrival r).toMeasure := by
  rw [mprBernoulliRateArrival, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

theorem mpr_bernoulli_rate_arrival_memLp_two (r : ℝ) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (mprBernoulliRateArrival r).toMeasure :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (mpr_bernoulli_rate_arrival_square_integrable r)

/-- A positive declared rate gives a uniform lower bound on the probability
of a nonempty batch. -/
theorem mpr_bernoulli_rate_arrival_positive_lower (r : ℝ) (hr : 0 ≤ r) :
    r / (r + 1) ≤ (mprBernoulliRateArrival r).toMeasure.real {a | 0 < a} := by
  have he : (fun b : Bool => if b then arrivalBatch r else 0) ⁻¹' {n : ℕ | 0 < n} = {true} := by
    ext b
    cases b <;> simp [arrivalBatch]
  rw [measureReal_def, mprBernoulliRateArrival,
    PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
    he, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mpr_bernoulli_apply,
    if_pos rfl, ENNReal.toReal_ofReal (arrivalProbability r).2.1]
  change r / (r+1) ≤ max r 0 / (arrivalBatch r : ℝ)
  rw [max_eq_left hr]
  exact div_le_div_of_nonneg_left hr (arrivalBatch_pos r)
    (by simpa [arrivalBatch, max_eq_left hr] using add_le_add_right (Nat.floor_le hr) (1 : ℝ))

theorem mpr_bernoulli_rate_arrival_nonrare (t : ℕ → ℝ) (r : ℝ)
    (ht₀ : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop (𝓝 r)) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ε ≤ (mprBernoulliRateArrival (t n)).toMeasure.real {a | 0 < a} := by
  let ε := (r / (r+1)) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlt : ε < r / (r+1) := by dsimp [ε]; linarith [div_pos hr (by positivity : 0 < r+1)]
  have h := ht.div (ht.add (tendsto_const_nhds (x := (1 : ℝ)))) (by positivity : r+1 ≠ 0)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h.eventually (Ioi_mem_nhds hlt)] with n hn
  exact (le_of_lt hn).trans (mpr_bernoulli_rate_arrival_positive_lower (t n) (ht₀ n))

open Lean Elab Command in
run_cmd do
  for n in [``mpr_bernoulli_rate_arrival_unit, ``mpr_bernoulli_rate_family_moments,
      ``mpr_bernoulli_rate_family_unit, ``mpr_bernoulli_rate_family_zero_support,
      ``mpr_literal_bernoulli_rate_family_unit, ``mpr_bernoulli_rate_family_at_unit_lt,
      ``mpr_bernoulli_rate_family_at_moments,
      ``mpr_bernoulli_rate_arrival_square_integrable, ``mpr_bernoulli_rate_arrival_memLp_two,
      ``mpr_bernoulli_rate_arrival_positive_lower,
      ``mpr_bernoulli_rate_arrival_nonrare] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
