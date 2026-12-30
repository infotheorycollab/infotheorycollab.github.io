import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Words
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ScalarPoisson
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Two-sided bounds for the Shtarkov sum of an envelope class by a product of scalar
Poisson Shtarkov sums, with one free intensity. -/

open MeasureTheory Measure InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

theorem exists_support_of_mem_countSlice {n : ℕ} {y : ℕ → ℕ} (hy : y ∈ envelopeCountSlice n) :
    ∃ A : Finset ℕ, (∀ j ∉ A, y j = 0) ∧ ∑ j ∈ A, y j = n := by
  have h : (∑' j, (y j : ℝ≥0∞)) = n := hy
  have hfin := ENNReal.finite_const_le_of_tsum_ne_top
    (h.trans_ne (ENNReal.natCast_ne_top n)) (ε := 1) one_ne_zero
  have hz (j : ℕ) (hj : j ∉ hfin.toFinset) : y j = 0 := by
    by_contra h0
    apply hj
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  refine ⟨hfin.toFinset, hz, ?_⟩
  rw [tsum_eq_sum (s := hfin.toFinset) (fun j hj => by rw [hz j hj]; simp)] at h
  exact_mod_cast h

/-- The upper bound: any intensity `t` bounds the Shtarkov sum. -/
theorem shtarkovSum_le_product (f : ℕ → ℝ≥0) (hf : Summable fun j => (f j : ℝ)) (t : ℝ≥0) (n : ℕ) :
    poissonMeasure t {n} * shtarkovSum (fun j => (f j : ℝ≥0∞)) n ≤
      ENNReal.ofReal (∏' j, (poissonShtarkovSum (t * f j)).toReal) := by
  classical
  set a : ℕ → ℝ≥0 := fun j => t * f j with ha
  have has : Summable fun j => (a j : ℝ) := by
    simpa only [ha, NNReal.coe_mul] using hf.mul_left (t : ℝ)
  set Z := ∏' j, (poissonShtarkovSum (a j)).toReal with hZ
  have hZ0 : 0 < Z := (poissonShtarkovSum_product a has).2
  have hcount : Countable (envelopeCountSlice n) := (envelopeCountSlice_countable n).to_subtype
  have hpt (y : envelopeCountSlice n) : poissonMeasure t {n} *
      (⨆ P : envelopeClass (fun j => (f j : ℝ≥0∞)), envelopeHistogramMeasure n P {y.val}) ≤
      ENNReal.ofReal Z * tiltedCountMeasure a {y.val} := by
    obtain ⟨A, hA, hy⟩ := exists_support_of_mem_countSlice y.property
    rw [ENNReal.mul_iSup]
    refine iSup_le fun P => ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure t) {n}),
      ← ENNReal.ofReal_toReal (measure_ne_top (envelopeHistogramMeasure n P) {y.val}),
      ← ENNReal.ofReal_toReal (measure_ne_top (tiltedCountMeasure a) {y.val}),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hZ0.le]
    apply ENNReal.ofReal_le_ofReal
    have h1 := poissonCountMass_eq_clock_mul_histogram n P.val t A y.val hA hy
    have h2 := tiltedCountMeasure_real_singleton_mul_normalizer a has A y.val hA
    simp only [measureReal_def] at h1 h2
    rw [← h1, mul_comm Z, h2]
    have hPf (j : ℕ) : (P.val j).toNNReal ≤ f j := by
      have := ENNReal.toNNReal_mono ENNReal.coe_ne_top (P.property j)
      simpa using this
    have hle (j : ℕ) : t * (P.val j).toNNReal ≤ a j := by
      simp only [ha]; gcongr; exact hPf j
    have hr1 : Summable fun j => ((t * (P.val j).toNNReal : ℝ≥0) : ℝ) :=
      Summable.of_nonneg_of_le (fun j => NNReal.coe_nonneg _)
        (fun j => NNReal.coe_le_coe.mpr (hle j)) has
    have hr2 : Summable fun j => ((min (y.val j : ℝ≥0) (a j) : ℝ≥0) : ℝ) :=
      Summable.of_nonneg_of_le (fun j => NNReal.coe_nonneg _)
        (fun j => NNReal.coe_le_coe.mpr (min_le_right _ _)) has
    have m1 := (poissonCountMass_hasProd _ hr1 A y.val hA).multipliable
    have m2 := (poissonCountMass_hasProd _ hr2 A y.val hA).multipliable
    -- compare the two infinite products through their finite partial products
    refine le_of_tendsto_of_tendsto' m1.hasProd m2.hasProd fun B => ?_
    refine Finset.prod_le_prod₀ (fun j _ => measureReal_nonneg) fun j _ => ?_
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (poissonMeasure_singleton_le_cappedPoissonMass (hle j) (y.val j))
  rw [shtarkovSum_eq_tsum_histogram, ← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  have h1 : ∑' y : envelopeCountSlice n, tiltedCountMeasure a {y.val} ≤ 1 := by
    refine (tsum_meas_le_meas_iUnion_of_disjoint (tiltedCountMeasure a)
      (As := fun y : envelopeCountSlice n => {y.val}) (fun y => measurableSet_singleton _) ?_).trans
      prob_le_one
    intro y z hyz
    exact Set.disjoint_singleton.mpr fun h => hyz (Subtype.ext h)
  calc _ ≤ ENNReal.ofReal Z * 1 := by gcongr
    _ = _ := mul_one _

/-! ### The excess of a tilted count -/

/-- The capped mass as an elementary real function. -/
noncomputable def capR (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(min (k : ℝ) a)) * (min (k : ℝ) a) ^ k / k.factorial

theorem cappedPoissonMass_toReal (a : ℝ≥0) (k : ℕ) : (cappedPoissonMass a k).toReal = capR a k := by
  rw [cappedPoissonMass, ← measureReal_def, poissonMeasure_real_singleton, capR]
  push_cast
  rfl

theorem cappedPoissonMass_ne_top (a : ℝ≥0) (k : ℕ) : cappedPoissonMass a k ≠ ∞ :=
  measure_ne_top _ _

theorem capR_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ capR a k := by unfold capR; positivity

theorem capR_le {a M : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (k : ℕ) : capR a k ≤ M ^ k / k.factorial := by
  unfold capR
  have h0 : 0 ≤ min (k : ℝ) a := by positivity
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc _ ≤ 1 * M ^ k := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
        (pow_le_pow_left₀ h0 ((min_le_right _ _).trans haM) k) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem capR_continuous (k : ℕ) : Continuous fun a => capR a k := by unfold capR; fun_prop

theorem capR_eq_poisson {a : ℝ≥0} {k : ℕ} (h : (a : ℝ) ≤ k) :
    capR a k = (poissonMeasure a).real {k} := by
  rw [capR, min_eq_right h, poissonMeasure_real_singleton]

/-- The mean excess of the tilted count over its cap. -/
noncomputable def meanExcess (a : ℝ) : ℝ :=
  (∑' k : ℕ, max ((k : ℝ) - a) 0 * capR a k) / ∑' k : ℕ, capR a k

theorem summable_pow_factorial (M : ℝ) : Summable fun k : ℕ => M ^ k / (k.factorial : ℝ) := by
  simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp M).summable

theorem summable_id_pow_factorial (M : ℝ) :
    Summable fun k : ℕ => (k : ℝ) * (M ^ k / (k.factorial : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  refine ((summable_pow_factorial M).mul_left M).congr fun k => ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem capR_tsum_eq (a : ℝ≥0) : ∑' k : ℕ, capR a k = (poissonShtarkovSum a).toReal := by
  rw [poissonShtarkovSum, ENNReal.tsum_toReal_eq (cappedPoissonMass_ne_top a)]
  exact tsum_congr fun k => (cappedPoissonMass_toReal a k).symm

theorem meanExcess_continuousOn (M : ℝ) : ContinuousOn meanExcess (Icc 0 M) := by
  have h1 : ContinuousOn (fun a : ℝ => ∑' k : ℕ, max ((k : ℝ) - a) 0 * capR a k) (Icc 0 M) := by
    refine continuousOn_tsum (fun k => ?_) (summable_id_pow_factorial M) fun k a ha => ?_
    · exact (((continuous_const.sub continuous_id).max continuous_const).mul
        (capR_continuous k)).continuousOn
    · rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (capR_nonneg ha.1 k))]
      exact mul_le_mul (max_le (by linarith [ha.1]) (Nat.cast_nonneg _)) (capR_le ha.1 ha.2 k)
        (capR_nonneg ha.1 k) (Nat.cast_nonneg _)
  have h2 : ContinuousOn (fun a : ℝ => ∑' k : ℕ, capR a k) (Icc 0 M) := by
    refine continuousOn_tsum (fun k => (capR_continuous k).continuousOn)
      (summable_pow_factorial M) fun k a ha => ?_
    rw [Real.norm_of_nonneg (capR_nonneg ha.1 k)]
    exact capR_le ha.1 ha.2 k
  have h3 : ∀ a ∈ Icc 0 M, (∑' k : ℕ, capR a k) ≠ 0 := fun a ha => by
    have : ∑' k : ℕ, capR a k = (poissonShtarkovSum ⟨a, ha.1⟩).toReal := capR_tsum_eq ⟨a, ha.1⟩
    exact this ▸ (shtarkov_toReal_pos _).ne'
  exact h1.div h2 h3

/-- Integrals under the tilted law. -/
theorem tiltedPoissonLaw_real (a : ℝ≥0) (k : ℕ) :
    (tiltedPoissonLaw a).toMeasure.real {k} = capR a k / (poissonShtarkovSum a).toReal := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    tiltedPoissonLaw_apply, ENNReal.toReal_div, cappedPoissonMass_toReal]

theorem poisson_sq_sub (a : ℝ≥0) :
    Integrable (fun k : ℕ => ((k : ℝ) - a) ^ 2) (poissonMeasure a) ∧
      ∫ k, ((k : ℝ) - a) ^ 2 ∂poissonMeasure a = a := by
  have hs1 : HasSum (fun k : ℕ => Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k.factorial * (k : ℝ)) a := by
    have := hasSum_integral_poissonMeasure (integrable_poisson_id a)
    simpa only [integral_poisson_id, smul_eq_mul] using this
  have hs2 : HasSum (fun k : ℕ => Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k.factorial *
      ((k : ℝ) * (k - 1))) (a * a) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    convert hs1.mul_left (a : ℝ) using 2 with k
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hs0 := hasSum_one_poissonMeasure a
  have hs : HasSum (fun k : ℕ => (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / k.factorial) •
      (((k : ℝ) - a) ^ 2)) a := by
    have := (hs2.add (hs1.mul_left (1 - 2 * (a : ℝ)))).add (hs0.mul_left ((a : ℝ) ^ 2))
    convert this using 1
    · funext k; simp only [smul_eq_mul]; ring
    · ring
  have hi : Integrable (fun k : ℕ => ((k : ℝ) - a) ^ 2) (poissonMeasure a) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun k => ?_
    simp [abs_of_nonneg]
  exact ⟨hi, (hasSum_integral_poissonMeasure hi).unique hs⟩

private theorem tilted_lintegral_excess (a : ℝ≥0) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k)
    (h0 : ∀ k : ℕ, (k : ℝ) < a → g k = 0) (hi : Integrable g (poissonMeasure a)) :
    Integrable g (tiltedPoissonLaw a).toMeasure ∧
      ∫ k, g k ∂(tiltedPoissonLaw a).toMeasure ≤ ∫ k, g k ∂poissonMeasure a := by
  have hpt (k : ℕ) : ENNReal.ofReal (g k) * (tiltedPoissonLaw a).toMeasure {k} ≤
      ENNReal.ofReal (g k) * poissonMeasure a {k} := by
    rcases lt_or_ge (k : ℝ) a with hk | hk
    · rw [h0 k hk]; simp
    · refine mul_le_mul_right ?_ _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), tiltedPoissonLaw_apply,
        cappedPoissonMass, min_eq_right (by exact_mod_cast hk)]
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (one_le_poissonShtarkovSum a))
  have hl : ∫⁻ k, ENNReal.ofReal (g k) ∂(tiltedPoissonLaw a).toMeasure ≤
      ∫⁻ k, ENNReal.ofReal (g k) ∂poissonMeasure a := by
    rw [lintegral_countable', lintegral_countable']
    exact tsum_le_tsum hpt
  have hfin : ∫⁻ k, ENNReal.ofReal (g k) ∂poissonMeasure a ≠ ∞ :=
    (hi.lintegral_lt_top).ne
  refine ⟨⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg)]
    exact hl.trans_lt hfin.lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
      Measurable.of_discrete.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg)
      Measurable.of_discrete.aestronglyMeasurable]
    exact ENNReal.toReal_mono hfin hl

/-- The excess of a count over the cap. -/
noncomputable def excess (a : ℝ≥0) (k : ℕ) : ℝ := max ((k : ℝ) - a) 0

theorem excess_moments (a : ℝ≥0) :
    MemLp (excess a) 2 (tiltedPoissonLaw a).toMeasure ∧
      ∫ k, excess a k ^ 2 ∂(tiltedPoissonLaw a).toMeasure ≤ a ∧
      Integrable (excess a) (tiltedPoissonLaw a).toMeasure ∧
      ∫ k, excess a k ∂(tiltedPoissonLaw a).toMeasure ≤ a := by
  have hz (k : ℕ) (hk : (k : ℝ) < a) : excess a k = 0 := max_eq_right (by linarith)
  have hi2 : Integrable (fun k : ℕ => excess a k ^ 2) (poissonMeasure a) := by
    refine (poisson_sq_sub a).1.mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold excess
    rcases le_total ((k : ℝ) - a) 0 with h | h
    · rw [max_eq_right h]; simpa using sq_nonneg ((k : ℝ) - a)
    · rw [max_eq_left h]
  have hle1 (k : ℕ) : excess a k ≤ k := max_le (by linarith [a.2]) (Nat.cast_nonneg _)
  have hi1 : Integrable (excess a) (poissonMeasure a) := by
    refine (integrable_poisson_id a).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ excess a k from le_max_right _ _)]
    exact hle1 k
  obtain ⟨h1, h2⟩ := tilted_lintegral_excess a (fun k => excess a k ^ 2) (fun k => sq_nonneg _)
    (fun k hk => by rw [hz k hk]; simp) hi2
  obtain ⟨h3, h4⟩ := tilted_lintegral_excess a (excess a) (fun k => le_max_right _ _) hz hi1
  refine ⟨(memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr h1, ?_, h3, ?_⟩
  · refine h2.trans ((integral_mono hi2 (poisson_sq_sub a).1 fun k => ?_).trans_eq (poisson_sq_sub a).2)
    unfold excess
    rcases le_total ((k : ℝ) - a) 0 with h | h
    · simp only [max_eq_right h]; simpa using sq_nonneg ((k : ℝ) - a)
    · simp only [max_eq_left h]; exact le_rfl
  · exact h4.trans ((integral_mono hi1 (integrable_poisson_id a) hle1).trans_eq (integral_poisson_id a))

theorem integral_excess_eq (a : ℝ≥0) :
    ∫ k, excess a k ∂(tiltedPoissonLaw a).toMeasure = meanExcess a := by
  rw [integral_countable (excess_moments a).2.2.1, meanExcess, capR_tsum_eq, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  rw [tiltedPoissonLaw_real, smul_eq_mul, excess]
  ring

theorem integral_tilted_id (a : ℝ≥0) :
    Integrable (fun k : ℕ => (k : ℝ)) (tiltedPoissonLaw a).toMeasure ∧
      ∫ k, (k : ℝ) ∂(tiltedPoissonLaw a).toMeasure ≤ 2 * a := by
  obtain ⟨-, -, h3, h4⟩ := excess_moments a
  have hle (k : ℕ) : (k : ℝ) ≤ a + excess a k := by
    unfold excess; linarith [le_max_left ((k : ℝ) - a) 0]
  have hi : Integrable (fun k : ℕ => (a : ℝ) + excess a k) (tiltedPoissonLaw a).toMeasure :=
    (integrable_const _).add h3
  have hi' : Integrable (fun k : ℕ => (k : ℝ)) (tiltedPoissonLaw a).toMeasure :=
    hi.mono' Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hle k)
  refine ⟨hi', (integral_mono hi' hi hle).trans ?_⟩
  rw [integral_add (integrable_const _) h3]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-! ### A local lower bound for the Poisson mass -/

theorem factorial_le_stirling {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * √k * (k / Real.exp 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num)]
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

theorem poisson_local {mu : ℝ} (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-((k - mu) ^ 2 / mu)) / (Real.exp 1 * √k) ≤ Real.exp (-mu) * mu ^ k / k.factorial := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k : ℝ) * Real.log (k / mu) ≤ k * (k / mu - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hk0.le
  have h2 : Real.exp (-((k - mu) ^ 2 / mu)) * (k / mu) ^ k ≤ Real.exp (k - mu) := by
    have : (k / mu : ℝ) ^ k = Real.exp (k * Real.log (k / mu)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [this, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : (k : ℝ) * (k / mu - 1) = (k - mu) ^ 2 / mu + (k - mu) := by field_simp; ring
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := factorial_le_stirling hk
  calc _ ≤ Real.exp (-((k - mu) ^ 2 / mu)) * (Real.exp 1 * √k * (k / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (-((k - mu) ^ 2 / mu)) * (k / mu) ^ k * (mu ^ k * (Real.exp 1 * √k) /
          Real.exp 1 ^ k) := by
        rw [div_pow, div_pow]; field_simp
    _ ≤ Real.exp (k - mu) * (mu ^ k * (Real.exp 1 * √k) / Real.exp 1 ^ k) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
        rw [← Real.exp_nat_mul, mul_one, sub_eq_add_neg, Real.exp_add]
        field_simp

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
