import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.CountableKL
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! A sharp binomial-to-Poisson likelihood ratio, and the resulting comparison of
divergences to one coding law on the counts. -/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

private noncomputable def facRatio (r : ℕ) : ℝ := r.factorial * Real.exp r / (r : ℝ) ^ (r + 1)

private theorem facRatio_succ_le {r : ℕ} (hr : 1 ≤ r) : facRatio (r + 1) ≤ facRatio r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : ((r : ℝ) / (r + 1)) ^ (r + 1) ≤ Real.exp (-1) := by
    have h : (r : ℝ) / (r + 1) ≤ Real.exp (-(1 / (r + 1))) := by
      have := Real.add_one_le_exp (-(1 / ((r : ℝ) + 1)))
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    calc _ ≤ Real.exp (-(1 / ((r : ℝ) + 1))) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h _
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
  have h2 : (r : ℝ) ^ (r + 1) * Real.exp 1 ≤ ((r : ℝ) + 1) ^ (r + 1) := by
    rw [div_pow, div_le_iff₀ (by positivity), Real.exp_neg] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)] at h1
    exact h1
  unfold facRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [Nat.factorial_succ, Real.exp_add]
  push_cast
  have h3 : (0 : ℝ) ≤ (r.factorial : ℝ) * Real.exp r * (r + 1) := by positivity
  have := mul_le_mul_of_nonneg_left h2 h3
  calc _ = (r.factorial : ℝ) * Real.exp r * (r + 1) * ((r : ℝ) ^ (r + 1) * Real.exp 1) := by ring
    _ ≤ _ := this
    _ = _ := by ring

private theorem facRatio_anti {r n : ℕ} (hr : 1 ≤ r) (h : r ≤ n) : facRatio n ≤ facRatio r := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (facRatio_succ_le (hr.trans hm)).trans ih

/-- The binomial mass is at most `1/(1-p)` times the Poisson mass with the same mean. -/
theorem binomial_le_poisson (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p < 1) :
    (1 - p) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) ≤
      Real.exp (-(n * p)) * (n * p) ^ k / k.factorial := by
  have hu : 0 < 1 - p := by linarith
  rcases lt_or_ge n k with hkn | hkn
  · rw [Nat.choose_eq_zero_of_lt hkn]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero,
      Nat.factorial_zero, div_one]
    have h := pow_le_pow_left₀ hu.le (Real.one_sub_le_exp_neg p) n
    rw [← Real.exp_nat_mul] at h
    have h2 : (1 - p) ^ n ≤ Real.exp (-(n * p)) := by convert h using 2; ring
    nlinarith [pow_nonneg hu.le n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hn : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + m)
  set N : ℝ := ((k + m : ℕ) : ℝ) with hN
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- the maximal value over the parameter
  have h1 : (1 - p) ^ (m + 1) ≤ ((m + 1 : ℝ) / N) ^ (m + 1) * Real.exp (N * (1 - p) - (m + 1)) := by
    have h := Real.add_one_le_exp ((1 - p) * N / (m + 1) - 1)
    have h' : 1 - p ≤ (m + 1 : ℝ) / N * Real.exp ((1 - p) * N / (m + 1) - 1) := by
      have : 1 - p = (m + 1 : ℝ) / N * ((1 - p) * N / (m + 1) - 1 + 1) := by field_simp; ring
      calc 1 - p = _ := this
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    calc _ ≤ ((m + 1 : ℝ) / N * Real.exp ((1 - p) * N / (m + 1) - 1)) ^ (m + 1) :=
          pow_le_pow_left₀ hu.le h' _
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        field_simp
  have h2 := facRatio_anti (r := m + 1) (n := k + m) (by omega) (by omega)
  unfold facRatio at h2
  rw [← hN, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have hch : ((k + m).choose k : ℝ) * (k.factorial * m.factorial) = ((k + m).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at this
    rw [← mul_assoc]
    exact_mod_cast this
  have hfm : (0 : ℝ) < m.factorial := by positivity
  have hfk : (0 : ℝ) < k.factorial := by positivity
  rw [Nat.add_sub_cancel_left, le_div_iff₀ hfk]
  -- clear the factorial of `m`
  refine le_of_mul_le_mul_right ?_ hfm
  have h3 : ((k + m).factorial : ℝ) * ((m + 1 : ℝ) / N) ^ (m + 1) *
      Real.exp (N * (1 - p) - (m + 1)) ≤ Real.exp (-(N * p)) * N ^ k * m.factorial := by
    push_cast [Nat.factorial_succ] at h2
    have e1 : Real.exp (N * (1 - p) - (m + 1)) = Real.exp (-(N * p)) * Real.exp N /
        Real.exp (m + 1) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [e1, div_pow]
    have e2 : ((k + m).factorial : ℝ) * ((m + 1 : ℝ) ^ (m + 1) / N ^ (m + 1)) *
        (Real.exp (-(N * p)) * Real.exp N / Real.exp (m + 1)) =
        Real.exp (-(N * p)) * (((k + m).factorial : ℝ) * Real.exp N * (m + 1 : ℝ) ^ (m + 1)) /
          (N ^ (m + 1) * Real.exp (m + 1)) := by
      field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    have h4 : ((k + m).factorial : ℝ) * Real.exp N * (m + 1 : ℝ) ^ (m + 1) ≤
        N ^ k * m.factorial * (N ^ (m + 1) * Real.exp (m + 1)) := by
      refine le_of_mul_le_mul_right ?_ hm1
      calc _ = ((k + m).factorial : ℝ) * Real.exp N * (m + 1 : ℝ) ^ (m + 1 + 1) := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    calc _ ≤ Real.exp (-(N * p)) * (N ^ k * m.factorial * (N ^ (m + 1) * Real.exp (m + 1))) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = _ := by ring
  calc (1 - p) * (((k + m).choose k : ℝ) * p ^ k * (1 - p) ^ m) * k.factorial * m.factorial
      = (((k + m).choose k : ℝ) * (k.factorial * m.factorial)) * p ^ k * (1 - p) ^ (m + 1) := by
        ring
    _ = ((k + m).factorial : ℝ) * p ^ k * (1 - p) ^ (m + 1) := by rw [hch]
    _ ≤ ((k + m).factorial : ℝ) * p ^ k * (((m + 1 : ℝ) / N) ^ (m + 1) *
          Real.exp (N * (1 - p) - (m + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = p ^ k * (((k + m).factorial : ℝ) * ((m + 1 : ℝ) / N) ^ (m + 1) *
          Real.exp (N * (1 - p) - (m + 1))) := by ring
    _ ≤ p ^ k * (Real.exp (-(N * p)) * N ^ k * m.factorial) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.exp (-(N * p)) * (N * p) ^ k * m.factorial := by rw [mul_pow]; ring

section Residual

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem hasSum_real_singleton (P : Measure X) [IsProbabilityMeasure P] :
    HasSum (fun x => P.real {x}) 1 := by
  have := hasSum_integral_measure (μ := fun x => P {x} • Measure.dirac x) (f := fun _ => (1 : ℝ))
    (by rw [Measure.sum_smul_dirac]; exact integrable_const _)
  rw [Measure.sum_smul_dirac] at this
  simpa [integral_smul_measure, measureReal_def] using this

/-- A nonnegative summable family of total mass one is a probability measure. -/
theorem exists_measure_of_hasSum (v : X → ℝ) (hv : ∀ x, 0 ≤ v x) (h : HasSum v 1) :
    ∃ V : Measure X, IsProbabilityMeasure V ∧ ∀ x, V.real {x} = v x := by
  let q : PMF X := ⟨fun x => ENNReal.ofReal (v x), by
    have := ENNReal.ofReal_tsum_of_nonneg hv h.summable
    rw [h.tsum_eq, ENNReal.ofReal_one] at this
    rw [this]
    exact ENNReal.summable.hasSum⟩
  refine ⟨q.toMeasure, inferInstance, fun x => ?_⟩
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (hv x)

/-- If `Z` dominates `(1-p) B`, then `Z` is a mixture of `B` and a residual law. -/
theorem exists_residual (Z B : Measure X) [IsProbabilityMeasure Z] [IsProbabilityMeasure B]
    {p : ℝ} (hp : 0 < p) (h : ∀ x, (1 - p) * B.real {x} ≤ Z.real {x}) :
    ∃ V : Measure X, IsProbabilityMeasure V ∧
      ∀ x, Z.real {x} = (1 - p) * B.real {x} + p * V.real {x} := by
  obtain ⟨V, hV, hv⟩ := exists_measure_of_hasSum
    (fun x => (Z.real {x} - (1 - p) * B.real {x}) / p)
    (fun x => div_nonneg (sub_nonneg.mpr (h x)) hp.le) (by
      have := ((hasSum_real_singleton Z).sub ((hasSum_real_singleton B).mul_left (1 - p))).div_const p
      convert this using 1
      field_simp
      ring)
  refine ⟨V, hV, fun x => ?_⟩
  rw [hv]
  field_simp
  ring

end Residual

/-- The heavy-tailed smoothing law with mass `1/((k+1)(k+2))` at `k`. -/
theorem exists_smoothing : ∃ N : Measure ℕ, IsProbabilityMeasure N ∧
    ∀ k : ℕ, N.real {k} = 1 / (((k : ℝ) + 1) * (k + 2)) := by
  apply exists_measure_of_hasSum _ (fun k => by positivity)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have h (n : ℕ) : ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) * (k + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [h]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- A law on the counts with mean at most `M` has logarithmic divergence from any smoothed law. -/
theorem klDiv_le_of_smoothed (V Q : Measure ℕ) [IsProbabilityMeasure V] [IsProbabilityMeasure Q]
    {w M : ℝ} (hw : 0 < w) (hM : 0 ≤ M)
    (hQ : ∀ k : ℕ, w * (1 / (((k : ℝ) + 1) * (k + 2))) ≤ Q.real {k})
    (hV : ∫⁻ k, (k : ℝ≥0∞) ∂V ≤ ENNReal.ofReal M) :
    klDiv V Q ≤ ENNReal.ofReal (Real.log (1 / w) + 2 * Real.log (M + 2)) := by
  have hint : Integrable (fun k : ℕ => (k : ℝ)) V := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt ?_ (hV.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_mono fun k => ?_
    simp [enorm_eq_nnnorm]
  have hmean : ∫ k, (k : ℝ) ∂V ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => by positivity)
      hint.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hM ?_
    simpa using hV
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℝ, ∀ k, g k =
      Real.log (1 / w) + 2 * (Real.log (M + 2) + ((k : ℝ) - M) / (M + 2)) := ⟨_, fun _ => rfl⟩
  have hg : Integrable g V := by
    rw [funext hgd]
    have i1 : Integrable (fun k : ℕ => ((k : ℝ) - M) / (M + 2)) V :=
      (hint.sub (integrable_const M)).div_const (M + 2)
    have i2 : Integrable (fun k : ℕ => Real.log (M + 2) + ((k : ℝ) - M) / (M + 2)) V :=
      (integrable_const (Real.log (M + 2))).add i1
    exact (integrable_const (Real.log (1 / w))).add (i2.const_mul 2)
  have hpt : ∀ k : ℕ, V.real {k} ≤ Real.exp (g k) * Q.real {k} := by
    intro k
    have h1 : V.real {k} ≤ 1 := measureReal_le_one
    refine h1.trans ?_
    have h2 : Real.log ((k : ℝ) + 2) ≤ Real.log (M + 2) + ((k : ℝ) - M) / (M + 2) := by
      have := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 2) / (M + 2) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at this
      have e : ((k : ℝ) + 2) / (M + 2) - 1 = ((k : ℝ) - M) / (M + 2) := by field_simp; ring
      linarith
    have h3 : (1 / w) * ((k : ℝ) + 2) ^ 2 ≤ Real.exp (g k) := by
      have hw' : 0 < 1 / w := by positivity
      have hk' : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have : Real.exp (Real.log (1 / w) + 2 * Real.log ((k : ℝ) + 2)) =
          (1 / w) * ((k : ℝ) + 2) ^ 2 := by
        rw [Real.exp_add, Real.exp_log hw', two_mul, Real.exp_add, Real.exp_log hk', sq]
      rw [← this]
      apply Real.exp_le_exp.mpr
      rw [hgd]
      linarith
    calc (1 : ℝ) ≤ (1 / w) * ((k : ℝ) + 2) ^ 2 * (w * (1 / (((k : ℝ) + 1) * (k + 2)))) := by
          have : (1 / w) * ((k : ℝ) + 2) ^ 2 * (w * (1 / (((k : ℝ) + 1) * (k + 2)))) =
              ((k : ℝ) + 2) / (k + 1) := by field_simp
          rw [this, le_div_iff₀ (by positivity)]
          linarith
      _ ≤ _ := mul_le_mul h3 (hQ k) (by positivity) (Real.exp_pos _).le
  have hint2 : ∫ k, g k ∂V ≤ Real.log (1 / w) + 2 * Real.log (M + 2) := by
    simp only [hgd]
    have i1 : Integrable (fun k : ℕ => ((k : ℝ) - M) / (M + 2)) V :=
      (hint.sub (integrable_const M)).div_const (M + 2)
    have i2 : Integrable (fun k : ℕ => Real.log (M + 2) + ((k : ℝ) - M) / (M + 2)) V :=
      (integrable_const (Real.log (M + 2))).add i1
    rw [integral_add (integrable_const (Real.log (1 / w))) (i2.const_mul 2), integral_const_mul,
      integral_add (integrable_const (Real.log (M + 2))) i1, integral_div,
      integral_sub hint (integrable_const M)]
    simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
    have : (∫ k, (k : ℝ) ∂V - M) / (M + 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  exact le_trans (klDiv_le_of_le_exp V Q g hg hpt) (ENNReal.ofReal_le_ofReal hint2)

/-- `B` has the binomial point masses. -/
def IsBinomialLaw (n : ℕ) (p : ℝ) (B : Measure ℕ) : Prop :=
  ∀ k, B.real {k} = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

theorem lintegral_poisson_id (a : ℝ≥0) : ∫⁻ k, (k : ℝ≥0∞) ∂poissonMeasure a = a := by
  rw [lintegral_countable', tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have h (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0∞) * poissonMeasure a {k + 1} = a * poissonMeasure a {k} := by
    rw [poissonMeasure_singleton, poissonMeasure_singleton]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left]
  have := lintegral_countable' (μ := poissonMeasure a) (fun _ => (1 : ℝ≥0∞))
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
  rw [← this, mul_one]

variable {n : ℕ} {p w : ℝ} {B Q : Measure ℕ}

theorem lintegral_binomial_le [IsProbabilityMeasure B] (hB : IsBinomialLaw n p B) :
    ∫⁻ k, (k : ℝ≥0∞) ∂B ≤ ENNReal.ofReal n := by
  have h : ∀ᵐ k : ℕ ∂B, (k : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
    refine ae_iff_of_countable.mpr fun k hk => ?_
    by_contra hkn
    push Not at hkn
    have : B.real {k} = 0 := by
      rw [hB k, Nat.choose_eq_zero_of_lt (by exact_mod_cast hkn)]; simp
    apply hk
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using this
  calc _ ≤ ∫⁻ _, (n : ℝ≥0∞) ∂B := lintegral_mono_ae h
    _ = _ := by simp

private theorem poisson_mix (hp : 0 < p) (hp1 : p < 1) [IsProbabilityMeasure B]
    (hB : IsBinomialLaw n p B) :
    ∃ V : Measure ℕ, IsProbabilityMeasure V ∧
      (∀ k, (poissonMeasure (n * p.toNNReal)).real {k} = (1 - p) * B.real {k} + p * V.real {k}) ∧
      ∫⁻ k, (k : ℝ≥0∞) ∂V ≤ ENNReal.ofReal n := by
  obtain ⟨V, hV, hmix⟩ := exists_residual (poissonMeasure (n * p.toNNReal)) B hp (fun k => by
    rw [hB k, poissonMeasure_real_singleton]
    push_cast
    rw [Real.coe_toNNReal p hp.le]
    exact binomial_le_poisson n k hp.le hp1)
  refine ⟨V, hV, hmix, ?_⟩
  have h1 (k : ℕ) : ENNReal.ofReal p * V {k} ≤ poissonMeasure (n * p.toNNReal) {k} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top V {k}), ← ENNReal.ofReal_mul hp.le,
      ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure (n * p.toNNReal)) {k})]
    apply ENNReal.ofReal_le_ofReal
    have := hmix k
    rw [measureReal_def, measureReal_def V] at this
    rw [this]
    have : 0 ≤ (1 - p) * B.real {k} := mul_nonneg (by linarith) measureReal_nonneg
    linarith
  have h2 : ENNReal.ofReal p * ∫⁻ k, (k : ℝ≥0∞) ∂V ≤ ENNReal.ofReal p * ENNReal.ofReal n := by
    calc _ = ∑' k : ℕ, (k : ℝ≥0∞) * (ENNReal.ofReal p * V {k}) := by
          rw [lintegral_countable', ← ENNReal.tsum_mul_left]
          exact tsum_congr fun k => by ring
      _ ≤ ∑' k : ℕ, (k : ℝ≥0∞) * poissonMeasure (n * p.toNNReal) {k} :=
          tsum_le_tsum fun k => mul_le_mul_right (h1 k) _
      _ = _ := by
        rw [← lintegral_countable', lintegral_poisson_id]
        push_cast
        rw [mul_comm, ENNReal.ofReal_natCast]
        rfl
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hp) ENNReal.ofReal_ne_top).mp h2

private theorem poisson_eq_of_zero [IsProbabilityMeasure B] (hB : IsBinomialLaw n 0 B) :
    poissonMeasure (n * (0 : ℝ).toNNReal) = B := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top B {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure _) {k}), ← measureReal_def,
    ← measureReal_def, hB k, poissonMeasure_real_singleton]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne']

/-- Poisson divergence is at most the binomial divergence plus a small rare-letter error. -/
theorem klDiv_poisson_le_binomial (hp : 0 ≤ p) (hp1 : p < 1) (hw : 0 < w)
    [IsProbabilityMeasure B] [IsProbabilityMeasure Q] (hB : IsBinomialLaw n p B)
    (hQ : ∀ k : ℕ, w * (1 / (((k : ℝ) + 1) * (k + 2))) ≤ Q.real {k}) :
    klDiv (poissonMeasure (n * p.toNNReal)) Q ≤
      klDiv B Q + ENNReal.ofReal (p * (Real.log (1 / w) + 2 * Real.log (n + 2))) := by
  rcases hp.eq_or_lt with rfl | hp0
  · rw [poisson_eq_of_zero hB]; exact le_self_add
  obtain ⟨V, hV, hmix, hmean⟩ := poisson_mix hp0 hp1 hB
  have hQ0 (k : ℕ) : 0 < Q.real {k} := lt_of_lt_of_le (by positivity) (hQ k)
  refine (klDiv_mix_le _ B V Q hQ0 hp hp1.le hmix).trans ?_
  have h1 := klDiv_le_of_smoothed V Q hw (Nat.cast_nonneg n) hQ hmean
  calc _ ≤ 1 * klDiv B Q + ENNReal.ofReal p *
        ENNReal.ofReal (Real.log (1 / w) + 2 * Real.log (n + 2)) := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr (by linarith)
    _ = _ := by rw [one_mul, ← ENNReal.ofReal_mul hp]

/-- Binomial divergence is at most the Poisson divergence plus a small rare-letter error. -/
theorem klDiv_binomial_le_poisson (hp : 0 ≤ p) (hp1 : p < 1) (hw : 0 < w) (hw1 : w ≤ 1)
    [IsProbabilityMeasure B] [IsProbabilityMeasure Q] (hB : IsBinomialLaw n p B)
    (hQ : ∀ k : ℕ, w * (1 / (((k : ℝ) + 1) * (k + 2))) ≤ Q.real {k}) :
    klDiv B Q ≤ klDiv (poissonMeasure (n * p.toNNReal)) Q + ENNReal.ofReal
      (p + p * Real.log (1 / p) + p * (Real.log (1 / w) + 2 * Real.log (n + 2))) := by
  rcases hp.eq_or_lt with rfl | hp0
  · rw [poisson_eq_of_zero hB]; exact le_self_add
  obtain ⟨V, hV, hmix, hmean⟩ := poisson_mix hp0 hp1 hB
  have hQ0 (k : ℕ) : 0 < Q.real {k} := lt_of_lt_of_le (by positivity) (hQ k)
  have h1 := klDiv_component_le _ B V Q hQ0 hp0 hp1 hmix
  have h2 := klDiv_le_of_smoothed B Q hw (Nat.cast_nonneg n) hQ (lintegral_binomial_le hB)
  have hp' : 0 < 1 - p := by linarith
  have l0 : (1 - p) * Real.log (1 / (1 - p)) ≤ p := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - p) by positivity)
    calc _ ≤ (1 - p) * (1 / (1 - p) - 1) := mul_le_mul_of_nonneg_left this hp'.le
      _ = p := by field_simp; ring
  have l1 : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have l2 : 0 ≤ Real.log (1 / w) := Real.log_nonneg (by rw [le_div_iff₀ hw]; linarith)
  have l3 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  calc klDiv B Q = ENNReal.ofReal (1 - p) * klDiv B Q + ENNReal.ofReal p * klDiv B Q := by
        rw [← add_mul, ← ENNReal.ofReal_add hp'.le hp]; simp
    _ ≤ (klDiv (poissonMeasure (n * p.toNNReal)) Q + ENNReal.ofReal (p + p * Real.log (1 / p))) +
        ENNReal.ofReal p * ENNReal.ofReal (Real.log (1 / w) + 2 * Real.log (n + 2)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul hp, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
