import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ExpectedLower
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ExpectedUpper

/-! Letters whose envelope value is below `1 / n ^ 2`. For them the scalar redundancy is
`n φ / e` up to `(n φ) ^ 2`, both for binomial and for Poisson counts, so no condition on the
entropy of the envelope is needed. -/

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- A coding law that is close to a point mass at `0` and to a law with mass `1 - u` at `0` has
divergence at least `u / e - (u / e) ^ 2` from one of them. -/
theorem two_point_bound (P₀ P₁ Q : Measure ℕ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure Q] {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hP₀ : P₀.real {0} = 1)
    (hP₁ : P₁.real {0} = 1 - u) {M : ℝ≥0∞} (hMt : M ≠ ∞) (h1 : klDiv P₀ Q ≤ M)
    (h2 : klDiv P₁ Q ≤ M) :
    u / Real.exp 1 - (u / Real.exp 1) ^ 2 ≤ M.toReal := by
  set l : ℝ := (Real.exp 1)⁻¹ with hl
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 2 := by rw [hl, one_div]; exact inv_anti₀ (by norm_num) he2
  have hlog : Real.log l = -1 := by rw [hl, Real.log_inv, Real.log_exp]
  have hae : u / Real.exp 1 = l * u := by rw [hl]; field_simp
  rw [hae]
  have key (P : Measure ℕ) [IsProbabilityMeasure P] (h : klDiv P Q ≤ M) :
      klTerm (P.real {0}) (Q.real {0}) + klTerm (1 - P.real {0}) (1 - Q.real {0}) ≤ M.toReal := by
    have hne : klDiv P Q ≠ ∞ := ne_top_of_le_ne_top hMt h
    have hac : P ≪ Q := by
      by_contra hn
      exact hne (klDiv_of_not_ac hn)
    rcases klTerm_zero_le_klDiv P Q hac with h' | h'
    · exact h'.trans (ENNReal.toReal_mono hMt h)
    · exact absurd h' hne
  have k1 := key _ h1
  have k2 := key _ h2
  have hac1 : P₀ ≪ Q := by
    by_contra hn
    exact ne_top_of_le_ne_top hMt h1 (klDiv_of_not_ac hn)
  have hac2 : P₁ ≪ Q := by
    by_contra hn
    exact ne_top_of_le_ne_top hMt h2 (klDiv_of_not_ac hn)
  rw [hP₀] at k1
  rw [hP₁] at k2
  set q := Q.real {0} with hq
  have hq0 : 0 < q := by
    rw [hq, measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr fun h => ?_, measure_lt_top _ _⟩
    have := hac1 h
    rw [measureReal_def, this] at hP₀
    simp at hP₀
  set v := 1 - q with hv
  have hv0 : 0 < v := by
    have h0 : 0 < Q.real {0}ᶜ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      refine ⟨pos_iff_ne_zero.mpr fun h => ?_, measure_lt_top _ _⟩
      have h3 := hac2 h
      have h4 : P₁.real {0}ᶜ = 0 := by rw [measureReal_def, h3]; rfl
      rw [measureReal_compl (measurableSet_singleton _), probReal_univ, hP₁] at h4
      linarith
    rwa [measureReal_compl (measurableSet_singleton _), probReal_univ, ← hq] at h0
  have hqv : q = 1 - v := by rw [hv]; ring
  rw [hqv] at k1 k2 hq0
  have e1 : (1 : ℝ) - (1 - u) = u := by ring
  have e2 : (1 : ℝ) - 1 = 0 := by ring
  rw [e2] at k1
  unfold klTerm at k1 k2
  rw [Real.log_div (by linarith) hq0.ne', Real.log_div (by linarith) (by linarith)] at k2
  rw [Real.log_div one_ne_zero hq0.ne', Real.log_one] at k1
  have hlu : l * u < 1 := by nlinarith
  have hlu0 : 0 < l * u := mul_pos hl0 hu0
  have b1 : l * u * (Real.log l + Real.log u - Real.log v) ≥ l * u - v := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hlu0 hv0)
    rw [Real.log_div hlu0.ne' hv0.ne', Real.log_mul hl0.ne' hu0.ne'] at h
    have := mul_le_mul_of_nonneg_left h hlu0.le
    have e : l * u * (1 - (l * u / v)⁻¹) = l * u - v := by field_simp
    linarith
  have b2 : (1 - l * u) * (Real.log (1 - l * u) - Real.log (1 - v)) ≥ v - l * u := by
    have hp : 0 < 1 - l * u := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq0)
    rw [Real.log_div hp.ne' hq0.ne'] at h
    have := mul_le_mul_of_nonneg_left h hp.le
    have e : (1 - l * u) * (1 - ((1 - l * u) / (1 - v))⁻¹) = v - l * u := by field_simp; ring
    linarith
  have b3 : (1 - u) * Real.log (1 - u) ≥ -u := by
    have hp : 0 < 1 - u := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hp.le
    have e : (1 - u) * (1 - (1 - u)⁻¹) = -u := by field_simp; ring
    linarith
  have b4 : (1 - l * u) * Real.log (1 - l * u) ≤ -(l * u) * (1 - l * u) := by
    have hp : 0 < 1 - l * u := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
    nlinarith
  rw [hlog] at b1
  have b3' := mul_le_mul_of_nonneg_left b3 hl0.le
  have k1' := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 - l by linarith)
  have k2' := mul_le_mul_of_nonneg_left k2 hl0.le
  rw [e1] at k2'
  simp only [zero_mul, zero_div] at k1'
  nlinarith [b1, b2, b3', b4, k1', k2']

/-- `n φ - (n φ) ^ 2 / 2 ≤ 1 - (1 - φ) ^ n ≤ n φ` when `n φ ≤ 1`. -/
theorem hit_probability_bounds {n : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1) (hn : n * φ ≤ 1) :
    n * φ - (n * φ) ^ 2 / 2 ≤ 1 - (1 - φ) ^ n ∧ 1 - (1 - φ) ^ n ≤ n * φ := by
  constructor
  · have h1 : (1 - φ) ^ n ≤ Real.exp (-(n * φ)) := by
      have := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg φ) n
      rwa [← Real.exp_nat_mul, mul_neg] at this
    have hx : 0 ≤ (n : ℝ) * φ := by positivity
    have h2 := Real.quadratic_le_exp_of_nonneg hx
    have h3 : 0 < 1 + n * φ + (n * φ) ^ 2 / 2 := by positivity
    have h4 : Real.exp (-(n * φ)) ≤ 1 - n * φ + (n * φ) ^ 2 / 2 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ h3 h2).trans ?_
      rw [inv_le_iff_one_le_mul₀ h3]
      nlinarith [sq_nonneg (((n : ℝ) * φ) ^ 2)]
    linarith
  · have := one_add_mul_le_pow (a := -φ) (by linarith) n
    have e : (1 : ℝ) + -φ = 1 - φ := by ring
    rw [e] at this
    linarith

/-- The Poisson redundancy of a rare letter is at most its binomial redundancy, up to
`(n φ) ^ 2`. -/
theorem scalarRedundancy_le_binomialRedundancy_rare {n : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (hφ1 : φ ≤ 1 / 2)
    (hn : n * φ ≤ 1) :
    ENNReal.ofReal (scalarRedundancy (n * φ)) ≤
      binomialRedundancy n φ + ENNReal.ofReal ((n * φ) ^ 2) := by
  set a : ℝ := n * φ with ha
  have ha0 : 0 ≤ a := by positivity
  have hca := scalarRedundancy_le ha0
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0] at hca ⊢
    rw [zero_div] at hca
    rw [ENNReal.ofReal_of_nonpos hca]
    exact zero_le
  obtain ⟨hu1, hu2⟩ := hit_probability_bounds hφ (by linarith) hn
  rw [← ha] at hu1 hu2
  set u := 1 - (1 - φ) ^ n with hu
  have hu0 : 0 < u := by nlinarith
  have hult : u < 1 := by
    have : 0 < (1 - φ) ^ n := pow_pos (by linarith) n
    linarith
  refine le_trans (b := binomialRedundancy n φ + ENNReal.ofReal (a ^ 2)) ?_ le_rfl
  unfold binomialRedundancy
  rw [ENNReal.iInf_add]
  refine le_iInf fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  set M := ⨆ p : {p : I // (p : ℝ) ≤ φ}, klDiv Bin(n, p.val) Q with hM
  by_cases hMt : M = ∞
  · simp only [hMt, top_add, le_top]
  have h1 : klDiv Bin(n, (⟨0, le_rfl, zero_le_one⟩ : I)) Q ≤ M :=
    le_iSup (fun p : {p : I // (p : ℝ) ≤ φ} => klDiv Bin(n, p.val) Q) ⟨⟨0, le_rfl, zero_le_one⟩, hφ⟩
  have h2 : klDiv Bin(n, (⟨φ, hφ, by linarith⟩ : I)) Q ≤ M :=
    le_iSup (fun p : {p : I // (p : ℝ) ≤ φ} => klDiv Bin(n, p.val) Q)
      ⟨⟨φ, hφ, by linarith⟩, le_rfl⟩
  have m1 : (Bin(n, (⟨0, le_rfl, zero_le_one⟩ : I)) : Measure ℕ).real {0} = 1 := by
    have := binomial_isBinomialLaw n ⟨0, le_rfl, zero_le_one⟩ 0
    simpa using this
  have m2 : (Bin(n, (⟨φ, hφ, by linarith⟩ : I)) : Measure ℕ).real {0} = 1 - u := by
    have := binomial_isBinomialLaw n ⟨φ, hφ, by linarith⟩ 0
    rw [this, hu]
    simp
  have h3 := two_point_bound _ _ Q hu0 hult m1 m2 hMt h1 h2
  rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have c0 : a / Real.exp 1 = a * (Real.exp 1)⁻¹ := div_eq_mul_inv _ _
  have c1 : u / Real.exp 1 = u * (Real.exp 1)⁻¹ := div_eq_mul_inv _ _
  have hl0 : 0 < (Real.exp 1)⁻¹ := by positivity
  have hl1 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) he2
  rw [c1] at h3
  rw [c0] at hca
  set l := (Real.exp 1)⁻¹ with hl
  have d1 : (a - a ^ 2 / 2) * l ≤ u * l := mul_le_mul_of_nonneg_right hu1 hl0.le
  have d2 : (u * l) ^ 2 ≤ (a * (1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul hu2 hl1 hl0.le ha0) 2
  have d3 : a ^ 2 * l ≤ a ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hl1 (sq_nonneg a)
  nlinarith

/-- The mean of a binomial count is at most `n p / (1 - p)`; this crude form suffices below. -/
theorem lintegral_binomial_le_div {n : ℕ} {p : ℝ} {B : Measure ℕ} [IsProbabilityMeasure B]
    (hp : 0 ≤ p) (hp1 : p < 1) (hB : IsBinomialLaw n p B) :
    ∫⁻ k, (k : ℝ≥0∞) ∂B ≤ ENNReal.ofReal ((1 - p)⁻¹ * (n * p)) := by
  have h1 : 0 < 1 - p := by linarith
  have hle (k : ℕ) : B {k} ≤
      ENNReal.ofReal (1 - p)⁻¹ * poissonMeasure (n * p.toNNReal) {k} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top B {k}),
      ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure (n * p.toNNReal)) {k}),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := binomial_le_poisson n k hp hp1
    rw [← hB k] at h
    have e : ((poissonMeasure (n * p.toNNReal)) {k}).toReal =
        Real.exp (-(n * p)) * (n * p) ^ k / k.factorial := by
      rw [← measureReal_def, poissonMeasure_real_singleton]
      push_cast
      rw [Real.coe_toNNReal p hp]
    rw [e, ← measureReal_def, inv_mul_eq_div, le_div_iff₀ h1]
    linarith
  calc ∫⁻ k, (k : ℝ≥0∞) ∂B = ∑' k : ℕ, (k : ℝ≥0∞) * B {k} := lintegral_countable' _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (1 - p)⁻¹ * ((k : ℝ≥0∞) * poissonMeasure (n * p.toNNReal) {k}) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc _ ≤ (k : ℝ≥0∞) * (ENNReal.ofReal (1 - p)⁻¹ * poissonMeasure (n * p.toNNReal) {k}) := by
              gcongr; exact hle k
          _ = _ := by ring
    _ = ENNReal.ofReal (1 - p)⁻¹ * ∫⁻ k, (k : ℝ≥0∞) ∂poissonMeasure (n * p.toNNReal) := by
        rw [ENNReal.tsum_mul_left, lintegral_countable']
    _ = _ := by
        rw [lintegral_poisson_id, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal, ENNReal.coe_inj]
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (by positivity)]
        push_cast
        rw [Real.coe_toNNReal p hp]

/-- A Poisson coding law with mean slightly above `n F / e` for a rare letter. The cap `F` may
be zero. -/
theorem exists_rare_letter_code (n : ℕ) {F : ℝ} (hF : 0 ≤ F) (hF1 : F ≤ 1 / 2) (hn : n * F ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ (∀ k, 0 < Q.real {k}) ∧
      ∀ (p : ℝ) (B : Measure ℕ), 0 ≤ p → p ≤ F → p ≤ 1 → IsProbabilityMeasure B →
        IsBinomialLaw n p B →
        klDiv B Q ≤ ENNReal.ofReal (scalarRedundancy (n * F) + δ + (4 * F + (n * F) ^ 2)) := by
  set y : ℝ := n * F / Real.exp 1 + δ with hy
  have hy0 : 0 < y := by positivity
  have hyc : ((y.toNNReal : ℝ≥0) : ℝ) = y := Real.coe_toNNReal _ hy0.le
  refine ⟨poissonMeasure y.toNNReal, inferInstance, fun k => ?_, ?_⟩
  · rw [poissonMeasure_real_singleton, hyc]; positivity
  intro p B hp hpF _ hBp hB
  have hp2 : p ≤ 1 / 2 := hpF.trans hF1
  have h1p : 0 < 1 - p := by linarith
  have hnp1 : (n : ℝ) * p ≤ 1 := (mul_le_mul_of_nonneg_left hpF (Nat.cast_nonneg n)).trans hn
  have hnp0 : 0 ≤ (n : ℝ) * p := by positivity
  set c : ℝ := (1 - p)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 + 2 * p := by
    rw [hc, inv_le_iff_one_le_mul₀ h1p]; nlinarith
  have hlc : Real.log c ≤ 2 * p := by linarith [Real.log_le_sub_one_of_pos hc0]
  have hnpy : (n : ℝ) * p ≤ Real.exp 1 * y := by
    have : Real.exp 1 * y = n * F + Real.exp 1 * δ := by rw [hy]; field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hpF (Nat.cast_nonneg (α := ℝ) n)
    have : 0 ≤ Real.exp 1 * δ := by positivity
    linarith
  have hlin := lintegral_binomial_le_div hp (by linarith) hB
  have hki : Integrable (fun k : ℕ => (k : ℝ)) B := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) (hlin.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_congr fun k => ?_
    simp
  have hkv : ∫ k, (k : ℝ) ∂B ≤ c * (n * p) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun k => Nat.cast_nonneg k)
      hki.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    simpa only [ENNReal.ofReal_natCast] using hlin
  have hgi : Integrable (fun k : ℕ => (k : ℝ) + (Real.log c + y - n * p)) B :=
    hki.add (integrable_const _)
  refine (klDiv_le_of_le_exp B _ _ hgi fun k => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h := binomial_le_poisson n k hp (by linarith)
    rw [← hB k] at h
    have h2 : B.real {k} ≤ c * (Real.exp (-(n * p)) * (n * p) ^ k / k.factorial) := by
      rw [hc, inv_mul_eq_div, le_div_iff₀ h1p]; linarith
    refine h2.trans ?_
    rw [poissonMeasure_real_singleton, hyc]
    have e1 : Real.exp ((k : ℝ) + (Real.log c + y - n * p)) =
        Real.exp 1 ^ k * c * Real.exp y * Real.exp (-(n * p)) := by
      rw [show (k : ℝ) + (Real.log c + y - n * p) = k * 1 + Real.log c + y + -(n * p) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hc0]
    have e2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : ((n : ℝ) * p) ^ k ≤ (Real.exp 1 * y) ^ k := pow_le_pow_left₀ hnp0 hnpy k
    calc c * (Real.exp (-(n * p)) * (n * p) ^ k / k.factorial)
        ≤ c * (Real.exp (-(n * p)) * (Real.exp 1 * y) ^ k / k.factorial) := by gcongr
      _ = Real.exp 1 ^ k * c * (Real.exp y * Real.exp (-y)) * Real.exp (-(n * p)) *
            (y ^ k / k.factorial) := by rw [e2, mul_pow]; ring
      _ = _ := by rw [e1]; ring
  · rw [integral_add hki (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have h4 := scalarRedundancy_ge (by positivity : 0 ≤ (n : ℝ) * F) hn
    have h5 : c * (n * p) ≤ n * p + 2 * p := by nlinarith
    linarith

/-- The factor multiplying the envelope value in the upper bound. -/
noncomputable def upperFactor (n : ℕ) (G : ℝ) : ℝ :=
  11 + 4 * Real.log n + 2 * Real.log (G + 2) + 10 * Real.log (n + 2)

/-- A coding law for the count of an arbitrary letter with cap `F ≤ G`, where `F = 0` is
allowed. The error is `F` times a factor of order `log n`. -/
theorem exists_letter_code_uniform {n : ℕ} (hn : 2 ≤ n) {F G : ℝ} (hF : 0 ≤ F) (hFG : F ≤ G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Measure ℕ, IsProbabilityMeasure Q ∧ (∀ k, 0 < Q.real {k}) ∧
      ∀ (p : ℝ) (B : Measure ℕ), 0 ≤ p → p ≤ F → p ≤ 1 → IsProbabilityMeasure B →
        IsBinomialLaw n p B →
        klDiv B Q ≤ ENNReal.ofReal (scalarRedundancy (n * F) + δ + F * upperFactor n G) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have l1 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have l2 : 0 ≤ Real.log (G + 2) := Real.log_nonneg (by linarith)
  have l3 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  rcases lt_or_ge (F * (n : ℝ) ^ 2) 1 with h | h
  · have hF1 : F ≤ 1 / 2 := by nlinarith
    have hnF : n * F ≤ 1 := by nlinarith
    obtain ⟨Q, hQ, hQ0, hQk⟩ := exists_rare_letter_code n hF hF1 hnF hδ
    refine ⟨Q, hQ, hQ0, fun p B h1 h2 h3 h4 h5 => (hQk p B h1 h2 h3 h4 h5).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have e : (n * F) ^ 2 ≤ F := by
      calc (n * F) ^ 2 = F * (F * (n : ℝ) ^ 2) := by ring
        _ ≤ F * 1 := mul_le_mul_of_nonneg_left h.le hF
        _ = F := mul_one F
    have e2 : 0 ≤ F * (4 * Real.log n + 2 * Real.log (G + 2) + 10 * Real.log (n + 2)) := by
      positivity
    unfold upperFactor
    nlinarith
  · have hF0 : 0 < F := by
      rcases hF.eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    obtain ⟨Q, hQ, hQ0, hQk⟩ := exists_letter_code n hF0 hδ
    refine ⟨Q, hQ, hQ0, fun p B h1 h2 h3 h4 h5 => (hQk p B h1 h2 h3 h4 h5).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have a1 : |Real.log F| ≤ 2 * Real.log n + Real.log (G + 2) := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log one_pos h
        rw [Real.log_one, Real.log_mul hF0.ne' (by positivity), Real.log_pow] at this
        push_cast at this
        linarith
      · have := Real.log_le_log hF0 (show F ≤ G + 2 by linarith)
        linarith
    have a2 := mul_le_mul_of_nonneg_left a1 hF
    unfold letterError upperFactor
    nlinarith

/-- The Poisson redundancy of any letter with cap at most `1 / 2` against its binomial
redundancy. -/
theorem scalarRedundancy_le_binomialRedundancy {n : ℕ} (hn : 2 ≤ n) {F : ℝ} (hF : 0 ≤ F)
    (hF1 : F ≤ 1 / 2) :
    ENNReal.ofReal (scalarRedundancy (n * F)) ≤ binomialRedundancy n F +
      ENNReal.ofReal (F * (4 + 2 * Real.log n + 2 * Real.log (n + 2))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have l3 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  rcases lt_or_ge (F * (n : ℝ) ^ 2) 1 with h | h
  · refine (scalarRedundancy_le_binomialRedundancy_rare hF hF1 (by nlinarith)).trans ?_
    gcongr
    have e : (n * F) ^ 2 ≤ F := by
      calc (n * F) ^ 2 = F * (F * (n : ℝ) ^ 2) := by ring
        _ ≤ F * 1 := mul_le_mul_of_nonneg_left h.le hF
        _ = F := mul_one F
    have e2 : 0 ≤ F * (2 * Real.log n + 2 * Real.log (n + 2)) := by positivity
    nlinarith
  · have hF0 : 0 < F := by
      rcases hF.eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    have h1 := poissonRedundancy_le_binomialRedundancy n hF0 hF1
    have e0 : ENNReal.ofReal (scalarRedundancy (n * F)) = poissonRedundancy (n * F.toNNReal) := by
      rw [scalarRedundancy, ENNReal.ofReal_toReal (poissonRedundancy_ne_top _)]
      congr 1
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (by positivity)]
      push_cast
      rw [Real.coe_toNNReal _ hF]
    rw [e0]
    refine h1.trans ?_
    gcongr
    unfold rareError
    have a1 : Real.log (1 / F) ≤ 2 * Real.log n := by
      have := Real.log_le_log one_pos h
      rw [Real.log_one, Real.log_mul hF0.ne' (by positivity), Real.log_pow] at this
      push_cast at this
      rw [one_div, Real.log_inv]
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 hF
    nlinarith

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
