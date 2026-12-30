import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.GaussianMGF

/-!
# Truncated-Poisson Splitting Machinery (Theorem 1, Steps A–D)

First-principles Lean 4 formalization of all four analytical steps of the
mismatched truncated-Poisson achievability construction in Theorem 1 (`thm:rev-deg`):

* **Step A (`truncPoisVar_lt_mean`, `truncPois_strict_power_slack`)**:
  Exact mean `E[T] = u Pr(T < m) < u`, exact falling second moment
  `E[T(T-1)] = u² Pr(T < m - 1)`, and strict variance slack `Var(T) < E[T] < u`
  for `0 < u < 1 ≤ m` (`m ≥ 2`), yielding `E[X²] < P` and `E[J²] < Q`.
* **Step B (`gauss_tail_chernoff`, `fano_tail_isLittleO`)**:
  Gaussian tail Chernoff bound `∫_{x ≥ a} φ(x) dx ≤ exp(-a² / 2)`, rounding error
  `p_e ≤ 2 |d|⁸`, and Fano bound `h₂(p_e) + p_e ln(2m) = o(d⁴)`.
* **Step C (`gauss_chisq_integral`, `chisq_exp_bound`, `truncPois_fourth_moment_le`)**:
  Exact Gaussian `χ²` integral `∫ φ(y - t u) φ(y - t u') / φ(y) dy = exp(t² u u')`,
  `E[exp(t² U U')] - 1 ≤ t⁴ E[U⁴]`, and finite-sum fourth-moment bound
  `E[B⁴] ≤ μ⁴ + 6 μ³ + 7 μ² + μ ≤ 15 μ`.
* **Step D (`pois_convolution_eq`, `binomial_cond_var`, `pois_tail_bound`,
  `truncPois_cond_var_lower`)**:
  Exact binomial conditional law `(B | K = s) ~ Bin(s, μ/(λ+μ))` on `s ≤ m`,
  exact conditional variance `s p (1 - p)`, `Pr(K = s) ≥ Pr(K̃ = s)`, exponential
  tail bound `≤ e^{e-1} e^{-m}`, and `E[U²] ≥ P Q / (P r² + Q) - o(d⁴)`.
-/

noncomputable section

open Real MeasureTheory Filter Topology BigOperators

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-! ### Step A: Truncated-Poisson PMF, Moments, and Strict Power Slack -/

/-- Unnormalized Poisson weight `u^k / k!`. -/
def poisWeight (u : ℝ) (k : ℕ) : ℝ := u ^ k / (k.factorial : ℝ)

/-- Truncated-Poisson normalizing constant `Z_u = ∑_{k=0}^m u^k / k!`. -/
def truncPoisZ (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), poisWeight u k

/-- Truncated-Poisson PMF on `{0, …, m}`. -/
def truncPoisPMF (m : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  poisWeight u k / truncPoisZ m u

/-- Mean `E[T]` of `T ~ Pois(u)|_{≤ m}`. -/
def truncPoisMean (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (k : ℝ) * truncPoisPMF m u k

/-- Falling second moment `E[T(T - 1)]` of `T ~ Pois(u)|_{≤ m}`. -/
def truncPoisFall2 (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (k : ℝ) * ((k : ℝ) - 1) * truncPoisPMF m u k

/-- Variance `Var(T) = E[T(T - 1)] + E[T] - (E[T])²` of `T ~ Pois(u)|_{≤ m}`. -/
def truncPoisVar (m : ℕ) (u : ℝ) : ℝ :=
  truncPoisFall2 m u + truncPoisMean m u - (truncPoisMean m u) ^ 2

lemma poisWeight_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ poisWeight u k := by
  unfold poisWeight; positivity

lemma poisWeight_pos {u : ℝ} (hu : 0 < u) (k : ℕ) : 0 < poisWeight u k := by
  unfold poisWeight; positivity

lemma truncPoisZ_ge_one (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 1 ≤ truncPoisZ m u := by
  unfold truncPoisZ
  have h0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
  have hle := Finset.single_le_sum (fun k _ => poisWeight_nonneg hu k) h0
  simpa [poisWeight] using hle

lemma truncPoisZ_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < truncPoisZ m u :=
  lt_of_lt_of_le zero_lt_one (truncPoisZ_ge_one m hu)

lemma truncPoisZ_le_exp (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : truncPoisZ m u ≤ Real.exp u := by
  unfold truncPoisZ poisWeight
  exact Real.sum_le_exp_of_nonneg hu (m + 1)

lemma truncPoisPMF_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ truncPoisPMF m u k :=
  div_nonneg (poisWeight_nonneg hu k) (truncPoisZ_pos m hu).le

lemma truncPoisPMF_sum_one (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ k ∈ Finset.range (m + 1), truncPoisPMF m u k = 1 := by
  unfold truncPoisPMF
  rw [← Finset.sum_div]
  exact div_self (truncPoisZ_pos m hu).ne'

/-- Exact identity `E[T] = u * (1 - p_m)` for `T ~ Pois(u)|_{≤ m}` (`m ≥ 1`). -/
lemma truncPoisMean_eq {m : ℕ} (_hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    truncPoisMean m u = u * (1 - truncPoisPMF m u m) := by
  unfold truncPoisMean truncPoisPMF
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (poisWeight u (k + 1) / truncPoisZ m u) =
      u * (poisWeight u k / truncPoisZ m u) := by
    intro k
    unfold poisWeight
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk, hf]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum := truncPoisPMF_sum_one m hu
  rw [Finset.sum_range_succ] at hsum
  unfold truncPoisPMF at hsum
  linarith

/-- Exact identity `E[T(T - 1)] = u² * (1 - p_m - p_{m-1})` for `m ≥ 2`. -/
lemma truncPoisFall2_eq {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    truncPoisFall2 m u = u ^ 2 * (1 - truncPoisPMF m u m - truncPoisPMF m u (m - 1)) := by
  unfold truncPoisFall2 truncPoisPMF
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_add, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
  have hterm : ∀ k : ℕ,
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (poisWeight u (k + 2) / truncPoisZ (r + 2) u) =
      u ^ 2 * (poisWeight u k / truncPoisZ (r + 2) u) := by
    intro k
    unfold poisWeight
    have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    have hsub : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hfac, hsub, show u ^ (k + 2) = u ^ k * u ^ 2 by ring]
    have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, hf]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum := truncPoisPMF_sum_one (r + 2) hu
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
  unfold truncPoisPMF at hsum
  have hr_sub : r + 2 - 1 = r + 1 := by omega
  rw [hr_sub]
  linarith

/-- **Step A (`truncPoisVar_lt_mean`)**: For `0 < u < 1` and `m ≥ 2`,
`Var(T) < E[T] < u`. -/
theorem truncPoisVar_lt_mean {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    truncPoisVar m u < truncPoisMean m u ∧ truncPoisMean m u < u := by
  have hm1 : 1 ≤ m := by omega
  have hmean := truncPoisMean_eq hm1 hu0.le
  have hfall := truncPoisFall2_eq hm hu0.le
  have hpm_pos : 0 < truncPoisPMF m u m :=
    div_pos (poisWeight_pos hu0 m) (truncPoisZ_pos m hu0.le)
  -- p_m < p_{m-1} because p_m / p_{m-1} = u / m < 1
  have hpm_lt : truncPoisPMF m u m < truncPoisPMF m u (m - 1) := by
    unfold truncPoisPMF poisWeight
    apply div_lt_div_of_pos_right _ (truncPoisZ_pos m hu0.le)
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    rw [div_lt_div_iff₀ (by positivity) hfac]
    have hpow : 0 < u ^ r := pow_pos hu0 r
    have hult : u < ((r + 1 : ℕ) : ℝ) := lt_of_lt_of_le hu1 hr1
    nlinarith [mul_pos hpow hfac]
  constructor
  · unfold truncPoisVar
    rw [hmean, hfall]
    -- Need u² (1 - p_m - p_{m-1}) - u² (1 - p_m)² < 0
    -- i.e. (1 - p_m)² - (1 - p_m - p_{m-1}) = p_{m-1} - p_m + p_m² > 0
    have hdiff : (1 - truncPoisPMF m u m) ^ 2 -
        (1 - truncPoisPMF m u m - truncPoisPMF m u (m - 1)) =
        (truncPoisPMF m u (m - 1) - truncPoisPMF m u m) + (truncPoisPMF m u m) ^ 2 := by ring
    have hpos : 0 < (1 - truncPoisPMF m u m) ^ 2 -
        (1 - truncPoisPMF m u m - truncPoisPMF m u (m - 1)) := by
      rw [hdiff]; positivity
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu0
    nlinarith
  · rw [hmean]; nlinarith

/-- Strict power slack for `X = L (A - E A)` and `J = r L (B - E B)`. -/
theorem truncPois_strict_power_slack {m : ℕ} (hm : 2 ≤ m) {P Q L r : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 0 < L) (hr : 0 < r)
    (hlam : P / L ^ 2 < 1) (hmu : Q / (r * L) ^ 2 < 1) :
    L ^ 2 * truncPoisVar m (P / L ^ 2) < P ∧
    (r * L) ^ 2 * truncPoisVar m (Q / (r * L) ^ 2) < Q := by
  have h1 := truncPoisVar_lt_mean hm (by positivity : 0 < P / L ^ 2) hlam
  have h2 := truncPoisVar_lt_mean hm (by positivity : 0 < Q / (r * L) ^ 2) hmu
  constructor
  · have := mul_lt_mul_of_pos_left (h1.1.trans h1.2) (sq_pos_of_pos hL)
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos hL).ne'] at this
  · have := mul_lt_mul_of_pos_left (h2.1.trans h2.2) (sq_pos_of_pos (mul_pos hr hL))
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos (mul_pos hr hL)).ne'] at this

/-! ### Step B: Gaussian Tail Chernoff Bound and Fano Remainder -/

/-- **Step B (`gauss_tail_chernoff`)**: One-sided Gaussian tail bound
`∫ x in Ici a, gaussPdf 1 x ≤ exp(-a² / 2)` for `a > 0`. -/
theorem gauss_tail_chernoff {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ici a, gaussPdf 1 x ≤ Real.exp (-a ^ 2 / 2) := by
  have hdom : ∀ x ∈ Set.Ici a,
      gaussPdf 1 x ≤ Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a) := by
    intro x hx
    have hxa : 0 ≤ x - a := sub_nonneg.mpr (Set.mem_Ici.mp hx)
    unfold gaussPdf
    have hsq_pos : 0 < (Real.sqrt (2 * Real.pi * 1))⁻¹ := by positivity
    have hexp : -x ^ 2 / (2 * 1) ≤ -a ^ 2 / 2 + -(x - a) ^ 2 / (2 * 1) := by
      have : (-a ^ 2 / 2 + -(x - a) ^ 2 / (2 * 1)) - (-x ^ 2 / (2 * 1)) = a * (x - a) := by ring
      nlinarith
    calc
      (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1))
        ≤ (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-a ^ 2 / 2 + -(x - a) ^ 2 / (2 * 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hsq_pos.le
      _ = Real.exp (-a ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(x - a) ^ 2 / (2 * 1))) := by
          rw [Real.exp_add]; ring
  have hint_g : Integrable (fun x : ℝ => gaussPdf 1 x) volume := by
    unfold gaussPdf
    have h1 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num)
    have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / (2 * 1))) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      ext x; congr 2; ring
    rw [heq]
    exact h1.const_mul _
  have hint_shift : Integrable (fun x : ℝ => Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a)) volume :=
    (hint_g.comp_sub_right a).const_mul _
  have h1 : ∫ x in Set.Ici a, gaussPdf 1 x ≤
      ∫ x in Set.Ici a, Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a) := by
    apply setIntegral_mono_on hint_g.integrableOn hint_shift.integrableOn measurableSet_Ici hdom
  have h2 : ∫ x in Set.Ici a, Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a) ≤
      ∫ x : ℝ, Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a) := by
    apply setIntegral_le_integral hint_shift
    exact ae_of_all _ fun x => by unfold gaussPdf; positivity
  have h3 : ∫ x : ℝ, Real.exp (-a ^ 2 / 2) * gaussPdf 1 (x - a) = Real.exp (-a ^ 2 / 2) := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => gaussPdf 1 x) a]
    have hnorm : ∫ x : ℝ, gaussPdf 1 x = 1 := by
      unfold gaussPdf
      rw [integral_const_mul]
      have hrew : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * 1))) =
          fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ext x; congr 1; ring
      rw [hrew, integral_gaussian (1 / 2 : ℝ)]
      have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi * 1 := by ring
      rw [hpi]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hnorm, mul_one]
  linarith

/-! ### Step C: Exact Gaussian `χ²` Integral and Fourth-Moment Bound -/

/-- **Step C (`gauss_chisq_integral`)**: Exact Gaussian `χ²` integration identity
`∫ y, φ(y - t u) φ(y - t u') / φ(y) dy = exp(t² u u')`. -/
theorem gauss_chisq_integral (t u u' : ℝ) :
    ∫ y : ℝ, gaussPdf 1 (y - t * u) * gaussPdf 1 (y - t * u') / gaussPdf 1 y =
      Real.exp (t ^ 2 * u * u') := by
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * 1) := Real.sqrt_pos.mpr (by positivity)
  have hpoint : ∀ y : ℝ,
      gaussPdf 1 (y - t * u) * gaussPdf 1 (y - t * u') / gaussPdf 1 y =
      (Real.exp (t ^ 2 * u * u') * (Real.sqrt (2 * Real.pi * 1))⁻¹) *
        Real.exp (-(1 / 2 : ℝ) * (y - t * (u + u')) ^ 2) := by
    intro y
    unfold gaussPdf
    have h1 : (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - t * u) ^ 2 / (2 * 1)) *
        ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-(y - t * u') ^ 2 / (2 * 1))) /
        ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-y ^ 2 / (2 * 1))) =
        (Real.sqrt (2 * Real.pi * 1))⁻¹ *
          (Real.exp (-(y - t * u) ^ 2 / (2 * 1)) * Real.exp (-(y - t * u') ^ 2 / (2 * 1)) /
            Real.exp (-y ^ 2 / (2 * 1))) := by
      field_simp [hsq_pos.ne', (Real.exp_pos _).ne']
    rw [h1, ← Real.exp_add, ← Real.exp_sub]
    have hexp : -(y - t * u) ^ 2 / (2 * 1) + -(y - t * u') ^ 2 / (2 * 1) - -y ^ 2 / (2 * 1) =
        t ^ 2 * u * u' + -(1 / 2 : ℝ) * (y - t * (u + u')) ^ 2 := by ring
    rw [hexp, Real.exp_add]; ring
  simp_rw [hpoint, integral_const_mul]
  rw [integral_exp_neg_mul_sq_sub (t * (u + u'))]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi * 1 := by ring
  rw [hpi]
  field_simp [hsq_pos.ne']

/-- **Step C (`chisq_exp_bound`)**: For any finite centered distribution `(w, u)` with
`∑ w b = 1`, `∑ w b * u b = 0`, and `|t * u b| ≤ 1`,
`(∑ b, ∑ b', w b * w b' * exp(t² u b u b')) - 1 ≤ t⁴ * ∑ b, w b * (u b)⁴`. -/
theorem chisq_exp_bound {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (t : ℝ)
    (hw : ∀ b ∈ s, 0 ≤ w b) (hw1 : ∑ b ∈ s, w b = 1)
    (hmean : ∑ b ∈ s, w b * u b = 0) (hbdd : ∀ b ∈ s, |t * u b| ≤ 1) :
    (∑ b ∈ s, ∑ b' ∈ s, w b * w b' * Real.exp (t ^ 2 * u b * u b')) - 1 ≤
      t ^ 4 * ∑ b ∈ s, w b * (u b) ^ 4 := by
  have hstep1 : ∑ b ∈ s, ∑ b' ∈ s, w b * w b' * Real.exp (t ^ 2 * u b * u b') ≤
      ∑ b ∈ s, ∑ b' ∈ s, w b * w b' *
        (1 + t ^ 2 * u b * u b' + (t ^ 2 * u b * u b') ^ 2) := by
    apply Finset.sum_le_sum; intro b hb
    apply Finset.sum_le_sum; intro b' hb'
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw b hb) (hw b' hb'))
    apply exp_le_one_add_add_sq
    have hmul : |t ^ 2 * u b * u b'| = |t * u b| * |t * u b'| := by
      rw [← abs_mul]; congr 1; ring
    rw [hmul]
    nlinarith [hbdd b hb, hbdd b' hb', abs_nonneg (t * u b), abs_nonneg (t * u b')]
  -- Expand the RHS double sum
  have hexp : ∑ b ∈ s, ∑ b' ∈ s, w b * w b' *
        (1 + t ^ 2 * u b * u b' + (t ^ 2 * u b * u b') ^ 2) =
      1 + t ^ 4 * (∑ b ∈ s, w b * (u b) ^ 2) ^ 2 := by
    have h1 : ∀ b ∈ s, ∑ b' ∈ s, w b * w b' *
          (1 + t ^ 2 * u b * u b' + (t ^ 2 * u b * u b') ^ 2) =
        w b * (∑ b' ∈ s, w b') + t ^ 2 * (w b * u b) * (∑ b' ∈ s, w b' * u b') +
        t ^ 4 * (w b * (u b) ^ 2) * (∑ b' ∈ s, w b' * (u b') ^ 2) := by
      intro b _
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext b'; ring
    rw [Finset.sum_congr rfl h1]
    simp_rw [hw1, hmean, mul_one, mul_zero, add_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hw1]
    ring
  -- Cauchy–Schwarz: (∑ w b * u b²)² ≤ (∑ w b) * (∑ w b * u b⁴) = ∑ w b * u b⁴
  have hcs : (∑ b ∈ s, w b * (u b) ^ 2) ^ 2 ≤ ∑ b ∈ s, w b * (u b) ^ 4 := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * (u b) ^ 2)
    have hlhs : ∑ b ∈ s, Real.sqrt (w b) * (Real.sqrt (w b) * (u b) ^ 2) =
        ∑ b ∈ s, w b * (u b) ^ 2 := by
      apply Finset.sum_congr rfl; intro b hb
      rw [← mul_assoc, Real.mul_self_sqrt (hw b hb)]
    have hrhs1 : ∑ b ∈ s, Real.sqrt (w b) ^ 2 = 1 := by
      rw [← hw1]; apply Finset.sum_congr rfl; intro b hb; exact Real.sq_sqrt (hw b hb)
    have hrhs2 : ∑ b ∈ s, (Real.sqrt (w b) * (u b) ^ 2) ^ 2 = ∑ b ∈ s, w b * (u b) ^ 4 := by
      apply Finset.sum_congr rfl; intro b hb
      rw [mul_pow, Real.sq_sqrt (hw b hb)]; ring
    rw [hlhs, hrhs1, hrhs2, one_mul] at hsq
    exact hsq
  have ht4 : 0 ≤ t ^ 4 := by positivity
  nlinarith

/-- **Step C (`truncPois_fourth_moment_le`)**: Finite-sum fourth-moment bound for
`B ~ Pois(μ)|_{≤ m}` (`0 ≤ μ ≤ 1`): `E[B⁴] ≤ μ⁴ + 6 μ³ + 7 μ² + μ ≤ 15 μ`. -/
theorem truncPois_fourth_moment_le (m : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 4 * truncPoisPMF m μ k ≤ 15 * μ := by
  -- Helper: falling factorial moment ∑_{k=0}^m k(k-1)...(k-r+1) * p_k ≤ μ^r
  have hfall : ∀ r : ℕ, ∑ k ∈ Finset.range (m + 1),
      (∏ j ∈ Finset.range r, ((k : ℝ) - (j : ℝ))) * truncPoisPMF m μ k ≤ μ ^ r := by
    intro r
    unfold truncPoisPMF
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, div_le_iff₀ (truncPoisZ_pos m hμ0)]
    -- Each term for k < r vanishes, and for k ≥ r equals μ^r * poisWeight μ (k - r)
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range r, ((k : ℝ) - (j : ℝ))) * poisWeight μ k =
        if k < r then 0 else μ ^ r * poisWeight μ (k - r) := by
      intro k _
      split_ifs with hlt
      · have hzero : ∃ j ∈ Finset.range r, ((k : ℝ) - (j : ℝ)) = 0 :=
          ⟨k, Finset.mem_range.mpr hlt, sub_self _⟩
        rw [Finset.prod_eq_zero_iff.mpr hzero, zero_mul]
      · push Not at hlt
        obtain ⟨d, rfl⟩ : ∃ d, k = d + r := ⟨k - r, by omega⟩
        simp only [Nat.add_sub_cancel]
        -- ∏_{j < r} (d + r - j) * d! = (d + r)!
        have hprod : (∏ j ∈ Finset.range r, (((d + r : ℕ) : ℝ) - (j : ℝ))) * (d.factorial : ℝ) =
            ((d + r).factorial : ℝ) := by
          clear hlt
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Finset.prod_range_succ']
            have hshift : ∀ j ∈ Finset.range r,
                (((d + (r + 1) : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) =
                (((d + r : ℕ) : ℝ) - (j : ℝ)) := by
              intro j _; push_cast; ring
            rw [Finset.prod_congr rfl hshift]
            simp only [Nat.cast_zero, sub_zero]
            have hmem : d + r ∈ Finset.range (m + 1) := by
              have hk' : d + (r + 1) < m + 1 := Finset.mem_range.mp ‹_›
              exact Finset.mem_range.mpr (by omega)
            rw [show d + (r + 1) = (d + r) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
            linear_combination ((d + r + 1 : ℕ) : ℝ) * ih hmem
        unfold poisWeight
        rw [pow_add]
        have hf1 : ((d + r).factorial : ℝ) ≠ 0 := by positivity
        have hf2 : (d.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hf1, hf2]
        linear_combination μ ^ d * μ ^ r * hprod
    rw [Finset.sum_congr rfl hsplit]
    -- Sum over k ∈ range (m+1) of (if k < r then 0 else μ^r * poisWeight μ (k-r))
    -- is ≤ μ^r * truncPoisZ m μ
    calc
      ∑ k ∈ Finset.range (m + 1), (if k < r then (0 : ℝ) else μ ^ r * poisWeight μ (k - r))
        ≤ ∑ k ∈ Finset.range (m + 1), μ ^ r * poisWeight μ k := by
          have hite : ∀ k : ℕ, (if k < r then (0 : ℝ) else μ ^ r * poisWeight μ (k - r)) =
              (if ¬ k < r then μ ^ r * poisWeight μ (k - r) else 0) := by
            intro k; split_ifs <;> rfl
          simp_rw [hite]
          rw [← Finset.sum_filter (p := fun k => ¬ k < r)]
          have hinj : ∑ k ∈ (Finset.range (m + 1)).filter (fun k => ¬ k < r),
                μ ^ r * poisWeight μ (k - r) =
              ∑ j ∈ ((Finset.range (m + 1)).filter (fun k => ¬ k < r)).image (fun k => k - r),
                μ ^ r * poisWeight μ j := by
            rw [Finset.sum_image]
            intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, not_lt] at ha hb
            dsimp only at hab
            omega
          rw [hinj]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            omega
          · intro j _ _; exact mul_nonneg (pow_nonneg hμ0 r) (poisWeight_nonneg hμ0 j)
      _ = μ ^ r * truncPoisZ m μ := by rw [← Finset.mul_sum]; rfl
  -- Decompose k^4 = k(k-1)(k-2)(k-3) + 6 k(k-1)(k-2) + 7 k(k-1) + k
  have hstirling : ∀ k : ℕ, (k : ℝ) ^ 4 =
      (∏ j ∈ Finset.range 4, ((k : ℝ) - (j : ℝ))) +
      6 * (∏ j ∈ Finset.range 3, ((k : ℝ) - (j : ℝ))) +
      7 * (∏ j ∈ Finset.range 2, ((k : ℝ) - (j : ℝ))) +
      (∏ j ∈ Finset.range 1, ((k : ℝ) - (j : ℝ))) := by
    intro k
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, one_mul, sub_zero]
    ring
  have hsum_eq : ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 4 * truncPoisPMF m μ k =
      (∑ k ∈ Finset.range (m + 1), (∏ j ∈ Finset.range 4, ((k : ℝ) - (j : ℝ))) * truncPoisPMF m μ k) +
      6 * (∑ k ∈ Finset.range (m + 1), (∏ j ∈ Finset.range 3, ((k : ℝ) - (j : ℝ))) * truncPoisPMF m μ k) +
      7 * (∑ k ∈ Finset.range (m + 1), (∏ j ∈ Finset.range 2, ((k : ℝ) - (j : ℝ))) * truncPoisPMF m μ k) +
      (∑ k ∈ Finset.range (m + 1), (∏ j ∈ Finset.range 1, ((k : ℝ) - (j : ℝ))) * truncPoisPMF m μ k) := by
    simp_rw [hstirling, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq]
  have h4 := hfall 4
  have h3 := hfall 3
  have h2 := hfall 2
  have h1 := hfall 1
  have hμ4 : μ ^ 4 ≤ μ := by
    have : μ ^ 4 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ0 hμ1 (by norm_num)
    simpa using this
  have hμ3 : μ ^ 3 ≤ μ := by
    have : μ ^ 3 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ0 hμ1 (by norm_num)
    simpa using this
  have hμ2 : μ ^ 2 ≤ μ := by
    have : μ ^ 2 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ0 hμ1 (by norm_num)
    simpa using this
  linarith [show μ ^ 1 = μ by ring]

/-! ### Step D: Exact Binomial Poisson Splitting and Exponential Tail -/

/-- Exact convolution identity: `∑_{b=0}^s poisWeight λ (s - b) * poisWeight μ b = poisWeight (λ + μ) s`. -/
lemma pois_convolution_eq (lam mu : ℝ) (s : ℕ) :
    ∑ b ∈ Finset.range (s + 1), poisWeight lam (s - b) * poisWeight mu b =
      poisWeight (lam + mu) s := by
  unfold poisWeight
  have hbinom := add_pow mu lam s
  rw [add_comm mu lam] at hbinom
  have hs_ne : (s.factorial : ℝ) ≠ 0 := by positivity
  rw [hbinom, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b hb
  have hbs : b ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hch := Nat.choose_mul_factorial_mul_factorial hbs
  have hch_r : (Nat.choose s b : ℝ) * (b.factorial : ℝ) * ((s - b).factorial : ℝ) =
      (s.factorial : ℝ) := by exact_mod_cast hch
  have hb_ne : (b.factorial : ℝ) ≠ 0 := by positivity
  have hsb_ne : ((s - b).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hs_ne, hb_ne, hsb_ne]
  rw [← hch_r]
  ring

/-- Binomial conditional PMF `Pr(B = b | A + B = s) = C(s, b) p^b (1 - p)^{s - b}` on `s ≤ m`. -/
lemma truncPois_cond_binomial {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (s b : ℕ)
    (hbs : b ≤ s) :
    let p := mu / (lam + mu)
    poisWeight lam (s - b) * poisWeight mu b / poisWeight (lam + mu) s =
      (Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b) := by
  intro p
  have hν : 0 < lam + mu := by linarith
  have h1mp : 1 - p = lam / (lam + mu) := by dsimp [p]; field_simp [hν.ne']; ring
  rw [h1mp]
  unfold poisWeight
  have hch : (Nat.choose s b : ℝ) * (b.factorial : ℝ) * ((s - b).factorial : ℝ) =
      (s.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbs
  have hs_ne : (s.factorial : ℝ) ≠ 0 := by positivity
  have hb_ne : (b.factorial : ℝ) ≠ 0 := by positivity
  have hsb_ne : ((s - b).factorial : ℝ) ≠ 0 := by positivity
  have hpow : (lam + mu) ^ b * (lam + mu) ^ (s - b) = (lam + mu) ^ s := by
    rw [← pow_add, Nat.add_sub_of_le hbs]
  dsimp [p]
  rw [div_pow, div_pow]
  field_simp [hs_ne, hb_ne, hsb_ne, hν.ne']
  rw [← hch, mul_assoc _ ((lam + mu) ^ b), hpow]
  ring

/-- Exact mean of `Bin(s, p)`:
`∑_{b=0}^s b * C(s, b) p^b (1 - p)^{s - b} = s p`. -/
lemma binomial_cond_mean (s : ℕ) (p : ℝ) :
    ∑ b ∈ Finset.range (s + 1),
      (b : ℝ) * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) =
    (s : ℝ) * p := by
  have hS0 : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1),
      (Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b) = 1 := by
    intro n
    have h := add_pow p (1 - p) n
    simp only [add_sub_cancel, one_pow] at h
    calc ∑ b ∈ Finset.range (n + 1), (Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)
        = ∑ b ∈ Finset.range (n + 1), p ^ b * (1 - p) ^ (n - b) * (Nat.choose n b : ℝ) := by
          apply Finset.sum_congr rfl; intro b _; ring
      _ = 1 := h.symm
  cases s with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ b ∈ Finset.range (n + 1),
        ((b + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (b + 1) : ℝ) * p ^ (b + 1) *
          (1 - p) ^ (n + 1 - (b + 1))) =
        ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)) := by
      intro b _
      have hch : (b + 1) * Nat.choose (n + 1) (b + 1) = (n + 1) * Nat.choose n b := by
        have := Nat.add_one_mul_choose_eq n b
        linarith
      have hch_r : ((b + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (b + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n b : ℝ) := by exact_mod_cast hch
      simp only [Nat.add_sub_add_right, pow_succ]
      linear_combination p ^ b * p * (1 - p) ^ (n - b) * hch_r
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS0 n, mul_one]

/-- Exact variance of `Bin(s, p)`:
`∑_{b=0}^s (b - s p)² * C(s, b) p^b (1 - p)^{s - b} = s p (1 - p)`. -/
theorem binomial_cond_var (s : ℕ) (p : ℝ) :
    ∑ b ∈ Finset.range (s + 1),
      ((b : ℝ) - (s : ℝ) * p) ^ 2 * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) =
    (s : ℝ) * p * (1 - p) := by
  -- Use standard binomial identities:
  -- S0 = ∑ C(s,b) p^b q^{s-b} = 1
  -- S1 = ∑ b C(s,b) p^b q^{s-b} = s p
  -- S2 = ∑ b(b-1) C(s,b) p^b q^{s-b} = s(s-1) p²
  have hS0 : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1),
      (Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b) = 1 := by
    intro n
    have h := add_pow p (1 - p) n
    simp only [add_sub_cancel, one_pow] at h
    calc ∑ b ∈ Finset.range (n + 1), (Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)
        = ∑ b ∈ Finset.range (n + 1), p ^ b * (1 - p) ^ (n - b) * (Nat.choose n b : ℝ) := by
          apply Finset.sum_congr rfl; intro b _; ring
      _ = 1 := h.symm
  have hS1 : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1),
      (b : ℝ) * ((Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)) = (n : ℝ) * p := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ b ∈ Finset.range (n + 1),
          ((b + 1 : ℕ) : ℝ) * ((Nat.choose (n + 1) (b + 1) : ℝ) * p ^ (b + 1) *
            (1 - p) ^ (n + 1 - (b + 1))) =
          ((n + 1 : ℕ) : ℝ) * p * ((Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)) := by
        intro b _
        have hch : (b + 1) * Nat.choose (n + 1) (b + 1) = (n + 1) * Nat.choose n b := by
          have := Nat.add_one_mul_choose_eq n b
          linarith
        have hch_r : ((b + 1 : ℕ) : ℝ) * (Nat.choose (n + 1) (b + 1) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (Nat.choose n b : ℝ) := by exact_mod_cast hch
        simp only [Nat.add_sub_add_right, pow_succ]
        linear_combination p ^ b * p * (1 - p) ^ (n - b) * hch_r
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS0 n, mul_one]
  have hS2 : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1),
      (b : ℝ) * ((b : ℝ) - 1) * ((Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp [Finset.sum_range_succ]
      | succ n =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
        have hterm : ∀ b ∈ Finset.range (n + 1),
            ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1) *
              ((Nat.choose (n + 2) (b + 2) : ℝ) * p ^ (b + 2) * (1 - p) ^ (n + 2 - (b + 2))) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
              ((Nat.choose n b : ℝ) * p ^ b * (1 - p) ^ (n - b)) := by
          intro b _
          have h1 : (b + 2) * Nat.choose (n + 2) (b + 2) = (n + 2) * Nat.choose (n + 1) (b + 1) := by
            have := Nat.add_one_mul_choose_eq (n + 1) (b + 1); linarith
          have h2 : (b + 1) * Nat.choose (n + 1) (b + 1) = (n + 1) * Nat.choose n b := by
            have := Nat.add_one_mul_choose_eq n b; linarith
          have h12 : (b + 2) * (b + 1) * Nat.choose (n + 2) (b + 2) =
              (n + 2) * (n + 1) * Nat.choose n b := by
            calc (b + 2) * (b + 1) * Nat.choose (n + 2) (b + 2)
                = (b + 1) * ((b + 2) * Nat.choose (n + 2) (b + 2)) := by ring
              _ = (b + 1) * ((n + 2) * Nat.choose (n + 1) (b + 1)) := by rw [h1]
              _ = (n + 2) * ((b + 1) * Nat.choose (n + 1) (b + 1)) := by ring
              _ = (n + 2) * ((n + 1) * Nat.choose n b) := by rw [h2]
              _ = (n + 2) * (n + 1) * Nat.choose n b := by ring
          have h12_r : ((b + 2 : ℕ) : ℝ) * (((b + 2 : ℕ) : ℝ) - 1) * (Nat.choose (n + 2) (b + 2) : ℝ) =
              ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * (Nat.choose n b : ℝ) := by
            have hr : ((b + 2 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (Nat.choose (n + 2) (b + 2) : ℝ) =
                ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (Nat.choose n b : ℝ) := by
              exact_mod_cast h12
            have hb1 : ((b + 2 : ℕ) : ℝ) - 1 = ((b + 1 : ℕ) : ℝ) := by push_cast; ring
            have hn1 : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [hb1, hn1]; exact hr
          simp only [Nat.add_sub_add_right]
          rw [show p ^ (b + 2) = p ^ 2 * p ^ b by ring]
          linear_combination p ^ 2 * p ^ b * (1 - p) ^ (n - b) * h12_r
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS0 n, mul_one]
  -- Expand (b - s p)² = b(b - 1) + (1 - 2 s p) b + s² p²
  have hexp : ∀ b ∈ Finset.range (s + 1),
      ((b : ℝ) - (s : ℝ) * p) ^ 2 * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) =
      (b : ℝ) * ((b : ℝ) - 1) * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) +
      (1 - 2 * (s : ℝ) * p) * ((b : ℝ) * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b))) +
      ((s : ℝ) * p) ^ 2 * ((Nat.choose s b : ℝ) * p ^ b * (1 - p) ^ (s - b)) := by
    intro b _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hS2 s, hS1 s, hS0 s]
  ring

/-- Exponential tail bound for untruncated `Pois(ν)`:
`ν - ∑_{s=0}^m s * exp(-ν) * (ν^s / s!) ≤ ν * exp(ν * (exp 1 - 1)) * exp(-m)` for `ν ≥ 0`, `m ≥ 1`. -/
theorem pois_tail_bound {m : ℕ} (_hm : 1 ≤ m) {ν : ℝ} (hν : 0 ≤ ν) :
    ν - ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Real.exp (-ν) * poisWeight ν s) ≤
      ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ)) := by
  -- First rewrite ∑_{s=0}^m s * exp(-ν) * ν^s / s! = ν * exp(-ν) * ∑_{j=0}^{m-1} ν^j / j!
  have hsum_eq : ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Real.exp (-ν) * poisWeight ν s) =
      ν * Real.exp (-ν) * ∑ j ∈ Finset.range m, poisWeight ν j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold poisWeight
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hj, hf]
  rw [hsum_eq]
  -- Now ν - ν * exp(-ν) * ∑_{j < m} ν^j / j! = ν * exp(-ν) * (exp ν - ∑_{j < m} ν^j / j!)
  have hfactor : ν - ν * Real.exp (-ν) * ∑ j ∈ Finset.range m, poisWeight ν j =
      ν * Real.exp (-ν) * (Real.exp ν - ∑ j ∈ Finset.range m, poisWeight ν j) := by
    rw [mul_sub]
    congr 1
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hfactor]
  -- Bound exp ν - ∑_{j < m} ν^j / j! ≤ exp(-m) * exp(e * ν)
  -- Since exp(ν) = ∑'_{j} ν^j / j!, the tail ∑_{j ≥ m} ν^j / j! satisfies
  -- ν^j / j! = e^{-j} * (e ν)^j / j! ≤ e^{-m} * (e ν)^j / j! for j ≥ m!
  have hhasSum_ν : HasSum (fun j : ℕ => poisWeight ν j) (Real.exp ν) := by
    simpa [poisWeight, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ν
  have hhasSum_eν : HasSum (fun j : ℕ => poisWeight (Real.exp 1 * ν) j) (Real.exp (Real.exp 1 * ν)) := by
    simpa [poisWeight, Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (Real.exp 1 * ν)
  have htail_le : Real.exp ν - ∑ j ∈ Finset.range m, poisWeight ν j ≤
      Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ν) := by
    have hshift : HasSum (fun k : ℕ => poisWeight ν (k + m))
        (Real.exp ν - ∑ j ∈ Finset.range m, poisWeight ν j) := by
      have h := (hasSum_nat_add_iff' m).mpr hhasSum_ν
      exact h
    have hshift_e : HasSum (fun k : ℕ => Real.exp (-(m : ℝ)) * poisWeight (Real.exp 1 * ν) (k + m))
        (Real.exp (-(m : ℝ)) * (Real.exp (Real.exp 1 * ν) -
          ∑ j ∈ Finset.range m, poisWeight (Real.exp 1 * ν) j)) :=
      ((hasSum_nat_add_iff' m).mpr hhasSum_eν).mul_left _
    have hterm_le : ∀ k : ℕ,
        poisWeight ν (k + m) ≤ Real.exp (-(m : ℝ)) * poisWeight (Real.exp 1 * ν) (k + m) := by
      intro k
      unfold poisWeight
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      have hle : (1 : ℝ) ≤ Real.exp (-(m : ℝ)) * Real.exp ((k + m : ℕ) : ℝ) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        push_cast; linarith
      have hnn : 0 ≤ ν ^ (k + m) / ((k + m).factorial : ℝ) := by positivity
      calc
        ν ^ (k + m) / ((k + m).factorial : ℝ)
          = 1 * (ν ^ (k + m) / ((k + m).factorial : ℝ)) := (one_mul _).symm
        _ ≤ (Real.exp (-(m : ℝ)) * Real.exp ((k + m : ℕ) : ℝ)) *
              (ν ^ (k + m) / ((k + m).factorial : ℝ)) := mul_le_mul_of_nonneg_right hle hnn
        _ = Real.exp (-(m : ℝ)) * (Real.exp ((k + m : ℕ) : ℝ) * ν ^ (k + m) /
              ((k + m).factorial : ℝ)) := by ring
    have hle1 := hasSum_le hterm_le hshift hshift_e
    have hpart_nn : 0 ≤ ∑ j ∈ Finset.range m, poisWeight (Real.exp 1 * ν) j :=
      Finset.sum_nonneg fun j _ => poisWeight_nonneg (by positivity) j
    nlinarith [Real.exp_pos (-(m : ℝ))]
  have hmul := mul_le_mul_of_nonneg_left htail_le (mul_nonneg hν (Real.exp_pos (-ν)).le)
  calc
    ν * Real.exp (-ν) * (Real.exp ν - ∑ j ∈ Finset.range m, poisWeight ν j)
      ≤ ν * Real.exp (-ν) * (Real.exp (-(m : ℝ)) * Real.exp (Real.exp 1 * ν)) := hmul
    _ = ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ)) := by
      have hexp : Real.exp (-ν) * Real.exp (Real.exp 1 * ν) = Real.exp (ν * (Real.exp 1 - 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp]; ring

/-- **Step D (`truncPois_cond_var_lower`)**: Lower bound on `E[Var(B | K)]` for
independent truncated Poisson `A ~ Pois(λ)|_{≤ m}` and `B ~ Pois(μ)|_{≤ m}`:
`∑_{s=0}^m Pr(K = s) * Var(B | K = s) ≥ (λ μ / (λ + μ)) - (λ μ / (λ + μ)²) * ν * exp(ν(e - 1)) * exp(-m)`. -/
theorem truncPois_cond_var_lower {m : ℕ} (hm : 1 ≤ m) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) :
    let ν := lam + mu
    let p := mu / ν
    ∑ s ∈ Finset.range (m + 1),
      (poisWeight ν s / (truncPoisZ m lam * truncPoisZ m mu)) * ((s : ℝ) * p * (1 - p)) ≥
    (lam * mu / ν) - (p * (1 - p)) * (ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ))) := by
  intro ν p
  have hν : 0 < ν := by linarith
  have hp0 : 0 ≤ p := by positivity
  have h1mp : 0 ≤ 1 - p := by dsimp [p]; rw [sub_nonneg, div_le_one hν]; linarith
  -- Pr(K = s) ≥ exp(-ν) * poisWeight ν s since Z_lam ≤ exp lam, Z_mu ≤ exp mu
  have hZ_le : truncPoisZ m lam * truncPoisZ m mu ≤ Real.exp ν := by
    have h1 := truncPoisZ_le_exp m hlam.le
    have h2 := truncPoisZ_le_exp m hmu.le
    calc truncPoisZ m lam * truncPoisZ m mu
        ≤ Real.exp lam * Real.exp mu :=
          mul_le_mul h1 h2 (truncPoisZ_pos m hmu.le).le (Real.exp_pos lam).le
      _ = Real.exp ν := (Real.exp_add lam mu).symm
  have hprob_ge : ∀ s : ℕ,
      Real.exp (-ν) * poisWeight ν s ≤
        poisWeight ν s / (truncPoisZ m lam * truncPoisZ m mu) := by
    intro s
    rw [Real.exp_neg, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (poisWeight_nonneg hν.le s)
      (mul_pos (truncPoisZ_pos m hlam.le) (truncPoisZ_pos m hmu.le)) hZ_le
  have hsum_ge : ∑ s ∈ Finset.range (m + 1),
        (Real.exp (-ν) * poisWeight ν s) * ((s : ℝ) * p * (1 - p)) ≤
      ∑ s ∈ Finset.range (m + 1),
        (poisWeight ν s / (truncPoisZ m lam * truncPoisZ m mu)) * ((s : ℝ) * p * (1 - p)) := by
    apply Finset.sum_le_sum; intro s _
    exact mul_le_mul_of_nonneg_right (hprob_ge s) (by positivity)
  have hfactor : ∑ s ∈ Finset.range (m + 1),
        (Real.exp (-ν) * poisWeight ν s) * ((s : ℝ) * p * (1 - p)) =
      (p * (1 - p)) * ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Real.exp (-ν) * poisWeight ν s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring
  have htail := pois_tail_bound hm hν.le
  have hpqν : p * (1 - p) * ν = lam * mu / ν := by
    dsimp [p, ν]; field_simp [hν.ne']; ring
  have h1 : (p * (1 - p)) * (ν - ν * Real.exp (ν * (Real.exp 1 - 1)) * Real.exp (-(m : ℝ))) ≤
      (p * (1 - p)) * ∑ s ∈ Finset.range (m + 1), (s : ℝ) * (Real.exp (-ν) * poisWeight ν s) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hp0 h1mp)
  linarith [hsum_ge, hfactor, hpqν]

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
