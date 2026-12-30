import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.WeightedBarrier
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.SuperletterCoding
import InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport.CitedInputs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Theorems 1–2 and Corollary 2

Proves the main results of *Nonlinear Feedback Beats Linear Feedback on the Gaussian Broadcast
Channel at Low SNR* from:
- Proposition 1 (`GaussianBcFbLinearClosedForm`),
- Lemma 1 (`WeightedBarrier`),
- Lemma 2 (`LogCoshBound`),
- Lemma 3 (`SuperletterCoding`),
- Corollary 1 (`BinaryScheme`),
- Lemma 4 (`ThreePhaseScheme`),
- Proposition 2 (`TableIICertificate`, `NUMERIC`), and
- BASW 2015 Cor. 2 (`BaswLinearFbAchievability`, `CITED`, only for the strict-inclusion statement).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity
open InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm

/-! ### Helper: Operational achievability from a `RowCertificate` -/

/-- From a `RowCertificate`, Lemma 4 (equal conditional energies), Corollary 1 (moment bound),
    and Lemma 3 (superletter coding) yield operational achievability of every rate pair strictly
    below `(P B₁ / (E ln 2), P B₂ / (E ln 2))`. -/
theorem achievable_of_rowCert {p : ThreePhaseParams} {s₁ s₂ we_floor p0_floor : ℝ}
    (cert : RowCertificate p s₁ s₂ we_floor p0_floor)
    {P R₁ R₂ : ℝ} (hP : 0 < P) (hP_le : P ≤ cert.E / ((2 * p.R + 1 : ℕ) : ℝ))
    (hR₁0 : 0 ≤ R₁) (hR₂0 : 0 ≤ R₂)
    (hR₁ : R₁ < P * p.toScheme.momentBound1 p.h₁ p.h₂ p.statF1 s₁ / (cert.E * Real.log 2))
    (hR₂ : R₂ < P * p.toScheme.momentBound2 p.h₁ p.h₂ p.statF2 s₂ / (cert.E * Real.log 2)) :
    IsBcFbAchievable p.h₁ p.h₂ P R₁ R₂ := by
  have := noise_isProb (2 * p.R + 1)
  have heq : ∀ u₁ u₂ : Bool, p.toScheme.condEnergy p.h₁ p.h₂ u₁ u₂ = ENNReal.ofReal cert.E := by
    intro u₁ u₂
    rw [p.condEnergy_eq u₁ u₂ true true, cert.condEnergy_tt]
  have hInt₁ : ∀ u₁ u₂ : Bool,
      Integrable (fun z => p.statF1 (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).1)
        (BcFeedbackCode.noise (2 * p.R + 1)) := fun u₁ u₂ =>
    (BinaryFeedbackScheme.integrable_pow_of_sixth
      (p.measurable_statF1.comp (measurable_fst.comp (p.toScheme.measurable_output p.h₁ p.h₂ u₁ u₂)))
      (cert.sixth_moment_1 u₁ u₂)).1
  have hInt₂ : ∀ u₁ u₂ : Bool,
      Integrable (fun z => p.statF2 (p.toScheme.output p.h₁ p.h₂ u₁ u₂ z).2)
        (BcFeedbackCode.noise (2 * p.R + 1)) := fun u₁ u₂ =>
    (BinaryFeedbackScheme.integrable_pow_of_sixth
      (p.measurable_statF2.comp (measurable_snd.comp (p.toScheme.measurable_output p.h₁ p.h₂ u₁ u₂)))
      (cert.sixth_moment_2 u₁ u₂)).1
  have hmu1 : p.toScheme.momentBound1 p.h₁ p.h₂ p.statF1 s₁ ≤
      p.toScheme.mu1 p.h₁ p.h₂ p.statF1 s₁ :=
    p.toScheme.momentBound1_le_mu1 p.h₁ p.h₂ p.measurable_statF1 s₁ cert.sixth_moment_1
  have hmu2 : p.toScheme.momentBound2 p.h₁ p.h₂ p.statF2 s₂ ≤
      p.toScheme.mu2 p.h₁ p.h₂ p.statF2 s₂ :=
    p.toScheme.momentBound2_le_mu2 p.h₁ p.h₂ p.measurable_statF2 s₂ cert.sixth_moment_2
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : 0 < cert.E * Real.log 2 := mul_pos cert.E_pos hl2
  refine isBcFbAchievable_of_mismatched (by omega) p.toScheme cert.E_pos heq
    p.measurable_statF1 p.measurable_statF2 hInt₁ hInt₂
    (lt_of_lt_of_le cert.B1_pos hmu1) (lt_of_lt_of_le cert.B2_pos hmu2)
    hP hP_le hR₁0 hR₂0 ?_ ?_
  · exact lt_of_lt_of_le hR₁ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmu1 hP.le) hden.le)
  · exact lt_of_lt_of_le hR₂ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmu2 hP.le) hden.le)

/-- From a `RowCertificate` with `we_floor > 0`, there is an achievable pair `(R₁, R₂)` whose
    weighted sum `(h₁⁻² R₁ + h₂⁻² R₂)` equals `we_floor * P / Real.log 2` exactly. -/
theorem exists_achievable_weighted_eq {p : ThreePhaseParams} {s₁ s₂ we_floor p0_floor : ℝ}
    (hh₁ : p.h₁ ≠ 0) (hh₂ : p.h₂ ≠ 0) (hwe : 0 < we_floor)
    (cert : RowCertificate p s₁ s₂ we_floor p0_floor)
    {P : ℝ} (hP : 0 < P) (hP_le : P ≤ cert.E / ((2 * p.R + 1 : ℕ) : ℝ)) :
    ∃ R₁ R₂ : ℝ, IsBcFbAchievable p.h₁ p.h₂ P R₁ R₂ ∧
      (p.h₁ ^ 2)⁻¹ * R₁ + (p.h₂ ^ 2)⁻¹ * R₂ = we_floor * P / Real.log 2 := by
  set B₁ := p.toScheme.momentBound1 p.h₁ p.h₂ p.statF1 s₁
  set B₂ := p.toScheme.momentBound2 p.h₁ p.h₂ p.statF2 s₂
  set W := (p.h₁ ^ 2)⁻¹ * B₁ + (p.h₂ ^ 2)⁻¹ * B₂
  have hB₁ : 0 < B₁ := cert.B1_pos
  have hB₂ : 0 < B₂ := cert.B2_pos
  have hE : 0 < cert.E := cert.E_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hW_gt : we_floor * cert.E < W := by
    have := cert.weighted_ratio_gt
    rwa [lt_div_iff₀ hE] at this
  have hW_pos : 0 < W := lt_trans (mul_pos hwe hE) hW_gt
  set α : ℝ := we_floor * cert.E / W
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := (div_lt_one hW_pos).mpr hW_gt
  let R₁ : ℝ := α * (P * B₁ / (cert.E * Real.log 2))
  let R₂ : ℝ := α * (P * B₂ / (cert.E * Real.log 2))
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hR₂0 : 0 ≤ R₂ := by positivity
  have hR₁_lt : R₁ < P * B₁ / (cert.E * Real.log 2) := by
    have hpos : 0 < P * B₁ / (cert.E * Real.log 2) := by positivity
    nlinarith
  have hR₂_lt : R₂ < P * B₂ / (cert.E * Real.log 2) := by
    have hpos : 0 < P * B₂ / (cert.E * Real.log 2) := by positivity
    nlinarith
  refine ⟨R₁, R₂, achievable_of_rowCert cert hP hP_le hR₁0 hR₂0 hR₁_lt hR₂_lt, ?_⟩
  simp only [R₁, R₂, α]
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hE_ne : cert.E ≠ 0 := hE.ne'
  have hl2_ne : Real.log 2 ≠ 0 := hl2.ne'
  calc (p.h₁ ^ 2)⁻¹ * (we_floor * cert.E / W * (P * B₁ / (cert.E * Real.log 2))) +
        (p.h₂ ^ 2)⁻¹ * (we_floor * cert.E / W * (P * B₂ / (cert.E * Real.log 2)))
      = we_floor * cert.E / W * (P / (cert.E * Real.log 2)) *
          ((p.h₁ ^ 2)⁻¹ * B₁ + (p.h₂ ^ 2)⁻¹ * B₂) := by ring
    _ = we_floor * cert.E / W * (P / (cert.E * Real.log 2)) * W := rfl
    _ = we_floor * P / Real.log 2 := by field_simp

/-! ### Elementary log bound for `C_LF(P₀) < 1.134974 × 10⁻³` -/

/-- For `x ≥ 0`, `Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3`. -/
lemma log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun z => Real.log (1 + z)) ((1 + t)⁻¹) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).log h1t
      simpa using h
    have hpoly : HasDerivAt (fun z : ℝ => z - z ^ 2 / 2 + z ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h1 := hasDerivAt_id' t
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      convert (h1.sub h2).add h3 using 1; ring
    convert hpoly.sub hlog using 1
    field_simp
    ring
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t ht =>
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici 0)) := fun t ht =>
    (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont hf_diff fun t ht => by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hf_deriv t ht0).deriv]
      positivity
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [f, add_zero, Real.log_one] at h0
  linarith

/-! ### Theorem 1 (`thm:sum`): Nonlinear feedback beats linear feedback in sum rate -/

/-- **Theorem 1, Part 1 (`thm:sum`).**
    On the symmetric channel (`h₁ = h₂ = 1`), for `P_A = E_A / 41 ≥ 2.794542 × 10⁻³`
    and every `0 < P ≤ P_A`:
    `0.501022 * P / ln 2 ≤ C_FB,Σ(P)`, `C_LF,Σ(P) < P / (2 ln 2) < 0.501022 * P / ln 2`,
    and hence `C_LF,Σ(P) < C_FB,Σ(P)` strictly. -/
theorem thm1_part1 (cert : TableIICertificate) :
    (2794542 / 1000000000 : ℝ) ≤ cert.rowA.E / 41 ∧
    ∀ P : ℝ, 0 < P → P ≤ cert.rowA.E / 41 →
      ENNReal.ofReal ((501022 / 1000000 : ℝ) * P / Real.log 2) ≤ bcFbSumCapacity 1 1 P ∧
      linearFbSumRate 1 1 P < P / (2 * Real.log 2) ∧
      P / (2 * Real.log 2) < (501022 / 1000000 : ℝ) * P / Real.log 2 ∧
      ENNReal.ofReal (linearFbSumRate 1 1 P) < bcFbSumCapacity 1 1 P := by
  refine ⟨by simpa [rowAParams] using cert.rowA.power_floor, fun P hP hPle => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP_le' : P ≤ cert.rowA.E / ((2 * rowAParams.R + 1 : ℕ) : ℝ) := by
    simpa [rowAParams] using hPle
  obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
    (by norm_num [rowAParams]) (by norm_num [rowAParams]) (by norm_num) cert.rowA hP hP_le'
  simp only [rowAParams, one_pow, inv_one, one_mul] at hach hsum
  have hfb_ge : ENNReal.ofReal ((501022 / 1000000 : ℝ) * P / Real.log 2) ≤ bcFbSumCapacity 1 1 P :=
    le_sSup ⟨R₁, R₂, hach, by rw [hsum]⟩
  have hlf_lt : linearFbSumRate 1 1 P < P / (2 * Real.log 2) := by
    simpa using linearFbSumRate_symm_lt_slope (h := 1) (P := P) one_ne_zero hP
  have hmid_lt : P / (2 * Real.log 2) < (501022 / 1000000 : ℝ) * P / Real.log 2 := by
    rw [div_lt_div_iff₀ (by positivity) hl2]
    nlinarith
  have hstrict : ENNReal.ofReal (linearFbSumRate 1 1 P) < bcFbSumCapacity 1 1 P :=
    lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_trans hlf_lt hmid_lt))
      hfb_ge
  exact ⟨hfb_ge, hlf_lt, hmid_lt, hstrict⟩

/-- **Theorem 1, Part 2 (`thm:sum`).**
    For `P_0 = E_B / 81 ≥ 1.574026 × 10⁻³` and every `0 < P ≤ P_0`:
    `0.501299 * P / ln 2 ≤ C_FB,Σ(P)`. -/
theorem thm1_part2 (cert : TableIICertificate) :
    (1574026 / 1000000000 : ℝ) ≤ cert.rowB.E / 81 ∧
    ∀ P : ℝ, 0 < P → P ≤ cert.rowB.E / 81 →
      ENNReal.ofReal ((501299 / 1000000 : ℝ) * P / Real.log 2) ≤ bcFbSumCapacity 1 1 P := by
  refine ⟨by simpa [rowBParams] using cert.rowB.power_floor, fun P hP hPle => ?_⟩
  have hP_le' : P ≤ cert.rowB.E / ((2 * rowBParams.R + 1 : ℕ) : ℝ) := by
    simpa [rowBParams] using hPle
  obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
    (by norm_num [rowBParams]) (by norm_num [rowBParams]) (by norm_num) cert.rowB hP hP_le'
  simp only [rowBParams, one_pow, inv_one, one_mul] at hach hsum
  exact le_sSup ⟨R₁, R₂, hach, by rw [hsum]⟩

/-- **Theorem 1, Concrete Numbers at `P_0 = E_B / 81` (`thm:sum`).**
    - Every `(R₁, R₂)` with `0 ≤ R₁ < 5.669448 × 10⁻⁴` and `0 ≤ R₂ < 5.714268 × 10⁻⁴`
      is achievable at `P_0`;
    - `1.138371 × 10⁻³ ≤ C_FB,Σ(P_0)`;
    - `C_LF,Σ(P_0) < 1.134974 × 10⁻³`. -/
theorem thm1_at_P0 (cert : TableIICertificate) :
    let P₀ := cert.rowB.E / 81
    (∀ R₁ R₂ : ℝ, 0 ≤ R₁ → 0 ≤ R₂ →
      R₁ < 5669448 / 10000000000 → R₂ < 5714268 / 10000000000 →
      IsBcFbAchievable 1 1 P₀ R₁ R₂) ∧
    ENNReal.ofReal (1138371 / 1000000000 : ℝ) ≤ bcFbSumCapacity 1 1 P₀ ∧
    linearFbSumRate 1 1 P₀ < 1134974 / 1000000000 := by
  intro P₀
  have hP₀_pos : 0 < P₀ := div_pos cert.rowB.E_pos (by norm_num)
  have hl2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR1_thresh : (5669448 / 10000000000 : ℝ) ≤
      P₀ * rowBParams.toScheme.momentBound1 1 1 rowBParams.statF1 rowB_s1 /
        (cert.rowB.E * Real.log 2) := by
    have hE_ne : cert.rowB.E ≠ 0 := cert.rowB.E_pos.ne'
    have heq : P₀ * rowBParams.toScheme.momentBound1 1 1 rowBParams.statF1 rowB_s1 /
        (cert.rowB.E * Real.log 2) =
        rowBParams.toScheme.momentBound1 1 1 rowBParams.statF1 rowB_s1 / (81 * Real.log 2) := by
      simp only [P₀]; field_simp
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < 81 * Real.log 2)]
    have hB1 := cert.rowB_B1_ge
    nlinarith
  have hR2_thresh : (5714268 / 10000000000 : ℝ) ≤
      P₀ * rowBParams.toScheme.momentBound2 1 1 rowBParams.statF2 rowB_s2 /
        (cert.rowB.E * Real.log 2) := by
    have hE_ne : cert.rowB.E ≠ 0 := cert.rowB.E_pos.ne'
    have heq : P₀ * rowBParams.toScheme.momentBound2 1 1 rowBParams.statF2 rowB_s2 /
        (cert.rowB.E * Real.log 2) =
        rowBParams.toScheme.momentBound2 1 1 rowBParams.statF2 rowB_s2 / (81 * Real.log 2) := by
      simp only [P₀]; field_simp
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < 81 * Real.log 2)]
    have hB2 := cert.rowB_B2_ge
    nlinarith
  have hach_pair : ∀ R₁ R₂ : ℝ, 0 ≤ R₁ → 0 ≤ R₂ →
      R₁ < 5669448 / 10000000000 → R₂ < 5714268 / 10000000000 →
      IsBcFbAchievable 1 1 P₀ R₁ R₂ := by
    intro R₁ R₂ hR₁0 hR₂0 hR₁ hR₂
    have hP_le' : P₀ ≤ cert.rowB.E / ((2 * rowBParams.R + 1 : ℕ) : ℝ) := by
      simp only [P₀, rowBParams]; norm_num
    exact achievable_of_rowCert cert.rowB hP₀_pos hP_le' hR₁0 hR₂0
      (lt_of_lt_of_le hR₁ hR1_thresh) (lt_of_lt_of_le hR₂ hR2_thresh)
  have hsum_ge : ENNReal.ofReal (1138371 / 1000000000 : ℝ) ≤ bcFbSumCapacity 1 1 P₀ := by
    have h1 := hach_pair (5669445 / 10000000000) (5714265 / 10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact le_sSup ⟨5669445 / 10000000000, 5714265 / 10000000000, h1, by norm_num⟩
  have hlf_lt : linearFbSumRate 1 1 P₀ < 1134974 / 1000000000 := by
    -- Explicit rational cubic bracket t_hi = 1 + 7870135 / 10^10
    set t_hi : ℝ := 1 + 7870135 / 10000000000
    have hP₀_hi : P₀ ≤ (12749615 / 100000000 : ℝ) / 81 := by
      have := cert.rowB_E_le
      simp only [P₀]; linarith
    have hcubic : 2 * ((1 : ℝ) ^ 2 * P₀) * t_hi ≤ (t_hi + 1) ^ 2 * (t_hi - 1) := by
      have hpoly : 2 * ((12749615 / 100000000 : ℝ) / 81) * t_hi ≤ (t_hi + 1) ^ 2 * (t_hi - 1) := by
        simp only [t_hi]; norm_num
      have ht_pos : 0 ≤ t_hi := by simp only [t_hi]; norm_num
      rw [one_pow, one_mul]
      have hmul : 2 * P₀ * t_hi ≤ 2 * ((12749615 / 100000000 : ℝ) / 81) * t_hi :=
        mul_le_mul_of_nonneg_right (by linarith) ht_pos
      exact le_trans hmul hpoly
    have hle_log2 : linearFbSumRate 1 1 P₀ ≤ log2 t_hi :=
      linearFbSumRate_symm_le one_ne_zero hP₀_pos (by simp only [t_hi]; norm_num) hcubic
    have hlog_le : Real.log t_hi ≤ (7870135 / 10000000000 : ℝ) -
        (7870135 / 10000000000 : ℝ) ^ 2 / 2 + (7870135 / 10000000000 : ℝ) ^ 3 / 3 :=
      log_one_add_le_cubic (by norm_num)
    have hlog2_lt : log2 t_hi < 1134974 / 1000000000 := by
      unfold log2
      rw [div_lt_iff₀ hl2_pos]
      nlinarith
    exact lt_of_le_of_lt hle_log2 hlog2_lt
  exact ⟨hach_pair, hsum_ge, hlf_lt⟩

/-- **Refutation of the symmetric linear-feedback sum-capacity conjecture**
    (`InfoTheory.Problems.GaussianBcFeedbackSumCapacity.Statement`), conditional on
    the certified exact rational computation `TableIICertificate`. -/
theorem not_statement_of_cert (cert : TableIICertificate) :
    ¬ InfoTheory.Problems.GaussianBcFeedbackSumCapacity.Statement := by
  intro hS
  obtain ⟨hPA, hpart1⟩ := thm1_part1 cert
  have hP_pos : 0 < cert.rowA.E / 41 := div_pos cert.rowA.E_pos (by norm_num)
  have hstrict := (hpart1 (cert.rowA.E / 41) hP_pos le_rfl).2.2.2
  have heq := hS 1 (cert.rowA.E / 41) one_ne_zero hP_pos
  rw [heq] at hstrict
  exact lt_irrefl _ hstrict

/-! ### Corollary 2 (`cor:slope`): Capacity per unit energy and minimum energy per bit -/

/-- **Corollary 2 (`cor:slope`), Part 1**: low-SNR slope of `C_FB,Σ(P)` is at least `0.501299`
    nats per unit energy. -/
theorem cor2_fb_slope (cert : TableIICertificate) :
    (501299 / 1000000 : ℝ) ≤
      Filter.liminf (fun P : ℝ => (bcFbSumCapacity 1 1 P).toReal * Real.log 2 / P)
        (nhdsWithin 0 (Set.Ioi 0)) := by
  set P₀ := cert.rowB.E / 81
  have hP₀ : 0 < P₀ := div_pos cert.rowB.E_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev : ∀ᶠ P in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (501299 / 1000000 : ℝ) ≤ (bcFbSumCapacity 1 1 P).toReal * Real.log 2 / P := by
    have hmem : Set.Ioo (0 : ℝ) P₀ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hP₀
    refine Filter.mem_of_superset hmem fun P ⟨hP0, hPle⟩ => ?_
    have hfb := (thm1_part2 cert).2 P hP0 hPle.le
    have hfin : bcFbSumCapacity 1 1 P ≠ ⊤ := (bcFbSumCapacity_lt_top hP0.le).ne
    have htoReal : (501299 / 1000000 : ℝ) * P / Real.log 2 ≤ (bcFbSumCapacity 1 1 P).toReal := by
      have := ENNReal.toReal_mono hfin hfb
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    show (501299 / 1000000 : ℝ) ≤ (bcFbSumCapacity 1 1 P).toReal * Real.log 2 / P
    rw [le_div_iff₀ hP0]
    have hm := mul_le_mul_of_nonneg_right htoReal hl2.le
    rwa [div_mul_cancel₀ _ hl2.ne'] at hm
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun P : ℝ => (bcFbSumCapacity 1 1 P).toReal * Real.log 2 / P) := by
    refine ⟨1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with P hP
    have hPpos : 0 < P := hP
    have htop := bcFbSumCapacity_symm_le (h := 1) hPpos.le
    have hle : (bcFbSumCapacity 1 1 P).toReal ≤ (1 / 2 : ℝ) * log2 (1 + 2 * 1 ^ 2 * P) := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * log2 (1 + 2 * 1 ^ 2 * P) :=
        mul_nonneg (by norm_num) (log2_nonneg_of_one_le (by linarith))
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
      rwa [ENNReal.toReal_ofReal hnn] at this
    have hlog : Real.log (1 + 2 * P) ≤ 2 * P := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * P)
      linarith
    have h1 : (bcFbSumCapacity 1 1 P).toReal * Real.log 2 ≤ P := by
      have hm := mul_le_mul_of_nonneg_right hle hl2.le
      unfold log2 at hm
      have hsimp : (1 / 2 : ℝ) * (Real.log (1 + 2 * 1 ^ 2 * P) / Real.log 2) * Real.log 2 =
          (1 / 2 : ℝ) * Real.log (1 + 2 * P) := by field_simp
      rw [hsimp] at hm
      linarith
    exact (div_le_one hPpos).mpr h1
  exact Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hev

/-- **Corollary 2 (`cor:slope`), Part 2** (unconditional):
    the low-SNR slope of `C_LF,Σ(P)` is exactly `1/2` nat per unit energy. -/
theorem cor2_lf_slope :
    Filter.Tendsto (fun P : ℝ => linearFbSumRate 1 1 P * Real.log 2 / P)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlower : Filter.Tendsto (fun P : ℝ => Real.log (1 + P) / (2 * P))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id' (0 : ℝ))).log (by norm_num)
      simpa using h
    have hslope := hd.tendsto_slope_zero_right
    simp only [add_zero, Real.log_one, sub_zero, smul_eq_mul, inv_eq_one_div] at hslope
    have hdiv := hslope.div_const (2 : ℝ)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P hP
    have hPpos : 0 < P := hP
    have h1 := single_le_linearFbSumRate (h₁ := 1) (h₂ := 1) hPpos.le
    have hm := mul_le_mul_of_nonneg_right h1 hl2.le
    unfold log2 at hm
    have hsimp : (1 / 2 : ℝ) * (Real.log (1 + 1 ^ 2 * P) / Real.log 2) * Real.log 2 =
        Real.log (1 + P) / 2 := by field_simp
    rw [hsimp] at hm
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * P) hPpos]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with P hP
    have hPpos : 0 < P := hP
    have h1 := linearFbSumRate_symm_lt_slope (h := 1) (P := P) one_ne_zero hPpos
    have hm := mul_lt_mul_of_pos_right h1 hl2
    have hsimp : 1 ^ 2 * P / (2 * Real.log 2) * Real.log 2 = P / 2 := by field_simp
    rw [hsimp] at hm
    rw [div_le_iff₀ hPpos]
    linarith

/-- **Corollary 2 (`cor:slope`), Part 3**: minimum energy per bit `E_b / N_0 = P / (2 R)`.
    - Nonlinear feedback achieves `E_b / N_0 = ln 2 / (2 * 0.501299)` at `P_0` (strictly `< ln 2`).
    - Every positive sum rate `R = R₁ + R₂ > 0` in `InLinearFbRegion 1 1 P` has `P / (2 R) > ln 2`. -/
theorem cor2_ebn0 (cert : TableIICertificate) :
    (let P₀ := cert.rowB.E / 81
     ∃ R₁ R₂ : ℝ, IsBcFbAchievable 1 1 P₀ R₁ R₂ ∧
       R₁ + R₂ = (501299 / 1000000 : ℝ) * P₀ / Real.log 2 ∧
       P₀ / (2 * (R₁ + R₂)) = Real.log 2 / (2 * (501299 / 1000000 : ℝ)) ∧
       Real.log 2 / (2 * (501299 / 1000000 : ℝ)) < Real.log 2) ∧
    (∀ P R₁ R₂ : ℝ, 0 < P → InLinearFbRegion 1 1 P R₁ R₂ → 0 < R₁ + R₂ →
       Real.log 2 < P / (2 * (R₁ + R₂))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · intro P₀
    have hP₀ : 0 < P₀ := div_pos cert.rowB.E_pos (by norm_num)
    have hP_le' : P₀ ≤ cert.rowB.E / ((2 * rowBParams.R + 1 : ℕ) : ℝ) := by
      simp only [P₀, rowBParams]; norm_num
    obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
      (by norm_num [rowBParams]) (by norm_num [rowBParams]) (by norm_num) cert.rowB hP₀ hP_le'
    simp only [rowBParams, one_pow, inv_one, one_mul] at hach hsum
    refine ⟨R₁, R₂, hach, hsum, ?_, ?_⟩
    · rw [hsum]
      have hP₀_ne : P₀ ≠ 0 := hP₀.ne'
      field_simp
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * (501299 / 1000000 : ℝ))]
      linarith
  · intro P R₁ R₂ hP hmem hpos
    have hsum_le : R₁ + R₂ ≤ linearFbSumRate 1 1 P :=
      le_csSup linearFbSum_bddAbove ⟨R₁, R₂, hmem, rfl⟩
    have hlf_lt : linearFbSumRate 1 1 P < P / (2 * Real.log 2) := by
      simpa using linearFbSumRate_symm_lt_slope (h := 1) (P := P) one_ne_zero hP
    have hR_lt : R₁ + R₂ < P / (2 * Real.log 2) := lt_of_le_of_lt hsum_le hlf_lt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R₁ + R₂))]
    have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hR_lt
    linarith

/-! ### Theorem 2 (`thm:asym`): Rate pairs outside the linear-feedback region -/

/-- **Theorem 2 (`thm:asym`)**: for `(σ₁², σ₂²) = (1, 4)` (`h₁ = 1, h₂ = 1/2`), `(4, 1)`
    (`h₁ = 1/2, h₂ = 1`), and `(1, 1)` (`h₁ = h₂ = 1`), explicit achievable rate pairs violate
    the weighted barrier (Lemma 1) and therefore lie outside `InLinearFbRegion`. -/
theorem thm2_asym (cert : TableIICertificate) :
    -- Case (1, 4): Row C
    ((4973370 / 1000000000 : ℝ) ≤ cert.rowC.E / 41 ∧
     ∀ P : ℝ, 0 < P → P ≤ cert.rowC.E / 41 →
       ∃ R₁ R₂ : ℝ, IsBcFbAchievable 1 (1 / 2) P R₁ R₂ ∧
         P / (2 * Real.log 2) < 1 * R₁ + 4 * R₂ ∧
         ¬ InLinearFbRegion 1 (1 / 2) P R₁ R₂) ∧
    -- Case (4, 1): Row D
    ((5118417 / 1000000000 : ℝ) ≤ cert.rowD.E / 41 ∧
     ∀ P : ℝ, 0 < P → P ≤ cert.rowD.E / 41 →
       ∃ R₁ R₂ : ℝ, IsBcFbAchievable (1 / 2) 1 P R₁ R₂ ∧
         P / (2 * Real.log 2) < 4 * R₁ + 1 * R₂ ∧
         ¬ InLinearFbRegion (1 / 2) 1 P R₁ R₂) ∧
    -- Case (1, 1): Row A
    ((2794542 / 1000000000 : ℝ) ≤ cert.rowA.E / 41 ∧
     ∀ P : ℝ, 0 < P → P ≤ cert.rowA.E / 41 →
       ∃ R₁ R₂ : ℝ, IsBcFbAchievable 1 1 P R₁ R₂ ∧
         P / (2 * Real.log 2) < R₁ + R₂ ∧
         ¬ InLinearFbRegion 1 1 P R₁ R₂) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨⟨by simpa [rowCParams] using cert.rowC.power_floor, fun P hP hPle => ?_⟩,
          ⟨by simpa [rowDParams] using cert.rowD.power_floor, fun P hP hPle => ?_⟩,
          ⟨by simpa [rowAParams] using cert.rowA.power_floor, fun P hP hPle => ?_⟩⟩
  · have hP_le' : P ≤ cert.rowC.E / ((2 * rowCParams.R + 1 : ℕ) : ℝ) := by
      simpa [rowCParams] using hPle
    obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
      (by norm_num [rowCParams]) (by norm_num [rowCParams]) (by norm_num) cert.rowC hP hP_le'
    simp only [rowCParams] at hach hsum
    have hcoeff : ((1 : ℝ) ^ 2)⁻¹ * R₁ + ((1 / 2 : ℝ) ^ 2)⁻¹ * R₂ = 1 * R₁ + 4 * R₂ := by norm_num
    rw [hcoeff] at hsum
    have hgt : P / (2 * Real.log 2) < 1 * R₁ + 4 * R₂ := by
      rw [hsum, div_lt_div_iff₀ (by positivity) hl2]; nlinarith
    refine ⟨R₁, R₂, hach, hgt, fun hmem => ?_⟩
    have hbar := weighted_barrier_le (h₁ := 1) (h₂ := 1 / 2) one_ne_zero (by norm_num) hmem
    rw [hcoeff] at hbar
    have hgt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hgt
    linarith
  · have hP_le' : P ≤ cert.rowD.E / ((2 * rowDParams.R + 1 : ℕ) : ℝ) := by
      simpa [rowDParams] using hPle
    obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
      (by norm_num [rowDParams]) (by norm_num [rowDParams]) (by norm_num) cert.rowD hP hP_le'
    simp only [rowDParams] at hach hsum
    have hcoeff : ((1 / 2 : ℝ) ^ 2)⁻¹ * R₁ + ((1 : ℝ) ^ 2)⁻¹ * R₂ = 4 * R₁ + 1 * R₂ := by norm_num
    rw [hcoeff] at hsum
    have hgt : P / (2 * Real.log 2) < 4 * R₁ + 1 * R₂ := by
      rw [hsum, div_lt_div_iff₀ (by positivity) hl2]; nlinarith
    refine ⟨R₁, R₂, hach, hgt, fun hmem => ?_⟩
    have hbar := weighted_barrier_le (h₁ := 1 / 2) (h₂ := 1) (by norm_num) one_ne_zero hmem
    rw [hcoeff] at hbar
    have hgt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hgt
    linarith
  · have hP_le' : P ≤ cert.rowA.E / ((2 * rowAParams.R + 1 : ℕ) : ℝ) := by
      simpa [rowAParams] using hPle
    obtain ⟨R₁, R₂, hach, hsum⟩ := exists_achievable_weighted_eq
      (by norm_num [rowAParams]) (by norm_num [rowAParams]) (by norm_num) cert.rowA hP hP_le'
    simp only [rowAParams, one_pow, inv_one, one_mul] at hach hsum
    have hgt : P / (2 * Real.log 2) < R₁ + R₂ := by
      rw [hsum, div_lt_div_iff₀ (by positivity) hl2]; nlinarith
    refine ⟨R₁, R₂, hach, hgt, fun hmem => ?_⟩
    have hbar := weighted_barrier_le (h₁ := 1) (h₂ := 1) one_ne_zero one_ne_zero hmem
    simp only [one_pow, inv_one, one_mul] at hbar
    have hgt' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hgt
    linarith

/-- **Theorem 2 (`thm:asym`), Strict Inclusion Form** (using BASW 2015 Cor. 2 achievability):
    `{p | InLinearFbRegion h₁ h₂ P p.1 p.2} ⊂ closure {p | IsBcFbAchievable h₁ h₂ P p.1 p.2}`. -/
theorem thm2_strict_subset (basw : BaswLinearFbAchievability)
    {h₁ h₂ P : ℝ} (hsep : ∃ R₁ R₂ : ℝ, IsBcFbAchievable h₁ h₂ P R₁ R₂ ∧ ¬ InLinearFbRegion h₁ h₂ P R₁ R₂) :
    {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2} ⊂
      closure {p : ℝ × ℝ | IsBcFbAchievable h₁ h₂ P p.1 p.2} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨r₁, r₂⟩ hr => basw.subset_closure hr, fun heq => ?_⟩
  obtain ⟨R₁, R₂, hach, hnot⟩ := hsep
  have hmem : (R₁, R₂) ∈ closure {p : ℝ × ℝ | IsBcFbAchievable h₁ h₂ P p.1 p.2} :=
    subset_closure hach
  rw [← heq] at hmem
  exact hnot hmem

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
