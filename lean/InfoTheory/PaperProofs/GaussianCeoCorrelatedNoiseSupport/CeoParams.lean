import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 1: the regression reduction (algebraic part)

CEO parameters: signal variance `s`, noise variances `u ≤ v`, noise correlation `ρ`,
`k = ρ √(u v)`.  We prove the covariance algebra behind the orthogonal decomposition, the
expression of `E[X | Y₁, Y₂]` as a multiple of `T = A + σ c B`, and the invariants of the two
difference regimes.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `k = ρ √(u v)`. -/
def ceoK (u v ρ : ℝ) : ℝ := ρ * √(u * v)

/-- `Δ = s H + u v - k²` with `H = u + v - 2k`; equals `det Σ_Y`. -/
def ceoDelta (s u v ρ : ℝ) : ℝ := s * (u + v - 2 * ceoK u v ρ) + (u * v - ceoK u v ρ ^ 2)

/-- Normalized correlation `r = |s + k| / √((s+u)(s+v))`. -/
def ceoR (s u v ρ : ℝ) : ℝ := |s + ceoK u v ρ| / √((s + u) * (s + v))

/-- Normalized weight `c = |u - k| / (v - k) · √((s+v)/(s+u))`. -/
def ceoC (s u v ρ : ℝ) : ℝ := |u - ceoK u v ρ| / (v - ceoK u v ρ) * √((s + v) / (s + u))

/-- MMSE of `X` given `(Y₁, Y₂)`. -/
def ceoD0 (s u v ρ : ℝ) : ℝ := s * (u * v - ceoK u v ρ ^ 2) / ceoDelta s u v ρ

section basic

variable {s u v ρ : ℝ}

lemma ceoK_sq (hu : 0 ≤ u) (hv : 0 ≤ v) : ceoK u v ρ ^ 2 = ρ ^ 2 * (u * v) := by
  unfold ceoK; rw [mul_pow, Real.sq_sqrt (mul_nonneg hu hv)]

lemma ceo_uv_sub_k2 (hu : 0 < u) (hv : 0 < v) (hρ : |ρ| < 1) :
    0 < u * v - ceoK u v ρ ^ 2 := by
  rw [ceoK_sq hu.le hv.le]
  have : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have := mul_pos hu hv
  nlinarith

lemma ceo_k_lt_v (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) : ceoK u v ρ < v := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hs : √(u * v) ≤ v := by
    rw [Real.sqrt_le_left hv.le]; nlinarith
  have hs0 : 0 ≤ √(u * v) := Real.sqrt_nonneg _
  unfold ceoK
  have : ρ * √(u * v) ≤ |ρ| * √(u * v) := mul_le_mul_of_nonneg_right (le_abs_self ρ) hs0
  have h2 : |ρ| * √(u * v) < v := by
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; linarith
    · calc |ρ| * √(u * v) < 1 * √(u * v) := mul_lt_mul_of_pos_right hρ h
        _ ≤ v := by linarith
  linarith

lemma ceo_H_pos (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) :
    0 < u + v - 2 * ceoK u v ρ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h1 := ceo_uv_sub_k2 hu hv hρ
  have h2 := ceo_k_lt_v hu huv hρ
  -- (u + v - 2k) * (v - k)... use (u - k)(v - k) + (v-k)^2 ≥ ... ; direct: u + v ≥ 2√(uv) > 2k
  have hk : ceoK u v ρ < √(u * v) := by
    unfold ceoK
    have hs : 0 < √(u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
    calc ρ * √(u * v) ≤ |ρ| * √(u * v) := mul_le_mul_of_nonneg_right (le_abs_self ρ) hs.le
      _ < 1 * √(u * v) := mul_lt_mul_of_pos_right hρ hs
      _ = √(u * v) := one_mul _
  have hamgm : 2 * √(u * v) ≤ u + v := by
    have := Real.sq_sqrt (mul_nonneg hu.le hv.le)
    nlinarith [sq_nonneg (√u - √v), Real.sq_sqrt hu.le, Real.sq_sqrt hv.le,
      Real.sqrt_mul hu.le v, sq_nonneg (u - v), Real.sqrt_nonneg (u * v)]
  linarith

lemma ceoDelta_pos (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) :
    0 < ceoDelta s u v ρ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  unfold ceoDelta
  have := mul_pos hs (ceo_H_pos hu huv hρ)
  have := ceo_uv_sub_k2 hu hv hρ
  linarith

/-- `det Σ_Y = Δ`. -/
lemma ceoDelta_eq_det : ceoDelta s u v ρ =
    (s + u) * (s + v) - (s + ceoK u v ρ) ^ 2 := by
  unfold ceoDelta; ring

/-- `Σ_Y · (s/Δ)(v - k, u - k)ᵀ = (s, s)ᵀ`: the LMMSE weights of the orthogonal decomposition. -/
lemma ceo_lmmse_weights (hΔ : ceoDelta s u v ρ ≠ 0) :
    (s + u) * (s / ceoDelta s u v ρ * (v - ceoK u v ρ)) +
        (s + ceoK u v ρ) * (s / ceoDelta s u v ρ * (u - ceoK u v ρ)) = s ∧
      (s + ceoK u v ρ) * (s / ceoDelta s u v ρ * (v - ceoK u v ρ)) +
        (s + v) * (s / ceoDelta s u v ρ * (u - ceoK u v ρ)) = s := by
  constructor <;> (field_simp; unfold ceoDelta; ring)

/-- `D₀ = s - (s/Δ)[(v - k) s + (u - k) s] = s (u v - k²)/Δ`. -/
lemma ceoD0_eq (hΔ : ceoDelta s u v ρ ≠ 0) :
    s - (s / ceoDelta s u v ρ * (v - ceoK u v ρ) * s +
      s / ceoDelta s u v ρ * (u - ceoK u v ρ) * s) = ceoD0 s u v ρ := by
  unfold ceoD0; field_simp; unfold ceoDelta; ring

lemma ceoD0_pos (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) :
    0 < ceoD0 s u v ρ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  unfold ceoD0
  exact div_pos (mul_pos hs (ceo_uv_sub_k2 hu hv hρ)) (ceoDelta_pos hs hu huv hρ)

lemma ceoD0_lt_s (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) :
    ceoD0 s u v ρ < s := by
  unfold ceoD0
  rw [div_lt_iff₀ (ceoDelta_pos hs hu huv hρ)]
  unfold ceoDelta
  have := mul_pos (mul_pos hs hs) (ceo_H_pos hu huv hρ)
  nlinarith

/-- `r ∈ [0, 1)`. -/
lemma ceoR_lt_one (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1) :
    0 ≤ ceoR s u v ρ ∧ ceoR s u v ρ < 1 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hP : 0 < (s + u) * (s + v) := by positivity
  refine ⟨by unfold ceoR; positivity, ?_⟩
  unfold ceoR
  rw [div_lt_one (Real.sqrt_pos.mpr hP), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  have := ceoDelta_pos hs hu huv hρ
  rw [ceoDelta_eq_det] at this; linarith

/-- `r²` is rational in the parameters. -/
lemma ceoR_sq (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    ceoR s u v ρ ^ 2 = (s + ceoK u v ρ) ^ 2 / ((s + u) * (s + v)) := by
  unfold ceoR
  rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- `c²` is rational in the parameters. -/
lemma ceoC_sq (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    ceoC s u v ρ ^ 2 = (u - ceoK u v ρ) ^ 2 / (v - ceoK u v ρ) ^ 2 * ((s + v) / (s + u)) := by
  unfold ceoC
  rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- The posterior mean `E[X | Y]` equals `a (A + σ c B)` with `A = Y₁/√(s+u)`,
`B = σ₊ Y₂/√(s+v)`, `σ = σ₊ sgn(u-k)`, `a = s (v-k) √(s+u)/Δ`. -/
lemma ceo_posterior_mean_eq (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (σp σm : ℝ) (hσp : σp ^ 2 = 1) (hσm : σm * |u - ceoK u v ρ| = u - ceoK u v ρ)
    (y₁ y₂ : ℝ) :
    s / ceoDelta s u v ρ * ((v - ceoK u v ρ) * y₁ + (u - ceoK u v ρ) * y₂) =
      (s * (v - ceoK u v ρ) * √(s + u) / ceoDelta s u v ρ) *
        (y₁ / √(s + u) + (σp * σm) * ceoC s u v ρ * (σp * y₂ / √(s + v))) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hΔ := (ceoDelta_pos hs hu huv hρ).ne'
  have h1 : 0 < √(s + u) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < √(s + v) := Real.sqrt_pos.mpr (by linarith)
  unfold ceoC
  rw [Real.sqrt_div' _ (by linarith : 0 ≤ s + u)]
  have e : σp * σm * (|u - ceoK u v ρ| / (v - ceoK u v ρ) * (√(s + v) / √(s + u))) *
      (σp * y₂ / √(s + v)) = σp ^ 2 * (σm * |u - ceoK u v ρ|) * y₂ /
        ((v - ceoK u v ρ) * √(s + u)) := by
    field_simp
  rw [e, hσp, hσm]
  field_simp
  try ring

end basic

/-! ### Positive-`ρ` difference regime -/

section pos

variable {s u v ρ : ℝ}

/-- `r - c = Δ / ((v - k) √((s+u)(s+v)))` when `k > u` and `s + k > 0`. -/
lemma ceo_r_sub_c_pos (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hku : u < ceoK u v ρ) :
    ceoR s u v ρ - ceoC s u v ρ =
      ceoDelta s u v ρ / ((v - ceoK u v ρ) * √((s + u) * (s + v))) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hsk : 0 < s + ceoK u v ρ := by linarith
  unfold ceoR ceoC
  rw [abs_of_pos hsk, abs_of_neg (by linarith : u - ceoK u v ρ < 0),
    Real.sqrt_div' _ (by linarith : 0 ≤ s + u),
    Real.sqrt_mul (by linarith : 0 ≤ s + u)]
  have h1 : 0 < √(s + u) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < √(s + v) := Real.sqrt_pos.mpr (by linarith)
  have hsq : √(s + v) * √(s + v) = s + v := Real.mul_self_sqrt (by linarith)
  field_simp
  unfold ceoDelta
  nlinarith [hsq]

theorem ceo_pos_regime (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hku : u < ceoK u v ρ) :
    0 < ceoC s u v ρ ∧ ceoC s u v ρ < ceoR s u v ρ ∧ ceoR s u v ρ < 1 ∧
      ceoR s u v ρ * ceoC s u v ρ =
        (ceoK u v ρ - u) / (v - ceoK u v ρ) * (1 + (ceoK u v ρ - u) / (s + u)) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hc : 0 < ceoC s u v ρ := by
    unfold ceoC
    have : 0 < |u - ceoK u v ρ| := abs_pos.mpr (by linarith)
    have : 0 < √((s + v) / (s + u)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hrc := ceo_r_sub_c_pos hs hu huv hρ hku
  have hpos : 0 < ceoDelta s u v ρ / ((v - ceoK u v ρ) * √((s + u) * (s + v))) := by
    have := ceoDelta_pos hs hu huv hρ
    have : 0 < √((s + u) * (s + v)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨hc, by linarith, (ceoR_lt_one hs hu huv hρ).2, ?_⟩
  have hsk : 0 < s + ceoK u v ρ := by linarith
  unfold ceoR ceoC
  rw [abs_of_pos hsk, abs_of_neg (by linarith : u - ceoK u v ρ < 0),
    Real.sqrt_div' _ (by linarith : 0 ≤ s + u),
    Real.sqrt_mul (by linarith : 0 ≤ s + u)]
  have h1 : 0 < √(s + u) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < √(s + v) := Real.sqrt_pos.mpr (by linarith)
  have hsq : √(s + u) * √(s + u) = s + u := Real.mul_self_sqrt (by linarith)
  field_simp
  rw [show √(s + u) ^ 2 = s + u from Real.sq_sqrt (by linarith)]
  ring

/-- `rc < ρ²` in the positive difference regime. -/
theorem ceo_pos_rc_lt (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hρ0 : 0 < ρ) (hku : u < ceoK u v ρ) :
    ceoR s u v ρ * ceoC s u v ρ < ρ ^ 2 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  rw [(ceo_pos_regime hs hu huv hρ hku).2.2.2]
  -- `(k-u)/(v-k) (1 + (k-u)/(s+u)) < (k-u)/(v-k) (1 + (k-u)/u) = k(k-u)/(u(v-k)) ≤ ρ²`
  have hku' : 0 < ceoK u v ρ - u := by linarith
  have hstep : (ceoK u v ρ - u) / (v - ceoK u v ρ) * (1 + (ceoK u v ρ - u) / (s + u)) <
      (ceoK u v ρ - u) / (v - ceoK u v ρ) * (1 + (ceoK u v ρ - u) / u) := by
    apply mul_lt_mul_of_pos_left _ (div_pos hku' hvk)
    have : (ceoK u v ρ - u) / (s + u) < (ceoK u v ρ - u) / u :=
      div_lt_div_of_pos_left hku' hu (by linarith)
    linarith
  have hk2 := ceoK_sq (ρ := ρ) hu.le hv.le
  have hk0 : 0 < ceoK u v ρ := by linarith
  have hρ1 : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  calc _ < _ := hstep
    _ = ceoK u v ρ * (ceoK u v ρ - u) / (u * (v - ceoK u v ρ)) := by
        field_simp; ring
    _ ≤ ρ ^ 2 := by
        rw [div_le_iff₀ (mul_pos hu hvk)]
        nlinarith [mul_pos hk0 hu]

/-- `rc` is strictly decreasing in `s` in the positive difference regime. -/
theorem ceo_pos_rc_antitone (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hku : u < ceoK u v ρ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ < s₂) :
    ceoR s₂ u v ρ * ceoC s₂ u v ρ < ceoR s₁ u v ρ * ceoC s₁ u v ρ := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hku' : 0 < ceoK u v ρ - u := by linarith
  rw [(ceo_pos_regime (by linarith) hu huv hρ hku).2.2.2,
    (ceo_pos_regime hs₁ hu huv hρ hku).2.2.2]
  apply mul_lt_mul_of_pos_left _ (div_pos hku' hvk)
  have : (ceoK u v ρ - u) / (s₂ + u) < (ceoK u v ρ - u) / (s₁ + u) :=
    div_lt_div_of_pos_left hku' (by linarith) (by linarith)
  linarith

end pos

/-! ### Negative-`ρ` difference regime -/

section neg

variable {s u v ρ : ℝ}

theorem ceo_neg_regime (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hρ : |ρ| < 1)
    (hρ0 : ρ < 0) (hsk : s + ceoK u v ρ < 0) :
    0 < ceoR s u v ρ ∧ ceoR s u v ρ < |ρ| ∧ ceoR s u v ρ < ceoC s u v ρ ∧
      ceoC s u v ρ ≤ 1 ∧
      ceoC s u v ρ - ceoR s u v ρ =
        ceoDelta s u v ρ / ((v - ceoK u v ρ) * √((s + u) * (s + v))) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvk : 0 < v - ceoK u v ρ := sub_pos.mpr (ceo_k_lt_v hu huv hρ)
  have hk0 : ceoK u v ρ < 0 := by linarith
  have huk : 0 < u - ceoK u v ρ := by linarith
  have h1 : 0 < √(s + u) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < √(s + v) := Real.sqrt_pos.mpr (by linarith)
  have hsq1 : √(s + u) * √(s + u) = s + u := Real.mul_self_sqrt (by linarith)
  have hsq2 : √(s + v) * √(s + v) = s + v := Real.mul_self_sqrt (by linarith)
  have hdiff : ceoC s u v ρ - ceoR s u v ρ =
      ceoDelta s u v ρ / ((v - ceoK u v ρ) * √((s + u) * (s + v))) := by
    unfold ceoR ceoC
    rw [abs_of_neg hsk, abs_of_pos huk, Real.sqrt_div' _ (by linarith : 0 ≤ s + u),
      Real.sqrt_mul (by linarith : 0 ≤ s + u)]
    field_simp
    unfold ceoDelta
    nlinarith [hsq2]
  have hpos : 0 < ceoDelta s u v ρ / ((v - ceoK u v ρ) * √((s + u) * (s + v))) := by
    have := ceoDelta_pos hs hu huv hρ
    have : 0 < √((s + u) * (s + v)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hr0 : 0 < ceoR s u v ρ := by
    unfold ceoR
    have : 0 < |s + ceoK u v ρ| := abs_pos.mpr hsk.ne
    have : 0 < √((s + u) * (s + v)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  -- `r < |ρ|`
  have hruv : √(u * v) < √((s + u) * (s + v)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsuv : 0 < √(u * v) := Real.sqrt_pos.mpr (by positivity)
  have hrt : ceoR s u v ρ < |ρ| := by
    unfold ceoR
    rw [abs_of_neg hsk, div_lt_iff₀ (by linarith), abs_of_neg hρ0]
    unfold ceoK at hsk ⊢
    have : -ρ * √(u * v) < -ρ * √((s + u) * (s + v)) :=
      mul_lt_mul_of_pos_left hruv (by linarith)
    linarith
  -- `c ≤ 1`: `c² = (u-k)²(s+v) / ((v-k)²(s+u)) ≤ 1`
  have hc1 : ceoC s u v ρ ≤ 1 := by
    have hc0 : 0 ≤ ceoC s u v ρ := by unfold ceoC; positivity
    have hcsq := ceoC_sq (ρ := ρ) hs hu hv
    have key : (u - ceoK u v ρ) ^ 2 * (s + v) ≤ (v - ceoK u v ρ) ^ 2 * (s + u) := by
      -- with `t = -ρ`, `√u = a`, `√v = b`: `k = -t a b`
      set a := √u
      set b := √v
      have ha : a * a = u := Real.mul_self_sqrt hu.le
      have hb : b * b = v := Real.mul_self_sqrt hv.le
      have ha0 : 0 < a := Real.sqrt_pos.mpr hu
      have hab : a ≤ b := Real.sqrt_le_sqrt huv
      have hk : ceoK u v ρ = ρ * (a * b) := by
        unfold ceoK; rw [Real.sqrt_mul hu.le]
      rw [hk, ← ha, ← hb]
      have ht0 : 0 < -ρ := by linarith
      have ht1 : -ρ < 1 := by rw [abs_of_neg hρ0] at hρ; linarith
      -- `u - k = a (a + t b)`, `v - k = b (b + t a)`;
      -- need `a² (a + tb)² (s + b²) ≤ b² (b + ta)² (s + a²)`.
      have hA : a * (a + -ρ * b) ≤ b * (b + -ρ * a) := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr hab)]
      have hA0 : 0 ≤ a * (a + -ρ * b) := by positivity
      have hP : (a * (a + -ρ * b)) ^ 2 * (s + b * b) ≤ (b * (b + -ρ * a)) ^ 2 * (s + a * a) := by
        -- `(a + tb)² b²... `; use `(a+tb) ≤ (b + ta)` and `a² (s + b²) ≤ b² (s + a²)`
        have hB : a + -ρ * b ≤ b + -ρ * a := by nlinarith
        have hB0 : 0 ≤ a + -ρ * b := by positivity
        have hC : a ^ 2 * (s + b * b) ≤ b ^ 2 * (s + a * a) := by nlinarith
        have hD : (a + -ρ * b) ^ 2 ≤ (b + -ρ * a) ^ 2 := pow_le_pow_left₀ hB0 hB 2
        calc (a * (a + -ρ * b)) ^ 2 * (s + b * b) = (a + -ρ * b) ^ 2 * (a ^ 2 * (s + b * b)) := by
              ring
          _ ≤ (b + -ρ * a) ^ 2 * (b ^ 2 * (s + a * a)) :=
              mul_le_mul hD hC (by positivity) (by positivity)
          _ = (b * (b + -ρ * a)) ^ 2 * (s + a * a) := by ring
      have e1 : a * a - ρ * (a * b) = a * (a + -ρ * b) := by ring
      have e2 : b * b - ρ * (a * b) = b * (b + -ρ * a) := by ring
      rw [e1, e2]; exact hP
    have hsq : ceoC s u v ρ ^ 2 ≤ 1 := by
      rw [hcsq, div_mul_div_comm, div_le_one (by positivity)]
      linarith
    nlinarith
  exact ⟨hr0, hrt, by linarith, hc1, hdiff⟩

end neg

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
