import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Uniform

/-!
# Correlated interference genies: Proposition 1 and the outer bounds of Theorems 6 and 9

Everything here is free of Costa's entropy power inequality.  Entropies are in nats:
`f₁(t) = h(b X₁ + √t Z) = H (scl b μ₁) t` and `f₂(t) = h(a X₂ + √t Z) = H (scl a μ₂) t`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge Set
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap)

variable {n : ℕ} {μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- `d = 1 + σ² - 2ρσ`. -/
def dG (s r : ℝ) : ℝ := 1 + s ^ 2 - 2 * r * s
/-- `e = σ²(1-ρ²)/d`. -/
def eG (s r : ℝ) : ℝ := s ^ 2 * (1 - r ^ 2) / dG s r

lemma dG_pos {s r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < dG s r := by
  have : dG s r = (1 - r * s) ^ 2 + (s ^ 2 * (1 - r ^ 2)) := by unfold dG; ring
  have q : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  rcases eq_or_ne s 0 with h | h
  · simp [dG, h]
  · rw [this]; positivity

lemma eG_pos {s r : ℝ} (hs : 0 < s) (hr : r ∈ Ioo (-1 : ℝ) 1) : 0 < eG s r := by
  have q : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  exact div_pos (by positivity) (dG_pos hr)

lemma eG_le {s r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : eG s r ≤ min 1 (s ^ 2) := by
  have d := dG_pos (s := s) hr
  refine le_min ?_ ?_
  · rw [eG, div_le_one d]
    have : dG s r - s ^ 2 * (1 - r ^ 2) = (1 - r * s) ^ 2 := by unfold dG; ring
    nlinarith [sq_nonneg (1 - r * s)]
  · rw [eG, div_le_iff₀ d]
    have : s ^ 2 * dG s r - s ^ 2 * (1 - r ^ 2) = s ^ 2 * (s - r) ^ 2 := by unfold dG; ring
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (s - r))]

lemma h0_eq {t : ℝ} (ht : 0 < t) : h0 n t = h0 n 1 + n / 2 * log t := by
  have := h0_scale (n := n) one_pos ht
  rw [div_one] at this; linarith

lemma log_sq_half (b : ℝ) : (n : ℝ) / 2 * log (b ^ 2) = n * log |b| := by
  rw [← sq_abs, log_pow]; push_cast; ring

/-- The two universal inequalities for the entropy curves. -/
theorem curve_mono {s t : ℝ} (c : ℝ) (hs : 0 < s) (hst : s ≤ t) (h : Integrable sqn μ₁) :
    0 ≤ H (scl c μ₁) t - H (scl c μ₁) s ∧
      H (scl c μ₁) t - H (scl c μ₁) s ≤ n / 2 * log (t / s) :=
  H_mono_degraded hs hst (scl_sqn c h)

/-- **Proposition 1(a).** -/
theorem genie_bounds {a b P₁ P₂ s r : ℝ} (hb : b ≠ 0) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂)
    (e₁ : ∫ x, sqn x ∂μ₁ ≤ n * P₁) (e₂ : ∫ x, sqn x ∂μ₂ ≤ n * P₂)
    (hs : 0 < s) (hr : r ∈ Ioo (-1 : ℝ) 1) :
    I1 a μ₁ μ₂ ≤ h0 n 1 + n / 2 * log (1 + P₁ + a ^ 2 * P₂) - H (scl a μ₂) 1 ∧
    I1 a μ₁ μ₂ ≤ H (scl b μ₁) (b ^ 2) - h0 n 1 - n / 2 * log (b ^ 2) ∧
    I1 a μ₁ μ₂ ≤ H (scl b μ₁) (b ^ 2 * dG s r) + H (scl a μ₂) (s ^ 2) - H (scl a μ₂) (eG s r) -
      h0 n 1 - n / 2 * log (b ^ 2 * dG s r) := by
  have b2 : 0 < b ^ 2 := by positivity
  have k₂ := scl_sqn a h₂
  have d0 := dG_pos (s := s) hr
  have e0 := eG_pos hs hr
  refine ⟨?_, ?_, ?_⟩
  · have k := H_le one_pos (conv_sqn h₁ k₂) (show 0 ≤ P₁ + a ^ 2 * P₂ by positivity)
      (out_trCov a h₁ h₂ e₁ e₂)
    rw [h0_eq (by positivity), ← add_assoc 1 P₁] at k
    unfold I1; linarith
  · have k := H_submodular one_pos h₁ k₂
    have z := H_scale hb one_pos h₁
    rw [mul_one] at z
    rw [log_sq_half, z]
    unfold I1; linarith
  · have k := H_genie d0 e0 ((s ^ 2 - r * s) / dG s r) h₁ k₂
    have q1 : eG s r + (1 - (s ^ 2 - r * s) / dG s r) ^ 2 * dG s r = 1 := by
      unfold eG; field_simp; unfold dG; ring
    have q2 : eG s r + ((s ^ 2 - r * s) / dG s r) ^ 2 * dG s r = s ^ 2 := by
      unfold eG; field_simp; unfold dG; ring
    have z := H_scale hb d0 h₁
    rw [q1, q2, h0_eq d0] at k
    rw [log_mul b2.ne' d0.ne', mul_add, log_sq_half, z]
    unfold I1; linarith

/-! ### Proposition 1(b) -/

/-- `k φ₁(V₁, V₂)` in nats. -/
def phiN (a b : ℝ) (μ₁ μ₂ : Measure (Vec n)) : ℝ :=
  H (μ₁ ∗ scl a μ₂) 1 - H (scl a μ₂) 1 - H (scl b μ₁) 1 + h0 n 1

/-- Bound on `k φ₁` from the interference genie `a V₂ + W₁`, in terms of the two curves. -/
def interfBound (k j : ℝ) (f₁ f₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ (j * dG p.1 p.2) - f₁ 1 - k / 2 * log (j * dG p.1 p.2) + f₂ (p.1 ^ 2) - f₂ (eG p.1 p.2)

/-- Bound on `k φ₁` from the desired-signal genie `b V₁ + W̃₁`: `t₊ = 1 + σ̃²/j - 2ρ̃σ̃/b`,
`t₋ = 1 - ρ̃²`. -/
def desiredBound (k b : ℝ) (f₁ f₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ (p.1 ^ 2) - f₁ 1 - k / 2 * log (p.1 ^ 2) +
    f₂ (1 + p.1 ^ 2 / b ^ 2 - 2 * p.2 * p.1 / b) - f₂ (1 - p.2 ^ 2)

/-- The parameter map `(σ, ρ) ↦ (σ̃, ρ̃)`. -/
def dualMap (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (√(b ^ 2 * dG p.1 p.2), SignType.sign b * (1 + dG p.1 p.2 - p.1 ^ 2) / (2 * √(dG p.1 p.2)))

/-- **Proposition 1(b).**  The map is a bijection of the two parameter sets, the two families of
bounds agree under it for all curves, and both are upper bounds on `k φ₁`. -/
theorem genie_duality {b : ℝ} (hb : b ≠ 0) :
    BijOn (dualMap b) (Ioi 0 ×ˢ Ioo (-1) 1) (Ioi 0 ×ˢ Ioo (-1) 1) ∧
    (∀ (k : ℝ) (f₁ f₂ : ℝ → ℝ), ∀ p ∈ (Ioi (0 : ℝ)) ×ˢ Ioo (-1 : ℝ) 1,
      desiredBound k b f₁ f₂ (dualMap b p) = interfBound k (b ^ 2) f₁ f₂ p) := by
  have b2 : 0 < b ^ 2 := by positivity
  have sg : (SignType.sign b : ℝ) ^ 2 = 1 := by
    rcases hb.lt_or_gt with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  have sb : (SignType.sign b : ℝ) * |b| = b := sign_mul_abs b
  have ab : |b| ≠ 0 := abs_ne_zero.mpr hb
  -- the values of the transformed parameters
  have val : ∀ p ∈ (Ioi (0 : ℝ)) ×ˢ Ioo (-1 : ℝ) 1,
      (dualMap b p).1 ^ 2 = b ^ 2 * dG p.1 p.2 ∧
      1 + (dualMap b p).1 ^ 2 / b ^ 2 - 2 * (dualMap b p).2 * (dualMap b p).1 / b = p.1 ^ 2 ∧
      1 - (dualMap b p).2 ^ 2 = eG p.1 p.2 := by
    rintro ⟨s, r⟩ ⟨hs, hr⟩
    have d0 := dG_pos (s := s) hr
    have hs : 0 < s := hs
    have w : √(dG s r) ^ 2 = dG s r := sq_sqrt d0.le
    have w0 : √(dG s r) ≠ 0 := (sqrt_pos.mpr d0).ne'
    have q : √(b ^ 2 * dG s r) = |b| * √(dG s r) := by rw [sqrt_mul b2.le, sqrt_sq_eq_abs]
    refine ⟨sq_sqrt (by positivity), ?_, ?_⟩
    · simp only [dualMap]
      rw [sq_sqrt (by positivity), mul_div_cancel_left₀ _ b2.ne', q]
      have : 2 * ((SignType.sign b : ℝ) * (1 + dG s r - s ^ 2) / (2 * √(dG s r))) *
          (|b| * √(dG s r)) / b = ((SignType.sign b : ℝ) * |b|) / b * (1 + dG s r - s ^ 2) := by
        field_simp
      rw [this, sb, div_self hb]; ring
    · simp only [dualMap]
      rw [div_pow, mul_pow, mul_pow, sg, w, eG]
      field_simp
      unfold dG; ring
  refine ⟨⟨?_, ?_, ?_⟩, fun k f₁ f₂ p hp => ?_⟩
  · rintro ⟨s, r⟩ hp
    obtain ⟨-, -, v3⟩ := val _ hp
    have d0 := dG_pos (s := s) hp.2
    have e0 := eG_pos hp.1 hp.2
    refine ⟨sqrt_pos.mpr (by positivity), ?_⟩
    have : (dualMap b (s, r)).2 ^ 2 < 1 := by
      have : 0 < eG s r := e0
      linarith
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp this)
  · rintro ⟨s, r⟩ hp ⟨s', r'⟩ hp' h
    obtain ⟨v1, v2, -⟩ := val _ hp
    obtain ⟨v1', v2', -⟩ := val _ hp'
    rw [h] at v1 v2
    have hs : 0 < s := hp.1
    have hs' : 0 < s' := hp'.1
    have es : s = s' := by
      have : s ^ 2 = s' ^ 2 := v2.symm.trans v2'
      exact (sq_eq_sq₀ hs.le hs'.le).mp this
    subst es
    have : dG s r = dG s r' := mul_left_cancel₀ b2.ne' (v1.symm.trans v1')
    have : r = r' := by
      unfold dG at this
      have : r * s = r' * s := by linarith
      exact mul_right_cancel₀ hs.ne' this
    rw [this]
  · rintro ⟨u, q⟩ ⟨hu, hq⟩
    have hu : 0 < u := hu
    have q1 : 0 < 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
    set c := u / |b| with hc
    have c0 : 0 < c := div_pos hu (abs_pos.mpr hb)
    set S := (c - SignType.sign b * q) ^ 2 + (1 - q ^ 2) with hS
    have S0 : 0 < S := by positivity
    have SS : S = 1 + c ^ 2 - 2 * SignType.sign b * q * c := by
      rw [hS]; linear_combination (q ^ 2) * sg
    set s := √S with hsd
    have s0 : 0 < s := sqrt_pos.mpr S0
    have s2 : s ^ 2 = S := sq_sqrt S0.le
    set r := (1 + S - c ^ 2) / (2 * s) with hrd
    have rs : 2 * r * s = 1 + S - c ^ 2 := by rw [hrd]; field_simp
    have dd : dG s r = c ^ 2 := by unfold dG; rw [s2]; linarith
    have rr : s ^ 2 * (1 - r ^ 2) = c ^ 2 * (1 - q ^ 2) := by
      have : 4 * (s ^ 2 * (1 - r ^ 2)) = 4 * S - (2 * r * s) ^ 2 := by rw [← s2]; ring
      have e : 4 * S - (1 + S - c ^ 2) ^ 2 = 4 * (c ^ 2 * (1 - q ^ 2)) := by
        rw [SS]; linear_combination (-4 * q ^ 2 * c ^ 2) * sg
      rw [rs, e] at this; linarith
    have r1 : r ^ 2 < 1 := by
      have : 0 < s ^ 2 * (1 - r ^ 2) := by rw [rr]; positivity
      have := (mul_pos_iff_of_pos_left (show 0 < s ^ 2 by positivity)).1 this
      linarith
    refine ⟨(s, r), ⟨s0, abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp r1)⟩, ?_⟩
    have bc : b ^ 2 * c ^ 2 = u ^ 2 := by rw [hc, div_pow, sq_abs]; field_simp
    simp only [dualMap, dd, s2, bc, sqrt_sq hu.le, sqrt_sq c0.le, Prod.mk.injEq, true_and]
    rw [SS, div_eq_iff (by positivity)]
    linear_combination (2 * q * c) * sg
  · obtain ⟨v1, v2, v3⟩ := val p hp
    unfold desiredBound interfBound
    rw [v2, v3, v1]

/-- Both genie families bound the entropy functional. -/
theorem phi_le_genies {a b : ℝ} (hb : b ≠ 0) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂)
    {p : ℝ × ℝ} (hp : p ∈ (Ioi (0 : ℝ)) ×ˢ Ioo (-1 : ℝ) 1) :
    phiN a b μ₁ μ₂ ≤ interfBound n (b ^ 2) (H (scl b μ₁)) (H (scl a μ₂)) p ∧
    phiN a b μ₁ μ₂ ≤ desiredBound n b (H (scl b μ₁)) (H (scl a μ₂)) p := by
  have key : ∀ q ∈ (Ioi (0 : ℝ)) ×ˢ Ioo (-1 : ℝ) 1,
      phiN a b μ₁ μ₂ ≤ interfBound n (b ^ 2) (H (scl b μ₁)) (H (scl a μ₂)) q := by
    rintro ⟨s, r⟩ ⟨hs, hr⟩
    have d0 := dG_pos (s := s) hr
    have k := H_genie d0 (eG_pos hs hr) ((s ^ 2 - r * s) / dG s r) h₁ (scl_sqn a h₂)
    have q1 : eG s r + (1 - (s ^ 2 - r * s) / dG s r) ^ 2 * dG s r = 1 := by
      unfold eG; field_simp; unfold dG; ring
    have q2 : eG s r + ((s ^ 2 - r * s) / dG s r) ^ 2 * dG s r = s ^ 2 := by
      unfold eG; field_simp; unfold dG; ring
    have z := H_scale hb d0 h₁
    have b2 : 0 < b ^ 2 := by positivity
    rw [q1, q2, h0_eq d0] at k
    simp only [phiN, interfBound]
    rw [log_mul b2.ne' d0.ne', mul_add, log_sq_half, z]
    linarith
  obtain ⟨B, E⟩ := genie_duality hb
  refine ⟨key p hp, ?_⟩
  obtain ⟨q, hq, rfl⟩ := B.surjOn hp
  rw [E _ _ _ q hq]
  exact key q hq

/-! ### Theorems 6 and 9, outer bounds -/

section Outer
variable {a b P₁ P₂ : ℝ}

/-- **Theorem 6, `(g, j) = (1/2, 1/4)`.** -/
theorem exact_half_quarter (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : a ^ 2 = 1 / 2)
    (hb : b ^ 2 = 1 / 4) : sumCap a b P₁ P₂ ≤
      1 / 3 * log2 (1 + P₁ + a ^ 2 * P₂) + 1 / 6 * log2 (1 + P₂ + b ^ 2 * P₁) + 1 / 3 := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  refine sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => ?_
  haveI := h.p1
  haveI := h.p2
  have z : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨u1, u2, u3⟩ := genie_bounds (a := a) b0 hP₁ hP₂ h.s1 h.s2 h.e1 h.e2 one_pos z
  obtain ⟨v1, v2, v3⟩ := genie_bounds (a := b) a0 hP₂ hP₁ h.s2 h.s1 h.e2 h.e1 one_pos z
  have d : dG 1 0 = 2 := by norm_num [dG]
  have e : eG 1 0 = 1 / 2 := by norm_num [eG, dG]
  rw [d, e] at u3 v3
  rw [ha] at v2 v3
  rw [hb] at u2 u3
  norm_num at u3 v2 v3
  have l' : log (2⁻¹ : ℝ) = -log 2 := log_inv 2
  have l : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  simp only [l, l'] at u3 v2
  have c := log2_pos'.ne'
  have r : (n : ℝ) * ((1 / 3 * log2 (1 + P₁ + a ^ 2 * P₂) + 1 / 6 * log2 (1 + P₂ + b ^ 2 * P₁) +
      1 / 3) * log 2) = 1 / 3 * (n * log (1 + P₁ + a ^ 2 * P₂)) +
      1 / 6 * (n * log (1 + P₂ + b ^ 2 * P₁)) + 1 / 3 * (n * log 2) := by
    simp only [log2]; field_simp
  rw [r]
  linarith

/-- **Theorem 6, `(g, j) = (1/4, 1/2)`.** -/
theorem exact_quarter_half (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : a ^ 2 = 1 / 4)
    (hb : b ^ 2 = 1 / 2) : sumCap a b P₁ P₂ ≤
      1 / 6 * log2 (1 + P₁ + a ^ 2 * P₂) + 1 / 3 * log2 (1 + P₂ + b ^ 2 * P₁) + 1 / 3 := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  refine sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => ?_
  haveI := h.p1
  haveI := h.p2
  have z : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  obtain ⟨u1, u2, u3⟩ := genie_bounds (a := a) b0 hP₁ hP₂ h.s1 h.s2 h.e1 h.e2 one_pos z
  obtain ⟨v1, v2, v3⟩ := genie_bounds (a := b) a0 hP₂ hP₁ h.s2 h.s1 h.e2 h.e1 one_pos z
  have d : dG 1 0 = 2 := by norm_num [dG]
  have e : eG 1 0 = 1 / 2 := by norm_num [eG, dG]
  rw [d, e] at u3 v3
  rw [ha] at v2 v3
  rw [hb] at u2 u3
  norm_num at u3 u2 v3
  have l' : log (2⁻¹ : ℝ) = -log 2 := log_inv 2
  have l : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
  simp only [l, l'] at v3 u2
  have c := log2_pos'.ne'
  have r : (n : ℝ) * ((1 / 6 * log2 (1 + P₁ + a ^ 2 * P₂) + 1 / 3 * log2 (1 + P₂ + b ^ 2 * P₁) +
      1 / 3) * log 2) = 1 / 6 * (n * log (1 + P₁ + a ^ 2 * P₂)) +
      1 / 3 * (n * log (1 + P₂ + b ^ 2 * P₁)) + 1 / 3 * (n * log 2) := by
    simp only [log2]; field_simp
  rw [r]
  linarith

/-- One interference genie and one DPI term, any correlation. -/
lemma one_genie {n : ℕ} {μ₁ μ₂ : Measure (Vec n)} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (h : Inputs P₁ P₂ μ₁ μ₂) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    2 * (I1 a μ₁ μ₂ + I1 b μ₂ μ₁) ≤
      n / 2 * log (1 + P₁ + a ^ 2 * P₂) + n / 2 * log (1 + P₂ + b ^ 2 * P₁) +
      (H (scl b μ₁) (b ^ 2 * (2 * (1 - r))) - H (scl b μ₁) 1) +
      (H (scl a μ₂) (a ^ 2) - H (scl a μ₂) ((1 + r) / 2)) -
      n / 2 * log (a ^ 2 * (b ^ 2 * (2 * (1 - r)))) := by
  haveI := h.p1
  haveI := h.p2
  obtain ⟨u1, u2, u3⟩ := genie_bounds (a := a) b0 hP₁ hP₂ h.s1 h.s2 h.e1 h.e2 one_pos hr
  obtain ⟨v1, v2, v3⟩ := genie_bounds (a := b) a0 hP₂ hP₁ h.s2 h.s1 h.e2 h.e1 one_pos hr
  have q : 0 < 1 - r := by linarith [hr.2]
  have d : dG 1 r = 2 * (1 - r) := by unfold dG; ring
  have e : eG 1 r = (1 + r) / 2 := by unfold eG; rw [d]; field_simp; ring
  rw [d, e, one_pow] at u3
  rw [log_mul (by positivity) (by positivity)]
  linarith

/-- Two unit-variance genies, any correlations with `j d₁ = e₂` and `g d₂ = e₁`. -/
lemma two_genie {n : ℕ} {μ₁ μ₂ : Measure (Vec n)} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (h : Inputs P₁ P₂ μ₁ μ₂) {r r' : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hr' : r' ∈ Ioo (-1 : ℝ) 1) (m1 : b ^ 2 * (2 * (1 - r)) = (1 + r') / 2)
    (m2 : a ^ 2 * (2 * (1 - r')) = (1 + r) / 2) :
    2 * (I1 a μ₁ μ₂ + I1 b μ₂ μ₁) ≤
      n / 2 * log (1 + P₁ + a ^ 2 * P₂) + n / 2 * log (1 + P₂ + b ^ 2 * P₁) -
      n / 2 * log ((1 + r) / 2 * ((1 + r') / 2)) := by
  haveI := h.p1
  haveI := h.p2
  obtain ⟨u1, u2, u3⟩ := genie_bounds (a := a) b0 hP₁ hP₂ h.s1 h.s2 h.e1 h.e2 one_pos hr
  obtain ⟨v1, v2, v3⟩ := genie_bounds (a := b) a0 hP₂ hP₁ h.s2 h.s1 h.e2 h.e1 one_pos hr'
  have q : 0 < 1 - r := by linarith [hr.2]
  have q' : 0 < 1 - r' := by linarith [hr'.2]
  have w : 0 < 1 + r := by linarith [hr.1]
  have w' : 0 < 1 + r' := by linarith [hr'.1]
  have d (r : ℝ) : dG 1 r = 2 * (1 - r) := by unfold dG; ring
  have e (r : ℝ) (q : 0 < 1 - r) : eG 1 r = (1 + r) / 2 := by
    unfold eG; rw [d]; field_simp; ring
  rw [d, e r q, one_pow, m1] at u3
  rw [d, e r' q', one_pow, m2] at v3
  rw [log_mul (by positivity) (by positivity)]
  linarith

lemma quarter_form (n : ℕ) (x y c : ℝ) :
    (n : ℝ) * ((1 / 4 * (log2 x + log2 y) + 1 / 4 * log2 c) * log 2) =
      n / 4 * log x + n / 4 * log y + n / 4 * log c := by
  have := log2_pos'.ne'
  simp only [log2]; field_simp

/-- **Theorem 9(a).** -/
theorem two_genie_bound (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (hd : (a ^ 2 < 1 / 4 ∧ b ^ 2 < 1 / 4) ∨ (1 / 4 < a ^ 2 ∧ 1 / 4 < b ^ 2)) :
    sumCap a b P₁ P₂ ≤
      1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) + log2 (1 + P₂ + b ^ 2 * P₁)) +
      1 / 4 * log2 ((1 - 16 * a ^ 2 * b ^ 2) ^ 2 /
        (16 * a ^ 2 * b ^ 2 * (1 - 4 * a ^ 2) * (1 - 4 * b ^ 2))) := by
  have g0 : 0 < a ^ 2 := by positivity
  have j0 : 0 < b ^ 2 := by positivity
  refine sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => ?_
  rw [quarter_form]
  set g := a ^ 2 with hg
  set j := b ^ 2 with hj
  have E : ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ (1 - 16 * g * j) * u = 1 - 4 * g ∧
      (1 - 16 * g * j) * v = 1 - 4 * j ∧ 1 - 16 * g * j ≠ 0 := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have D : 0 < 1 - 16 * g * j := by nlinarith
      refine ⟨(1 - 4 * g) / (1 - 16 * g * j), (1 - 4 * j) / (1 - 16 * g * j),
        div_pos (by linarith) D, (div_lt_one D).mpr (by nlinarith), div_pos (by linarith) D,
        (div_lt_one D).mpr (by nlinarith), mul_div_cancel₀ _ D.ne', mul_div_cancel₀ _ D.ne', D.ne'⟩
    · have D : 1 - 16 * g * j < 0 := by nlinarith
      refine ⟨(1 - 4 * g) / (1 - 16 * g * j), (1 - 4 * j) / (1 - 16 * g * j),
        div_pos_of_neg_of_neg (by linarith) D, (div_lt_one_of_neg D).mpr (by nlinarith),
        div_pos_of_neg_of_neg (by linarith) D, (div_lt_one_of_neg D).mpr (by nlinarith),
        mul_div_cancel₀ _ D.ne, mul_div_cancel₀ _ D.ne, D.ne⟩
  obtain ⟨u, v, u0, u1, v0, v1, eu, ev, D⟩ := E
  have m1 : 1 - u = 4 * g * v := by
    apply mul_left_cancel₀ D; linear_combination (-1) * eu - 4 * g * ev
  have m2 : 1 - v = 4 * j * u := by
    apply mul_left_cancel₀ D; linear_combination (-1) * ev - 4 * j * eu
  have k := two_genie hP₁ hP₂ a0 b0 h (r := 1 - 2 * u) (r' := 1 - 2 * v)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  have c : log ((1 - 16 * g * j) ^ 2 / (16 * g * j * (1 - 4 * g) * (1 - 4 * j))) =
      -log ((1 + (1 - 2 * u)) / 2 * ((1 + (1 - 2 * v)) / 2)) := by
    rw [← log_inv]; congr 1
    rw [show (1 + (1 - 2 * u)) / 2 = 4 * g * v by linarith,
      show (1 + (1 - 2 * v)) / 2 = 4 * j * u by linarith, ← eu, ← ev]
    field_simp
    ring
  rw [c]
  linarith

/-- **Theorem 9(a), symmetric gains, all of `(0,1)` (indeed all `g > 0`).** -/
theorem two_genie_symmetric (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) {g : ℝ} (g0 : 0 < g) (ha : a ^ 2 = g)
    (hb : b ^ 2 = g) : sumCap a b P₁ P₂ ≤
      1 / 4 * (log2 (1 + P₁ + g * P₂) + log2 (1 + P₂ + g * P₁)) +
      1 / 2 * log2 (1 + 1 / (4 * g)) := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha; linarith
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb; linarith
  refine sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => ?_
  have p : 0 < 4 * g + 1 := by positivity
  have hr : (4 * g - 1) / (4 * g + 1) ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by rw [lt_div_iff₀ p]; linarith, by rw [div_lt_one p]; linarith⟩
  have m : g * (2 * (1 - (4 * g - 1) / (4 * g + 1))) = (1 + (4 * g - 1) / (4 * g + 1)) / 2 := by
    field_simp; ring
  have k := two_genie hP₁ hP₂ a0 b0 h hr hr (by rw [hb]; exact m) (by rw [ha]; exact m)
  have e : (1 + (4 * g - 1) / (4 * g + 1)) / 2 * ((1 + (4 * g - 1) / (4 * g + 1)) / 2) =
      ((1 + 1 / (4 * g)) ^ 2)⁻¹ := by field_simp; ring
  rw [e, log_inv, log_pow, ha, hb] at k
  have c := log2_pos'.ne'
  have R : (n : ℝ) * ((1 / 4 * (log2 (1 + P₁ + g * P₂) + log2 (1 + P₂ + g * P₁)) +
      1 / 2 * log2 (1 + 1 / (4 * g))) * log 2) = n / 4 * log (1 + P₁ + g * P₂) +
      n / 4 * log (1 + P₂ + g * P₁) + n / 2 * log (1 + 1 / (4 * g)) := by
    simp only [log2]; field_simp
  rw [R]
  push_cast at k
  linarith

/-- **Theorem 6, `(1/2, 1/2)` and `(1/4, 1/4)`.** -/
theorem exact_quarter_quarter (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : a ^ 2 = 1 / 4)
    (hb : b ^ 2 = 1 / 4) : sumCap a b P₁ P₂ ≤
      1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) + log2 (1 + P₂ + b ^ 2 * P₁)) + 1 / 2 := by
  have k := two_genie_symmetric hP₁ hP₂ (by norm_num) ha hb
  have : log2 (1 + 1 / (4 * (1 / 4))) = 1 := by
    norm_num [log2, log2_pos'.ne']
  rw [this] at k
  rw [ha, hb]; linarith

/-- The constant of Theorem 9(b). -/
def delta1g (g j : ℝ) : ℝ :=
  if 1 ≤ 4 * j * (1 - g) then 1 / 4 * log2 (1 / g)
  else if 1 / 4 < j then 1 / 4 * log2 (min (1 / (4 * g * j * (1 - g))) (4 * j / (4 * j - 1)))
  else 1 / 4 * log2 (1 / (4 * g * j * (1 - g)))

lemma one_genie_block {n : ℕ} {μ₁ μ₂ : Measure (Vec n)} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (h : Inputs P₁ P₂ μ₁ μ₂) (g1 : a ^ 2 < 1) :
    I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ n * ((1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) +
      log2 (1 + P₂ + b ^ 2 * P₁)) + delta1g (a ^ 2) (b ^ 2)) * log 2) := by
  haveI := h.p1
  haveI := h.p2
  have g0 : 0 < a ^ 2 := by positivity
  have j0 : 0 < b ^ 2 := by positivity
  have K := fun r (hr : r ∈ Ioo (-1 : ℝ) 1) => one_genie hP₁ hP₂ a0 b0 h hr
  have m1 := fun s t (hs : 0 < s) (hst : s ≤ t) => curve_mono b hs hst h.s1
  have m2 := fun s t (hs : 0 < s) (hst : s ≤ t) => curve_mono a hs hst h.s2
  set g := a ^ 2 with hg
  set j := b ^ 2 with hj
  -- choice `ρ = 1 - 1/(2j)`
  have A (hj4 : 1 / 4 < j) : 2 * (I1 a μ₁ μ₂ + I1 b μ₂ μ₁) ≤
      n / 2 * log (1 + P₁ + g * P₂) + n / 2 * log (1 + P₂ + j * P₁) +
      (H (scl a μ₂) g - H (scl a μ₂) (1 - 1 / (4 * j))) - n / 2 * log g := by
    have i2 : 1 / (2 * j) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have i1 : 0 < 1 / (2 * j) := by positivity
    have k := K (1 - 1 / (2 * j)) ⟨by linarith, by linarith⟩
    rw [show j * (2 * (1 - (1 - 1 / (2 * j)))) = 1 by field_simp; ring,
      show (1 + (1 - 1 / (2 * j))) / 2 = 1 - 1 / (4 * j) by field_simp; ring, mul_one] at k
    linarith
  -- choice `ρ = 2g - 1`
  have B (h4 : 4 * j * (1 - g) < 1) : 2 * (I1 a μ₁ μ₂ + I1 b μ₂ μ₁) ≤
      n / 2 * log (1 + P₁ + g * P₂) + n / 2 * log (1 + P₂ + j * P₁) +
      n / 2 * log (1 / (4 * g * j * (1 - g))) := by
    have q : 0 < 1 - g := by linarith
    have k := K (2 * g - 1) ⟨by linarith, by linarith⟩
    rw [show j * (2 * (1 - (2 * g - 1))) = 4 * j * (1 - g) by ring,
      show (1 + (2 * g - 1)) / 2 = g by ring] at k
    have m := (m1 _ 1 (by positivity) h4.le).1
    rw [one_div, log_inv, show 4 * g * j * (1 - g) = g * (4 * j * (1 - g)) by ring]
    linarith
  unfold delta1g
  split_ifs with c1 c2
  · rw [quarter_form, one_div, log_inv]
    have hj4 : 1 / 4 < j := by nlinarith
    have k := A hj4
    have : g ≤ 1 - 1 / (4 * j) := by
      rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith
    have m := (m2 _ _ g0 this).1
    linarith
  · rw [quarter_form]
    rw [not_le] at c1
    rcases min_choice (1 / (4 * g * j * (1 - g))) (4 * j / (4 * j - 1)) with e | e <;> rw [e]
    · linarith [B c1]
    · have k := A c2
      have e0 : 0 < 1 - 1 / (4 * j) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have : 1 - 1 / (4 * j) ≤ g := by
        rw [sub_le_comm, le_div_iff₀ (by positivity)]; linarith
      have m := (m2 _ _ e0 this).2
      rw [log_div g0.ne' e0.ne'] at m
      have : 4 * j / (4 * j - 1) = (1 - 1 / (4 * j))⁻¹ := by field_simp
      rw [this, log_inv]
      linarith
  · rw [quarter_form]
    rw [not_le] at c1
    linarith [B c1]

/-- **Theorem 9(b)** and its mirror. -/
theorem one_genie_bound (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (a0 : a ≠ 0) (b0 : b ≠ 0)
    (g1 : a ^ 2 < 1) (j1 : b ^ 2 < 1) :
    sumCap a b P₁ P₂ ≤ 1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) + log2 (1 + P₂ + b ^ 2 * P₁)) +
      delta1g (a ^ 2) (b ^ 2) ∧
    sumCap a b P₁ P₂ ≤ 1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) + log2 (1 + P₂ + b ^ 2 * P₁)) +
      delta1g (b ^ 2) (a ^ 2) := by
  refine ⟨sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => one_genie_block hP₁ hP₂ a0 b0 h g1,
    sumCap_le hP₁ hP₂ fun n _ μ₁ μ₂ h => ?_⟩
  have h' : Inputs P₂ P₁ μ₂ μ₁ := ⟨h.p2, h.p1, h.s2, h.s1, h.e2, h.e1⟩
  have := one_genie_block hP₂ hP₁ b0 a0 h' j1
  rw [add_comm (I1 a μ₁ μ₂), add_comm (log2 (1 + P₁ + a ^ 2 * P₂))]
  exact this

/-- **Theorem 6, `(g, j) = (1/2, 1/2)`.** -/
theorem exact_half_half (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ha : a ^ 2 = 1 / 2)
    (hb : b ^ 2 = 1 / 2) : sumCap a b P₁ P₂ ≤
      1 / 4 * (log2 (1 + P₁ + a ^ 2 * P₂) + log2 (1 + P₂ + b ^ 2 * P₁)) + 1 / 4 := by
  have a0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have b0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have k := (one_genie_bound hP₁ hP₂ a0 b0 (by rw [ha]; norm_num) (by rw [hb]; norm_num)).1
  have : delta1g (a ^ 2) (b ^ 2) = 1 / 4 := by
    rw [ha, hb]
    norm_num [delta1g, log2, log2_pos'.ne']
  rwa [this] at k

end Outer

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
