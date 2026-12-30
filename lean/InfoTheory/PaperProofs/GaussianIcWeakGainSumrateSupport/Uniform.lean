import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Costa

/-!
# Theorems 1 and 2: paired SNR-degradation outer bounds
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open MeasureTheory ProbabilityTheory Real InfoTheory.Bridge InformationTheory Set
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero
  zero_achievable)

variable {n : ℕ} {μ ν μ₁ μ₂ : Measure (Vec n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

lemma H_scl_abs (c : ℝ) (h : Integrable sqn μ) : H (scl |c| μ) 1 = H (scl c μ) 1 := by
  rcases abs_choice c with e | e
  · rw [e]
  · have k := H_scale (c := -1) (t := 1) (by norm_num) one_pos (scl_sqn c h)
    rw [scl_scl, neg_one_mul, neg_one_sq, one_mul] at k
    rw [e, k]; simp

/-- Exact subadditivity of the output information at every degraded SNR. -/
lemma F_subadd (hn : 0 < n) (a : ℝ) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) {t : ℝ}
    (ht : 0 ≤ t) : F (μ₁ ∗ scl a μ₂) t ≤ F μ₁ t + F μ₂ (a ^ 2 * t) := by
  have n0 : (0 : ℝ) < n := by positivity
  have k := H_submodular one_pos (scl_sqn √t h₁) (scl_sqn (√t * a) h₂)
  have e : √(a ^ 2 * t) = |√t * a| := by
    rw [sqrt_mul (sq_nonneg a), sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg t), mul_comm]
  rw [F_eq (conv_sqn h₁ (scl_sqn a h₂)), F_eq h₁, F_eq h₂, scl_conv, scl_scl, e, H_scl_abs _ h₂,
    ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos n0 log2_pos').le

lemma I_eq_F (hn : 0 < n) (a b : ℝ) (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂) :
    I1 a μ₁ μ₂ + I1 b μ₂ μ₁ = n * ((F (μ₁ ∗ scl a μ₂) 1 + F (μ₂ ∗ scl b μ₁) 1 -
      F μ₁ (b ^ 2) - F μ₂ (a ^ 2)) * log 2) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have l := log2_pos'.ne'
  rw [F_eq (conv_sqn h₁ (scl_sqn a h₂)), F_eq (conv_sqn h₂ (scl_sqn b h₁)), F_eq h₁, F_eq h₂,
    sqrt_one, scl_one, scl_one, sqrt_sq_eq_abs, sqrt_sq_eq_abs, H_scl_abs _ h₁, H_scl_abs _ h₂,
    I1, I1]
  field_simp
  ring

lemma out_trCov (a : ℝ) {P₁ P₂ : ℝ} (h₁ : Integrable sqn μ₁) (h₂ : Integrable sqn μ₂)
    (e₁ : ∫ x, sqn x ∂μ₁ ≤ n * P₁) (e₂ : ∫ x, sqn x ∂μ₂ ≤ n * P₂) :
    trCov (μ₁ ∗ scl a μ₂) ≤ n * (P₁ + a ^ 2 * P₂) := by
  rw [trCov_conv h₁ (scl_sqn a h₂), trCov_scl h₂]
  have k₁ := (trCov_le h₁).trans e₁
  have k₂ := mul_le_mul_of_nonneg_left ((trCov_le h₂).trans e₂) (sq_nonneg a)
  linarith

/-- Finite-block inequality behind Theorem 1. -/
lemma uniform_block (hC : CostaConcavity) (hn : 0 < n) {a b P₁ P₂ : ℝ} (hg : a ^ 2 ≤ 1)
    (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h₁ : Integrable sqn μ₁)
    (h₂ : Integrable sqn μ₂) (e₁ : ∫ x, sqn x ∂μ₁ ≤ n * P₁) (e₂ : ∫ x, sqn x ∂μ₂ ≤ n * P₂) :
    F (μ₁ ∗ scl a μ₂) 1 + F (μ₂ ∗ scl b μ₁) 1 - F μ₁ (b ^ 2) - F μ₂ (a ^ 2) ≤
      cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) := by
  have hU := conv_sqn h₁ (scl_sqn a h₂)
  have hV := conv_sqn h₂ (scl_sqn b h₁)
  have tU := out_trCov a h₁ h₂ e₁ e₂
  have tV := out_trCov b h₂ h₁ e₂ e₁
  have sU := fun t (ht : 0 ≤ t) => F_subadd hn a h₁ h₂ ht
  have sV := fun t (ht : 0 ≤ t) => F_subadd hn b h₂ h₁ ht
  have cU := cap_ge hn hU tU zero_le_one
  have cV := cap_ge hn hV tV zero_le_one
  have iU := (lem_costa_b hC hn hU tU).2
  have iV := (lem_costa_b hC hn hV tV).2
  have cX := F_concave hC hn h₁
  have cY := F_concave hC hn h₂
  have pX : ∀ s, 0 ≤ s → 0 ≤ F μ₁ s := fun s hs => by
    have := F_mono hn h₁ le_rfl hs
    rwa [F_eq_log 0, EF_zero hn h₁, log2, log_one, zero_div, mul_zero] at this
  have pY : ∀ s, 0 ≤ s → 0 ≤ F μ₂ s := fun s hs => by
    have := F_mono hn h₂ le_rfl hs
    rwa [F_eq_log 0, EF_zero hn h₂, log2, log_one, zero_div, mul_zero] at this
  rw [one_mul] at cU cV
  have g0 : 0 ≤ a ^ 2 := sq_nonneg a
  have j0 : 0 ≤ b ^ 2 := sq_nonneg b
  generalize a ^ 2 = g at *
  generalize b ^ 2 = j at *
  generalize F (μ₁ ∗ scl a μ₂) = FU at *
  generalize F (μ₂ ∗ scl b μ₁) = FV at *
  generalize F μ₁ = FX at *
  generalize F μ₂ = FY at *
  set A := P₁ + g * P₂ with hA
  set B := P₂ + j * P₁ with hB
  set D := j * P₁ + g * P₂ with hD
  have A0 : 0 < A := by positivity
  have B0 : 0 < B := by positivity
  have D0 : 0 ≤ D := by positivity
  rcases D0.eq_or_lt with hz | D0
  · rw [← hz, cap_zero]
    linarith [pX j j0, pY g g0]
  rcases eq_or_lt_of_le (mul_le_one₀ hg j0 hj) with h1 | h1
  · have g1 : g = 1 := by nlinarith
    have j1 : j = 1 := by rw [g1, one_mul] at h1; exact h1
    have k := sU 1 zero_le_one
    have e1 : cap A = cap D := congrArg cap (by rw [hA, hD, g1, j1]; ring)
    have e2 : cap B = cap D := congrArg cap (by rw [hB, hD, g1, j1]; ring)
    rw [g1, mul_one] at k
    rw [g1, j1]
    linarith
  · have q : 0 < 1 - g * j := by linarith
    set x := j * (1 - g) / (1 - g * j) with hx
    set y := g * (1 - j) / (1 - g * j) with hy
    have x0 : 0 ≤ x := div_nonneg (mul_nonneg j0 (by linarith)) q.le
    have y0 : 0 ≤ y := div_nonneg (mul_nonneg g0 (by linarith)) q.le
    have r1 : x + j * y = j := by
      rw [hx, hy, ← mul_div_assoc, ← add_div, div_eq_iff q.ne']; ring
    have r2 : g * x + y = g := by
      rw [hx, hy, ← mul_div_assoc, ← add_div, div_eq_iff q.ne']; ring
    have r3 : x * A + y * B = D := by
      rw [hA, hB, hD]; linear_combination P₁ * r1 + P₂ * r2
    set w := x * A / D with hw
    set w' := y * B / D with hw'
    have w0 : 0 ≤ w := by positivity
    have w0' : 0 ≤ w' := by positivity
    have ww : w + w' = 1 := by rw [hw, hw', ← add_div, r3, div_self D0.ne']
    have DA : D ≤ A := by rw [hA, hD]; nlinarith
    have DB : D ≤ B := by rw [hB, hD]; nlinarith
    have t1 : D / A ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one A0).mpr DA⟩
    have t2 : D / B ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one B0).mpr DB⟩
    have wt1 : w * (D / A) = x := by rw [hw]; field_simp
    have wt2 : w' * (D / B) = y := by rw [hw']; field_simp
    have k1 := iU _ t1
    have k2 := iV _ t2
    rw [div_mul_cancel₀ _ A0.ne'] at k1
    rw [div_mul_cancel₀ _ B0.ne'] at k2
    have s1 := sU _ t1.1
    have s2 := sV _ t2.1
    have m1 := cX.2 (show D / A ∈ Ici 0 from t1.1)
      (show j * (D / B) ∈ Ici 0 from mul_nonneg j0 t2.1) w0 w0' ww
    have m2 := cY.2 (show g * (D / A) ∈ Ici 0 from mul_nonneg g0 t1.1)
      (show D / B ∈ Ici 0 from t2.1) w0 w0' ww
    simp only [smul_eq_mul] at m1 m2
    rw [show w * (D / A) + w' * (j * (D / B)) = j by
      linear_combination wt1 + j * wt2 + r1] at m1
    rw [show w * (g * (D / A)) + w' * (D / B) = g by
      linear_combination g * wt1 + wt2 + r2] at m2
    have z1 := mul_le_mul_of_nonneg_left k1 w0
    have z2 := mul_le_mul_of_nonneg_left k2 w0'
    have z3 := mul_le_mul_of_nonneg_left s1 w0
    have z4 := mul_le_mul_of_nonneg_left s2 w0'
    have z5 := mul_le_mul_of_nonneg_left cU w0'
    have z6 := mul_le_mul_of_nonneg_left cV w0
    have w1 : w' = 1 - w := by linarith
    rw [w1] at z2 z4 z5 m1 m2
    linarith

lemma sumCap_le {a b P₁ P₂ K : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hK : ∀ n : ℕ, 0 < n → ∀ μ₁ μ₂ : Measure (Vec n), Inputs P₁ P₂ μ₁ μ₂ →
      I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ n * (K * log 2)) : sumCap a b P₁ P₂ ≤ K := by
  refine csSup_le ⟨_, ⟨(0, 0), subset_closure (zero_achievable a b hP₁.le hP₂.le), rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact capRegion_bound hK hp

/-- Converse half of Theorem 1. -/
theorem uniform_converse (hC : CostaConcavity) {a b P₁ P₂ : ℝ} (hg : a ^ 2 ≤ 1)
    (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    (∀ p ∈ capRegion a b P₁ P₂, p.1 + p.2 ≤
      cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂)) ∧
    sumCap a b P₁ P₂ ≤
      cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) - cap (b ^ 2 * P₁ + a ^ 2 * P₂) := by
  have k : ∀ n : ℕ, 0 < n → ∀ μ₁ μ₂ : Measure (Vec n), Inputs P₁ P₂ μ₁ μ₂ →
      I1 a μ₁ μ₂ + I1 b μ₂ μ₁ ≤ n * ((cap (P₁ + a ^ 2 * P₂) + cap (P₂ + b ^ 2 * P₁) -
        cap (b ^ 2 * P₁ + a ^ 2 * P₂)) * log 2) := by
    intro n hn μ₁ μ₂ h
    haveI := h.p1
    haveI := h.p2
    rw [I_eq_F hn a b h.s1 h.s2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (uniform_block hC hn hg hj hP₁ hP₂ h.s1 h.s2 h.e1 h.e2) log2_pos'.le) (Nat.cast_nonneg n)
  exact ⟨fun p hp => capRegion_bound k hp, sumCap_le hP₁ hP₂ k⟩

lemma capRegion_bdd (hC : CostaConcavity) {a b P₁ P₂ : ℝ} (hg : a ^ 2 ≤ 1)
    (hj : b ^ 2 ≤ 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    BddAbove ((fun p : ℝ × ℝ => p.1 + p.2) '' capRegion a b P₁ P₂) :=
  ⟨_, by rintro _ ⟨p, hp, rfl⟩; exact (uniform_converse hC hg hj hP₁ hP₂).1 p hp⟩

/-- **Theorem 2.** -/
theorem thm_sym_finite (hC : CostaConcavity) {a b g t P₁ P₂ : ℝ} (ha : a ^ 2 = g) (hb : b ^ 2 = g)
    (g0 : 0 < g) (g1 : g < 1) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (ht : t ∈ Ioo g 1) :
    sumCap a b P₁ P₂ ≤ cap (P₁ + g * P₂) + cap (P₂ + g * P₁) -
      1 / 2 * (cap (t * (P₁ + g * P₂)) + cap (t * (P₂ + g * P₁))) +
      1 / 2 * log2 (t ^ 2 * (1 - g) ^ 2 / (4 * g * (t - g) * (1 - t))) := by
  refine sumCap_le hP₁ hP₂ fun n hn μ₁ μ₂ h => ?_
  haveI := h.p1
  haveI := h.p2
  rw [I_eq_F hn a b h.s1 h.s2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ log2_pos'.le)
    (Nat.cast_nonneg n)
  have h₁ := h.s1
  have h₂ := h.s2
  have hU := conv_sqn h₁ (scl_sqn a h₂)
  have hV := conv_sqn h₂ (scl_sqn b h₁)
  have tU := out_trCov a h₁ h₂ h.e1 h.e2
  have tV := out_trCov b h₂ h₁ h.e2 h.e1
  have t0 : 0 < t := g0.trans ht.1
  have sU := F_subadd hn a h₁ h₂ t0.le
  have sV := F_subadd hn b h₂ h₁ t0.le
  rw [ha] at sU tU ⊢
  rw [hb] at sV tV ⊢
  have cU := cap_ge hn hU tU zero_le_one
  have cV := cap_ge hn hV tV zero_le_one
  have iU := (lem_costa_b hC hn hU tU).2 t ⟨t0.le, ht.2.le⟩
  have iV := (lem_costa_b hC hn hV tV).2 t ⟨t0.le, ht.2.le⟩
  rw [one_mul] at cU cV
  have d0 : 0 < t - g := sub_pos.2 ht.1
  have e0 : 0 < g * (1 - t) := mul_pos g0 (sub_pos.2 ht.2)
  have key (W : Measure (Vec n)) [IsProbabilityMeasure W] (hW : Integrable sqn W) :
      1 / 2 * (F W t + F W (g * t)) - F W g ≤
        1 / 4 * log2 (t ^ 2 * (1 - g) ^ 2 / (4 * g * (t - g) * (1 - t))) := by
    have de : 0 < t * (1 - g) := mul_pos t0 (by linarith)
    have c := (EF_concave hC hn hW).2 (show t ∈ Ici 0 from t0.le)
      (show g * t ∈ Ici 0 from (mul_pos g0 t0).le)
      (show 0 ≤ g * (1 - t) / (t * (1 - g)) by positivity)
      (show 0 ≤ (t - g) / (t * (1 - g)) by positivity)
      (by rw [← add_div, div_eq_one_iff_eq de.ne']; ring)
    simp only [smul_eq_mul] at c
    rw [show g * (1 - t) / (t * (1 - g)) * t + (t - g) / (t * (1 - g)) * (g * t) = g by
      field_simp; ring] at c
    have p1 := EF_pos (μ := W) t
    have p2 := EF_pos (μ := W) (g * t)
    have p3 := EF_pos (μ := W) g
    have c2 : g * (1 - t) * EF W t + (t - g) * EF W (g * t) ≤ t * (1 - g) * EF W g := by
      have := mul_le_mul_of_nonneg_left c de.le
      refine le_trans (le_of_eq ?_) this
      field_simp
    have am : 4 * g * (t - g) * (1 - t) * (EF W t * EF W (g * t)) ≤
        t ^ 2 * (1 - g) ^ 2 * EF W g ^ 2 := by
      have s := sq_nonneg (g * (1 - t) * EF W t - (t - g) * EF W (g * t))
      have q := pow_le_pow_left₀ (by positivity) c2 2
      nlinarith
    have den : 0 < 4 * g * (t - g) * (1 - t) := by
      have := sub_pos.2 ht.2; positivity
    have r : EF W t * EF W (g * t) ≤
        t ^ 2 * (1 - g) ^ 2 / (4 * g * (t - g) * (1 - t)) * EF W g ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ den]; linarith
    have rp : 0 < t ^ 2 * (1 - g) ^ 2 / (4 * g * (t - g) * (1 - t)) := by
      have : 0 < 1 - g := by linarith
      positivity
    have l := log_le_log (mul_pos p1 p2) r
    rw [log_mul p1.ne' p2.ne', log_mul rp.ne' (by positivity), log_pow] at l
    rw [F_eq_log t, F_eq_log (g * t), F_eq_log g]
    simp only [log2]
    have := div_le_div_of_nonneg_right l log2_pos'.le
    rw [add_div, add_div] at this
    push_cast at this
    linarith [mul_div_assoc 2 (log (EF W g)) (log 2)]
  have k1 := key μ₁ h₁
  have k2 := key μ₂ h₂
  linarith

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
