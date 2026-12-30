import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Lam

/-!
# Corner `A` against Wagner's genie bound when `c ≥ r` (Lemma 4(a))

With `p = x/Λ`, `q = y/Λ` and corner `A` active, the corner-`A` distortion is bounded by one of
the genie bounds `(1 - u) x + c² (1 - r²/u) y`, `u ∈ [r², 1]`.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- First reduction: if corner `A` is active then
`d_A ≤ p h + α c² q / h - c r p q`, where `h = α + r² q`. -/
lemma dCornerA_le_of_active {r c p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q)
    (hact : c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ p * ((1 - r ^ 2) + r ^ 2 * q) ^ 2) :
    dCornerA r c p q ≤ p * ((1 - r ^ 2) + r ^ 2 * q) +
      (1 - r ^ 2) * (c ^ 2 * q) / ((1 - r ^ 2) + r ^ 2 * q) - c * r * p * q := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set h := (1 - r ^ 2) + r ^ 2 * q with hh
  have hhpos : 0 < h := by positivity
  have hcrq : c * r * q ≤ h := by
    have h1 : (c * r * q) ^ 2 * p ≤ h ^ 2 * p := by
      have : (c * r * q) ^ 2 * p ≤ c ^ 2 * q * ((1 - r ^ 2) + r ^ 2 * p * q) := by
        have : 0 ≤ c ^ 2 * q * (1 - r ^ 2) := by positivity
        nlinarith
      nlinarith
    have h2 : (c * r * q) ^ 2 ≤ h ^ 2 := le_of_mul_le_mul_right h1 hp
    exact (pow_le_pow_iff_left₀ (by positivity) hhpos.le two_ne_zero).mp h2
  have e : dCornerA r c p q = p * h + (1 - r ^ 2) * (c ^ 2 * q) / h +
      (c * r * p * q) * ((c * r * q) / h) - 2 * c * r * p * q := by
    unfold dCornerA; rw [← hh]; field_simp; ring
  rw [e]
  have : (c * r * p * q) * ((c * r * q) / h) ≤ c * r * p * q := by
    have h3 : (c * r * q) / h ≤ 1 := (div_le_one hhpos).mpr hcrq
    have h4 : 0 ≤ c * r * p * q := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- Lemma 4(a): for `c ≥ r` and corner `A` active at `(x/Λ, y/Λ)`, the corner-`A` distortion is
at most `d` whenever `d` dominates every genie bound. -/
theorem cornerA_le_of_genie {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hcr : r ≤ c) (hx : 0 < x) (hy : 0 < y)
    (hact : c ^ 2 * (y / Lam r) * ((1 - r ^ 2) + r ^ 2 * (x / Lam r) * (y / Lam r)) ≤
      (x / Lam r) * ((1 - r ^ 2) + r ^ 2 * (y / Lam r)) ^ 2)
    (hgen : ∀ u : ℝ, r ^ 2 ≤ u → u ≤ 1 → (1 - u) * x + c ^ 2 * (1 - r ^ 2 / u) * y ≤ d) :
    dCornerA r c (x / Lam r) (y / Lam r) ≤ d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hL := Lam_pos hr0 hr1
  have hL1 := one_le_Lam hr0 hr1
  have hLsq := Lam_sq_mul hr0 hr1
  set L := Lam r with hLdef
  set p := x / L with hpdef
  set q := y / L with hqdef
  have hp : 0 < p := div_pos hx hL
  have hq : 0 < q := div_pos hy hL
  have hxp : x = L * p := by rw [hpdef]; field_simp
  have hyq : y = L * q := by rw [hqdef]; field_simp
  set h := (1 - r ^ 2) + r ^ 2 * q with hh
  have hhpos : 0 < h := by positivity
  have hhα : 1 - r ^ 2 ≤ h := by have : 0 ≤ r ^ 2 * q := by positivity
                                 linarith
  have step1 := dCornerA_le_of_active hr0 hr1 hc hp hq hact
  rw [← hh] at step1
  -- `c r p q ≥ r² p q`, so `d_A ≤ α p + α c² q / h`.
  have hcr' : r * r * p * q ≤ c * r * p * q := by
    have : 0 ≤ r * p * q := by positivity
    have := mul_le_mul_of_nonneg_right hcr this
    linarith
  have step2 : dCornerA r c p q ≤ (1 - r ^ 2) * p + (1 - r ^ 2) * (c ^ 2 * q) / h := by
    have : p * h = (1 - r ^ 2) * p + r * r * p * q := by rw [hh]; ring
    linarith
  set a := c ^ 2 * q with ha
  have hapos : 0 < a := by positivity
  -- genie at `u = r`: `d ≥ (1 - r)(x + c² y)`
  have gen_r : (1 - r) * L * (p + a) ≤ d := by
    have := hgen r (by nlinarith) hr1.le
    have e : r ^ 2 / r = r := by field_simp
    rw [e] at this
    rw [hxp, hyq] at this
    have e2 : (1 - r) * L * (p + a) = (1 - r) * (L * p) + c ^ 2 * (1 - r) * (L * q) := by
      rw [ha]; ring
    linarith
  -- genie at `u = r²`: `d ≥ α x`
  have gen_r2 : (1 - r ^ 2) * (L * p) ≤ d := by
    have := hgen (r ^ 2) le_rfl (by nlinarith)
    have e : r ^ 2 / r ^ 2 = 1 := by field_simp
    rw [e, hxp] at this
    linarith
  set σ := (1 - r) * L with hσ
  have hσsq : σ ^ 2 = 1 - r ^ 2 := sigma_sq hr0 hr1
  have hσpos : 0 < σ := by positivity
  by_cases hcase : (1 - r ^ 2) * p ≤ a
  · -- Case `t ≥ √α`.
    set s := Real.sqrt (a / p) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 * p = a := by rw [hs, Real.sq_sqrt (by positivity)]; field_simp
    have hsσ : σ ≤ s := by
      have : σ ^ 2 ≤ s ^ 2 := by
        exact le_of_mul_le_mul_right (by rw [hss, hσsq]; exact hcase) hp
      exact (pow_le_pow_iff_left₀ hσpos.le hs0 two_ne_zero).mp this
    have hspos : 0 < s := lt_of_lt_of_le hσpos hsσ
    have hhs : σ * s ≤ h := by
      have h1 : (σ * s) ^ 2 * p ≤ h ^ 2 * p := by
        have : (σ * s) ^ 2 * p = (1 - r ^ 2) * a := by rw [mul_pow, hσsq, mul_assoc, hss]
        rw [this]
        have hact' : a * ((1 - r ^ 2) + r ^ 2 * p * q) ≤ p * h ^ 2 := by
          rw [ha, hh]; exact hact
        have : 0 ≤ a * (r ^ 2 * p * q) := by positivity
        linarith
      have h2 := le_of_mul_le_mul_right h1 hp
      exact (pow_le_pow_iff_left₀ (by positivity) hhpos.le two_ne_zero).mp h2
    have hterm : (1 - r ^ 2) * a / h ≤ σ * s * p := by
      rw [div_le_iff₀ hhpos]
      have : (1 - r ^ 2) * a = σ * s * p * (σ * s) := by
        rw [← hσsq, ← hss]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hhs (by positivity)
    have hterm2 : (1 - r ^ 2) * p ≤ σ * s * p := by
      rw [← hσsq]; have : σ * σ * p ≤ σ * s * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsσ hσpos.le) hp.le
      linarith
    have hfin : 2 * σ * s * p ≤ σ * (p + a) := by
      have := mul_nonneg (mul_pos hσpos hp).le (sq_nonneg (s - 1))
      rw [← hss]; linarith
    have h4 : 0 ≤ c * r * p * q := by positivity
    linarith [step2, hterm, hterm2, hfin, gen_r]
  push_neg at hcase
  have step3 : dCornerA r c p q ≤ (1 - r ^ 2) * p + a := by
    have : (1 - r ^ 2) * a / h ≤ a := by
      rw [div_le_iff₀ hhpos]
      have e : a * h = a * (1 - r ^ 2) + a * (r ^ 2 * q) := by rw [hh]; ring
      have : 0 ≤ a * (r ^ 2 * q) := by positivity
      linarith
    linarith
  by_cases hcase2 : r ^ 2 * p < a
  · -- Case `r < t < √α`: genie at `u = r t`.
    set s := Real.sqrt (a / p) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 * p = a := by rw [hs, Real.sq_sqrt (by positivity)]; field_simp
    have hrs : r ≤ s := by
      have : r ^ 2 ≤ s ^ 2 :=
        le_of_mul_le_mul_right (by rw [hss]; exact hcase2.le) hp
      exact (pow_le_pow_iff_left₀ hr0.le hs0 two_ne_zero).mp this
    have hspos : 0 < s := lt_of_lt_of_le hr0 hrs
    have hsσ : s ≤ σ := by
      have : s ^ 2 ≤ σ ^ 2 :=
        le_of_mul_le_mul_right (by rw [hss, hσsq]; linarith) hp
      exact (pow_le_pow_iff_left₀ hs0 hσpos.le two_ne_zero).mp this
    have hσ1 : σ ≤ 1 := by
      have : σ ^ 2 ≤ 1 ^ 2 := by rw [hσsq, one_pow]; have := sq_nonneg r; linarith
      exact (pow_le_pow_iff_left₀ hσpos.le zero_le_one two_ne_zero).mp this
    have hrs2 : r ^ 2 ≤ r * s := by
      have := mul_le_mul_of_nonneg_left hrs hr0.le; nlinarith
    have hrs1 : r * s ≤ 1 := by
      have := mul_le_mul hr1.le (hsσ.trans hσ1) hs0 zero_le_one; linarith
    have gen_rs := hgen (r * s) hrs2 hrs1
    have e : (1 - r * s) * x + c ^ 2 * (1 - r ^ 2 / (r * s)) * y =
        L * p * (1 + s ^ 2 - 2 * r * s) := by
      have e2 : r ^ 2 / (r * s) = r / s := by field_simp
      have hcl : c ^ 2 * (L * q) = L * (s ^ 2 * p) := by rw [hss, ha]; ring
      calc (1 - r * s) * x + c ^ 2 * (1 - r ^ 2 / (r * s)) * y
          = (1 - r * s) * (L * p) + (1 - r / s) * (c ^ 2 * (L * q)) := by
            rw [hxp, hyq, e2]; ring
        _ = (1 - r * s) * (L * p) + (1 - r / s) * (L * (s ^ 2 * p)) := by rw [hcl]
        _ = L * p * (1 + s ^ 2 - 2 * r * s) := by field_simp; ring
    rw [e] at gen_rs
    -- `α + s² ≤ Λ (1 + s² - 2 r s)` on `[r, σ]`.
    have gσ : 2 * (1 + r) ≤ L * (2 - r ^ 2) := by
      have h1 : (2 * (1 + r)) ^ 2 ≤ (L * (2 - r ^ 2)) ^ 2 := by
        have : (L * (2 - r ^ 2)) ^ 2 * (1 - r) = (1 + r) * (2 - r ^ 2) ^ 2 := by
          rw [mul_pow, ← hLsq]; ring
        have h1r : 0 < 1 - r := by linarith
        have : (2 * (1 + r)) ^ 2 * (1 - r) ≤ (L * (2 - r ^ 2)) ^ 2 * (1 - r) := by
          rw [this]
          have e4 : (1 + r) * (2 - r ^ 2) ^ 2 - (2 * (1 + r)) ^ 2 * (1 - r) = (1 + r) * r ^ 4 := by
            ring
          have : 0 ≤ (1 + r) * r ^ 4 := by positivity
          linarith
        exact le_of_mul_le_mul_right this h1r
      have h2r : 0 ≤ 2 - r ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hL.le h2r) two_ne_zero).mp h1
    have hLσ : (L - 1) * (s + σ) ≤ 2 * L * r := by
      have hL1r : 1 + r ≤ L := by
        have hsq : (1 + r) ^ 2 ≤ L ^ 2 := by
          have h1r : 0 < 1 - r := by linarith
          refine le_of_mul_le_mul_right ?_ h1r
          rw [hLsq]
          have : (1 + r) ^ 2 * (1 - r) = (1 + r) * (1 - r ^ 2) := by ring
          rw [this]
          have : 0 ≤ (1 + r) * r ^ 2 := by positivity
          linarith
        exact (pow_le_pow_iff_left₀ (by linarith) hL.le two_ne_zero).mp hsq
      have h1 : (L - 1) * (s + σ) ≤ (L - 1) * (2 * σ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (L - 1) * (2 * σ) = 2 * (1 + r) - 2 * (1 - r) * L := by
        rw [hσ]; linear_combination 2 * hLsq
      linarith
    have key : (1 - r ^ 2) + s ^ 2 ≤ L * (1 + s ^ 2 - 2 * r * s) := by
      -- `g(s) - g(σ) = (s - σ)((Λ - 1)(s + σ) - 2Λr) ≥ 0` and `g(σ) = Λ(2 - r²) - 2(1 + r) ≥ 0`
      have gs : L * (1 + σ ^ 2 - 2 * r * σ) - ((1 - r ^ 2) + σ ^ 2) =
          L * (2 - r ^ 2) - 2 * (1 + r) := by
        linear_combination (L - 1) * hσsq - 2 * r * L * hσ - 2 * r * hLsq
      have hint := mul_nonneg (sub_nonneg.mpr hsσ) (sub_nonneg.mpr hLσ)
      linarith [hint, gs, gσ]
    calc dCornerA r c p q ≤ (1 - r ^ 2) * p + a := step3
      _ = p * ((1 - r ^ 2) + s ^ 2) := by rw [← hss]; ring
      _ ≤ p * (L * (1 + s ^ 2 - 2 * r * s)) := mul_le_mul_of_nonneg_left key hp.le
      _ = L * p * (1 + s ^ 2 - 2 * r * s) := by ring
      _ ≤ d := gen_rs
  push_neg at hcase2
  by_cases h35 : r ≤ 3 / 5
  · have hLa := one_le_Lam_alpha hr0 hr1 h35
    calc dCornerA r c p q ≤ (1 - r ^ 2) * p + a := step3
      _ ≤ (1 - r ^ 2) * p + r ^ 2 * p := by linarith
      _ = p := by ring
      _ ≤ (1 - r ^ 2) * (L * p) := by
          have := mul_le_mul_of_nonneg_left hLa hp.le; linarith
      _ ≤ d := gen_r2
  · push_neg at h35
    have hL2 := two_le_Lam hr0 hr1 h35.le
    calc dCornerA r c p q ≤ (1 - r ^ 2) * p + a := step3
      _ ≤ 2 * ((1 - r ^ 2) * p) := by linarith
      _ ≤ (1 - r ^ 2) * (L * p) := by
          have := mul_le_mul_of_nonneg_left hL2 (mul_pos hα hp).le; linarith
      _ ≤ d := gen_r2

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
