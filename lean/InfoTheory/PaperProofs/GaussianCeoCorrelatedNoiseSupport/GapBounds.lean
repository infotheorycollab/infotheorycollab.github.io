import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CornerGenie

/-!
# Theorem 2(b),(c) and Proposition 2: from outer-bound inequalities to Gaussian Berger–Tung points

Rates are encoded through `x = 2^{-2R₁}`, `y = 2^{-2R₂}`; the point
`(-½ log₂ (x/λ), -½ log₂ (y/λ)) = (R₁ + ½ log₂ λ, R₂ + ½ log₂ λ)`.
The outer-bound inequalities are hypotheses (they are the published bounds of Lemma 3).
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- The genie family is invariant under the sensor exchange `(x, y, c, d) ↦ (y, x, 1/c, d/c²)`. -/
lemma genie_swap {r c x y d : ℝ} (hr0 : 0 < r) (hc : 0 < c)
    (hgen : ∀ u : ℝ, r ^ 2 ≤ u → u ≤ 1 → (1 - u) * x + c ^ 2 * (1 - r ^ 2 / u) * y ≤ d) :
    ∀ u : ℝ, r ^ 2 ≤ u → u ≤ 1 →
      (1 - u) * y + (1 / c) ^ 2 * (1 - r ^ 2 / u) * x ≤ d / c ^ 2 := by
  intro u hu1 hu2
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have h := hgen (r ^ 2 / u) (by rw [le_div_iff₀ hu0]; nlinarith)
    (by rw [div_le_iff₀ hu0]; linarith)
  have e : r ^ 2 / (r ^ 2 / u) = u := by field_simp
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  have : ((1 - u) * y + (1 / c) ^ 2 * (1 - r ^ 2 / u) * x) * c ^ 2 =
      (1 - r ^ 2 / u) * x + c ^ 2 * (1 - u) * y := by field_simp; ring
  rw [this]; linarith

/-- Theorem 2(b): for `c ∈ [r, 1/r]`, any rate pair obeying Wagner's genie bounds becomes a
single-test-channel Gaussian Berger–Tung point after adding `g₀(r) = ½ log₂ Λ` to both rates. -/
theorem genie_shift_mem {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hcr : r ≤ c)
    (hcr' : c ≤ 1 / r) (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hgen : ∀ u : ℝ, r ^ 2 ≤ u → u ≤ 1 → (1 - u) * x + c ^ 2 * (1 - r ^ 2 / u) * y ≤ d) :
    ((-(1 / 2)) * log2 (x / Lam r), (-(1 / 2)) * log2 (y / Lam r)) ∈ gaussBTPoints r c d := by
  have hc : 0 < c := lt_of_lt_of_le hr0 hcr
  have hL := Lam_pos hr0 hr1
  have hL1 := one_le_Lam hr0 hr1
  have hLsq := Lam_sq_mul hr0 hr1
  have hp : 0 < x / Lam r := div_pos hx hL
  have hq : 0 < y / Lam r := div_pos hy hL
  have hp1 : x / Lam r ≤ 1 := by rw [div_le_one hL]; linarith
  have hq1 : y / Lam r ≤ 1 := by rw [div_le_one hL]; linarith
  refine mem_of_trichotomy hr0 hr1 hc hp hp1 hq hq1 ?_ ?_ ?_
  · intro hact; exact cornerA_le_of_genie hr0 hr1 hc hcr hx hy hact hgen
  · intro hact
    rw [dCornerB_eq r c _ _ hc]
    have hc' : r ≤ 1 / c := by rw [le_div_iff₀ hc]; rw [le_div_iff₀ hr0] at hcr'; linarith
    have hact' : (1 / c) ^ 2 * (x / Lam r) * ((1 - r ^ 2) + r ^ 2 * (y / Lam r) * (x / Lam r)) ≤
        (y / Lam r) * ((1 - r ^ 2) + r ^ 2 * (x / Lam r)) ^ 2 := by
      have e : (1 - r ^ 2) + r ^ 2 * (y / Lam r) * (x / Lam r) =
          (1 - r ^ 2) + r ^ 2 * (x / Lam r) * (y / Lam r) := by ring
      rw [e]
      have : (1 / c) ^ 2 * (x / Lam r) * ((1 - r ^ 2) + r ^ 2 * (x / Lam r) * (y / Lam r)) =
          (x / Lam r) * ((1 - r ^ 2) + r ^ 2 * (x / Lam r) * (y / Lam r)) / c ^ 2 := by
        field_simp
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    have := cornerA_le_of_genie hr0 hr1 (by positivity) hc' hy hx hact'
      (genie_swap hr0 hc hgen)
    calc c ^ 2 * dCornerA r (1 / c) (y / Lam r) (x / Lam r) ≤ c ^ 2 * (d / c ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = d := by field_simp
  · -- balance: `d_bal ≤ 2 c √(α p q) ≤ (1 - r)(x + c² y) ≤ d`.
    have hα : 0 ≤ 1 - r ^ 2 := by nlinarith
    refine (dBalance_le hc hr0 hα hp hq).trans ?_
    have gen_r := hgen r (by nlinarith) hr1.le
    have e : r ^ 2 / r = r := by field_simp
    rw [e] at gen_r
    have hsq : (2 * c * Real.sqrt ((1 - r ^ 2) * (x / Lam r) * (y / Lam r))) ^ 2 ≤
        ((1 - r) * (x + c ^ 2 * y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (1 - r ^ 2) * (x / Lam r) * (y / Lam r) = (1 - r) ^ 2 * (x * y) := by
        have hσ := sigma_sq hr0 hr1
        field_simp
        nlinarith [hσ]
      rw [this]
      nlinarith [sq_nonneg (x - c ^ 2 * y), sq_nonneg (1 - r)]
    have h1 : 2 * c * Real.sqrt ((1 - r ^ 2) * (x / Lam r) * (y / Lam r)) ≤
        (1 - r) * (x + c ^ 2 * y) :=
      (pow_le_pow_iff_left₀ (by positivity)
        (by have : 0 < 1 - r := by linarith
            positivity) two_ne_zero).mp hsq
    nlinarith

/-- Corner `A` against the conditional-EPI bound: `d_A(p, q) ≤ (p/x)·EPI₁(x, y) + c² q`
whenever `p ≤ x`, `q ≤ y`. -/
lemma dCornerA_le_epi {r c y p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hqy : q ≤ y) :
    dCornerA r c p q ≤ p * ((1 - r ^ 2) + (r - c) ^ 2 * y) + c ^ 2 * q := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hh : 0 < (1 - r ^ 2) + r ^ 2 * q := by positivity
  have e : dCornerA r c p q = p * ((1 - r ^ 2) + (r - c) ^ 2 * q) +
      (1 - p) * (c ^ 2 * (1 - r ^ 2) * q / ((1 - r ^ 2) + r ^ 2 * q)) := by
    unfold dCornerA; field_simp; ring
  rw [e]
  have h1 : c ^ 2 * (1 - r ^ 2) * q / ((1 - r ^ 2) + r ^ 2 * q) ≤ c ^ 2 * q := by
    rw [div_le_iff₀ hh]; have : 0 ≤ c ^ 2 * q * (r ^ 2 * q) := by positivity
    linarith
  have h2 : 0 ≤ c ^ 2 * (1 - r ^ 2) * q / ((1 - r ^ 2) + r ^ 2 * q) := by positivity
  have h3 : p * ((1 - r ^ 2) + (r - c) ^ 2 * q) ≤ p * ((1 - r ^ 2) + (r - c) ^ 2 * y) := by
    have : (r - c) ^ 2 * q ≤ (r - c) ^ 2 * y := mul_le_mul_of_nonneg_left hqy (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h4 := mul_nonneg hp.le h2
  linarith

set_option maxHeartbeats 1000000 in
/-- Theorem 2(c), uniform part: with `L ≥ 1`, the conditional-EPI bounds and the sum-rate bound
`c² α x y ≤ L² d²` put the shifted pair `(R₁ + ½ log₂ (2L), R₂ + ½ log₂ (2L))` into the
Gaussian Berger–Tung point set. -/
theorem uniform_shift_mem {r c x y d L : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hL : 1 ≤ L) (hd : 0 ≤ d) (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hepi1 : x * ((1 - r ^ 2) + (r - c) ^ 2 * y) ≤ d)
    (hepi2 : y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) ≤ d)
    (hsum : c ^ 2 * (1 - r ^ 2) * x * y ≤ L ^ 2 * d ^ 2) :
    ((-(1 / 2)) * log2 (x / (2 * L)), (-(1 / 2)) * log2 (y / (2 * L))) ∈
      gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hL0 : 0 < L := by linarith
  have h2L : 0 < 2 * L := by linarith
  set p := x / (2 * L) with hpdef
  set q := y / (2 * L) with hqdef
  have hp : 0 < p := div_pos hx h2L
  have hq : 0 < q := div_pos hy h2L
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one h2L]; linarith
  have hq1 : q ≤ 1 := by rw [hqdef, div_le_one h2L]; linarith
  have hpx : p ≤ x := by rw [hpdef, div_le_iff₀ h2L]; nlinarith
  have hqy : q ≤ y := by rw [hqdef, div_le_iff₀ h2L]; nlinarith
  have hxp : x = 2 * L * p := by rw [hpdef]; field_simp
  have hyq : y = 2 * L * q := by rw [hqdef]; field_simp
  -- the key estimate `4 c² α p q ≤ d²`
  have hpq : 4 * (c ^ 2 * (1 - r ^ 2) * p * q) ≤ d ^ 2 := by
    have : c ^ 2 * (1 - r ^ 2) * x * y = 4 * L ^ 2 * (c ^ 2 * (1 - r ^ 2) * p * q) := by
      rw [hxp, hyq]; ring
    rw [this] at hsum
    have hL2 : 0 < L ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith : L ^ 2 * (4 * (c ^ 2 * (1 - r ^ 2) * p * q)) ≤
      L ^ 2 * d ^ 2) hL2
  -- corner `A`, assuming it is active, for general `(c, x, y)` with the EPI₁ bound
  have cornerA : ∀ {c' x' y' p' q' d' : ℝ}, 0 < c' → 0 ≤ d' → 0 < p' → p' ≤ 1 → 0 < q' →
      q' ≤ y' → 2 * L * p' = x' →
      x' * ((1 - r ^ 2) + (r - c') ^ 2 * y') ≤ d' →
      4 * (c' ^ 2 * (1 - r ^ 2) * p' * q') ≤ d' ^ 2 →
      c' ^ 2 * q' * ((1 - r ^ 2) + r ^ 2 * p' * q') ≤ p' * ((1 - r ^ 2) + r ^ 2 * q') ^ 2 →
      dCornerA r c' p' q' ≤ d' := by
    intro c' x' y' p' q' d' hc' hd' hp' hp1' hq' hqy' hxp' hepi' hpq' hact
    have hh : 0 < (1 - r ^ 2) + r ^ 2 * q' := by positivity
    have e : dCornerA r c' p' q' = p' * ((1 - r ^ 2) + (r - c') ^ 2 * q') +
        (1 - p') * (c' ^ 2 * (1 - r ^ 2) * q' / ((1 - r ^ 2) + r ^ 2 * q')) := by
      unfold dCornerA; field_simp; ring
    rw [e]
    set h := (1 - r ^ 2) + r ^ 2 * q'
    set T := c' ^ 2 * (1 - r ^ 2) * q' / h with hT
    have hT0 : 0 ≤ T := by positivity
    -- `T² ≤ c'² α p' q' ≤ d'²/4`
    have hT2 : T ^ 2 * 4 ≤ d' ^ 2 := by
      have : T ^ 2 ≤ c' ^ 2 * (1 - r ^ 2) * p' * q' := by
        rw [hT, div_pow, div_le_iff₀ (by positivity)]
        have hact' : c' ^ 2 * q' * (1 - r ^ 2) ≤ p' * h ^ 2 := by
          have : 0 ≤ c' ^ 2 * q' * (r ^ 2 * p' * q') := by positivity
          linarith
        have : (c' ^ 2 * (1 - r ^ 2) * q') ^ 2 =
            (c' ^ 2 * (1 - r ^ 2) * q') * (c' ^ 2 * q' * (1 - r ^ 2)) := by ring
        rw [this]
        have hpos : 0 ≤ c' ^ 2 * (1 - r ^ 2) * q' := by positivity
        calc (c' ^ 2 * (1 - r ^ 2) * q') * (c' ^ 2 * q' * (1 - r ^ 2))
            ≤ (c' ^ 2 * (1 - r ^ 2) * q') * (p' * h ^ 2) :=
              mul_le_mul_of_nonneg_left hact' hpos
          _ = c' ^ 2 * (1 - r ^ 2) * p' * q' * h ^ 2 := by ring
      linarith
    have hT' : T ≤ d' / 2 := by
      have h2T : (2 * T) ^ 2 ≤ d' ^ 2 := by linarith
      have := (pow_le_pow_iff_left₀ (by positivity) hd' two_ne_zero).mp h2T
      linarith
    have hE : p' * ((1 - r ^ 2) + (r - c') ^ 2 * q') ≤ d' / 2 := by
      have h1 : p' * ((1 - r ^ 2) + (r - c') ^ 2 * q') ≤ p' * ((1 - r ^ 2) + (r - c') ^ 2 * y') := by
        have : (r - c') ^ 2 * q' ≤ (r - c') ^ 2 * y' := mul_le_mul_of_nonneg_left hqy' (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) hp'.le
      have h2 : p' * ((1 - r ^ 2) + (r - c') ^ 2 * y') * (2 * L) ≤ d' := by
        rw [← hxp'] at hepi'; linarith
      have h3 : p' * ((1 - r ^ 2) + (r - c') ^ 2 * y') * 2 ≤ d' := by
        have hy' : 0 < y' := lt_of_lt_of_le hq' hqy'
        have : 0 ≤ p' * ((1 - r ^ 2) + (r - c') ^ 2 * y') :=
          mul_nonneg hp'.le (add_nonneg hα.le (mul_nonneg (sq_nonneg _) hy'.le))
        have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 2 * L) this
        linarith
      linarith
    have : (1 - p') * T ≤ T := by have := mul_nonneg hp'.le hT0; linarith
    linarith
  refine mem_of_trichotomy hr0 hr1 hc hp hp1 hq hq1 ?_ ?_ ?_
  · intro hact
    exact cornerA hc hd hp hp1 hq hqy hxp.symm hepi1 hpq hact
  · intro hact
    rw [dCornerB_eq r c _ _ hc]
    have hd' : 0 ≤ d / c ^ 2 := by positivity
    have hepi' : y * ((1 - r ^ 2) + (r - 1 / c) ^ 2 * x) ≤ d / c ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : y * ((1 - r ^ 2) + (r - 1 / c) ^ 2 * x) * c ^ 2 =
          y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) := by field_simp; ring
      rw [this]; exact hepi2
    have hpq' : 4 * ((1 / c) ^ 2 * (1 - r ^ 2) * q * p) ≤ (d / c ^ 2) ^ 2 := by
      rw [show (d / c ^ 2) ^ 2 = d ^ 2 / (c ^ 2) ^ 2 by rw [div_pow], le_div_iff₀ (by positivity)]
      have : 4 * ((1 / c) ^ 2 * (1 - r ^ 2) * q * p) * (c ^ 2) ^ 2 =
          4 * (c ^ 2 * (1 - r ^ 2) * p * q) := by field_simp; try ring
      rw [this]; exact hpq
    have hact' : (1 / c) ^ 2 * p * ((1 - r ^ 2) + r ^ 2 * q * p) ≤
        q * ((1 - r ^ 2) + r ^ 2 * p) ^ 2 := by
      have e : (1 / c) ^ 2 * p * ((1 - r ^ 2) + r ^ 2 * q * p) =
          p * ((1 - r ^ 2) + r ^ 2 * p * q) / c ^ 2 := by field_simp; try ring
      rw [e, div_le_iff₀ (by positivity)]; linarith
    have := cornerA (by positivity) hd' hq hq1 hp hpx hyq.symm hepi' hpq' hact'
    calc c ^ 2 * dCornerA r (1 / c) q p ≤ c ^ 2 * (d / c ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = d := by field_simp
  · refine (dBalance_le hc hr0 hα.le hp hq).trans ?_
    have hsq : (2 * c * Real.sqrt ((1 - r ^ 2) * p * q)) ^ 2 ≤ d ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hd two_ne_zero).mp hsq

/-- Proposition 2(a), corner-`A` version: with `λ₁ = 1 + c² y / (α x)` (`= 1 + t²/α`), the
EPI₁ bound alone puts `(R₁ + ½ log₂ λ₁, R₂ + ½ log₂ λ₁)` into the point set. -/
theorem asym_shift_memA {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hepi1 : x * ((1 - r ^ 2) + (r - c) ^ 2 * y) ≤ d) :
    ((-(1 / 2)) * log2 (x / (1 + c ^ 2 * y / ((1 - r ^ 2) * x))),
      (-(1 / 2)) * log2 (y / (1 + c ^ 2 * y / ((1 - r ^ 2) * x)))) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set l := 1 + c ^ 2 * y / ((1 - r ^ 2) * x) with hl
  have hl1 : 1 ≤ l := by rw [hl]; have : 0 ≤ c ^ 2 * y / ((1 - r ^ 2) * x) := by positivity
                         linarith
  have hl0 : 0 < l := by linarith
  have hp : 0 < x / l := div_pos hx hl0
  have hq : 0 < y / l := div_pos hy hl0
  have hp1 : x / l ≤ 1 := by rw [div_le_one hl0]; linarith
  have hq1 : y / l ≤ 1 := by rw [div_le_one hl0]; linarith
  have hqy : y / l ≤ y := by rw [div_le_iff₀ hl0]; nlinarith
  apply mem_cornerA hr0 hr1 hp hp1 hq hq1
  refine (dCornerA_le_epi hr0 hr1 hc hp hp1 hq hqy).trans ?_
  set E := x * ((1 - r ^ 2) + (r - c) ^ 2 * y)
  have hEα : (1 - r ^ 2) * x ≤ E := by
    have : 0 ≤ x * ((r - c) ^ 2 * y) := by positivity
    nlinarith
  have e1 : x / l * ((1 - r ^ 2) + (r - c) ^ 2 * y) = E / l := by ring
  rw [e1]
  have e2 : c ^ 2 * (y / l) = (c ^ 2 * y / ((1 - r ^ 2) * x)) * ((1 - r ^ 2) * x) / l := by
    field_simp
  rw [e2]
  have h3 : (c ^ 2 * y / ((1 - r ^ 2) * x)) * ((1 - r ^ 2) * x) ≤
      (c ^ 2 * y / ((1 - r ^ 2) * x)) * E :=
    mul_le_mul_of_nonneg_left hEα (by positivity)
  calc E / l + (c ^ 2 * y / ((1 - r ^ 2) * x)) * ((1 - r ^ 2) * x) / l
      ≤ E / l + (c ^ 2 * y / ((1 - r ^ 2) * x)) * E / l := by
        gcongr
    _ = E := by rw [hl]; field_simp; try ring
    _ ≤ d := hepi1

/-- Proposition 2(b), one-sided version: if `c² y < α x` (`t² < α`) then shifting only sensor 1 by
`½ log₂ (1/(1 - t²/α))` suffices. -/
theorem one_sided_memA {r c x y d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (ht : c ^ 2 * y < (1 - r ^ 2) * x)
    (hepi1 : x * ((1 - r ^ 2) + (r - c) ^ 2 * y) ≤ d) :
    ((-(1 / 2)) * log2 (x * (1 - c ^ 2 * y / ((1 - r ^ 2) * x))),
      (-(1 / 2)) * log2 y) ∈ gaussBTPoints r c d := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  set k := c ^ 2 * y / ((1 - r ^ 2) * x) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k < 1 := by rw [hk, div_lt_one (by positivity)]; exact ht
  have hp : 0 < x * (1 - k) := mul_pos hx (by linarith)
  have hp1 : x * (1 - k) ≤ 1 := by nlinarith
  apply mem_cornerA hr0 hr1 hp hp1 hy hy1
  refine (dCornerA_le_epi hr0 hr1 hc hp hp1 hy le_rfl).trans ?_
  set E := x * ((1 - r ^ 2) + (r - c) ^ 2 * y)
  have hEα : (1 - r ^ 2) * x ≤ E := by
    have : 0 ≤ x * ((r - c) ^ 2 * y) := by positivity
    nlinarith
  have e : c ^ 2 * y = k * ((1 - r ^ 2) * x) := by rw [hk]; field_simp
  calc x * (1 - k) * ((1 - r ^ 2) + (r - c) ^ 2 * y) + c ^ 2 * y
      = (1 - k) * E + k * ((1 - r ^ 2) * x) := by rw [e]; ring
    _ ≤ (1 - k) * E + k * E := by gcongr
    _ = E := by ring
    _ ≤ d := hepi1

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
