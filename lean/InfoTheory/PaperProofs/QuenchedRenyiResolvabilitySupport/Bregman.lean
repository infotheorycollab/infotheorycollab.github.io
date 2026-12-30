import Mathlib

/-!
# Lemma 1: pointwise Bregman and Taylor inequalities

`breg α u = u^α - 1 - α (u - 1)`.
-/

open Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

/-- The nonnegative Bregman remainder `f(u) = u^α - 1 - α(u-1)`. -/
noncomputable def breg (α u : ℝ) : ℝ := u ^ α - 1 - α * (u - 1)

/-- The Taylor constant `C₁(α) = α(α-1)2^{α-2}`. -/
noncomputable def C1 (α : ℝ) : ℝ := α * (α - 1) * (2:ℝ) ^ (α - 2)

/-- Tangent-line inequality for `x ↦ x^p`, `p ≥ 1`, on `[0,∞)`. -/
theorem tangent_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + p * a ^ (p - 1) * (b - a) ≤ b ^ p := by
  rcases ha.lt_or_eq with ha | ha
  · have hbern := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (by
      have : 0 ≤ b / a := div_nonneg hb ha.le
      linarith) hp
    have h1 : 1 + (b / a - 1) = b / a := by ring
    rw [h1, div_rpow hb ha.le] at hbern
    have hap : 0 < a ^ p := rpow_pos_of_pos ha p
    have hp1 : a ^ (p - 1) = a ^ p / a := by
      rw [rpow_sub ha, rpow_one]
    rw [le_div_iff₀ hap] at hbern
    rw [hp1]
    have : a ^ p + p * (a ^ p / a) * (b - a) = (1 + p * (b / a - 1)) * a ^ p := by
      field_simp
    linarith
  · subst ha
    rcases hp.lt_or_eq with hp | hp
    · rw [zero_rpow (by linarith), zero_rpow (by linarith)]
      simp [rpow_nonneg hb]
    · subst hp
      simp

/-- Superadditivity of `x ↦ x^p` for `p ≥ 1`. -/
theorem rpow_add_ge {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  rcases (add_nonneg ha hb).lt_or_eq with hab | hab
  · have h1 : a ^ p ≤ a * (a + b) ^ (p - 1) := by
      rcases ha.lt_or_eq with ha' | ha'
      · have : a ^ p = a * a ^ (p - 1) := by
          rw [rpow_sub ha', rpow_one]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow ha (by linarith) (by linarith)) ha
      · subst ha'; rw [zero_rpow (by linarith)]; simp
    have h2 : b ^ p ≤ b * (a + b) ^ (p - 1) := by
      rcases hb.lt_or_eq with hb' | hb'
      · have : b ^ p = b * b ^ (p - 1) := by
          rw [rpow_sub hb', rpow_one]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow hb (by linarith) (by linarith)) hb
      · subst hb'; rw [zero_rpow (by linarith)]; simp
    have h3 : (a + b) ^ p = (a + b) * (a + b) ^ (p - 1) := by
      rw [rpow_sub hab, rpow_one]; field_simp
    rw [h3]; nlinarith
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    norm_num [zero_rpow (by linarith : p ≠ 0)]

/-- Lemma 1(1), first inequality. -/
theorem breg_ge_sq {α u : ℝ} (hα : 2 ≤ α) (hu : 0 ≤ u) :
    (α - 1) * (u - 1) ^ 2 ≤ breg α u := by
  unfold breg
  have hb := one_add_mul_self_le_rpow_one_add (s := u - 1) (by linarith) (p := α - 1) (by linarith)
  have h1 : 1 + (u - 1) = u := by ring
  rw [h1] at hb
  rcases hu.lt_or_eq with hu' | hu'
  · have hua : u ^ α = u * u ^ (α - 1) := by
      rw [rpow_sub hu', rpow_one]; field_simp
    rw [hua]
    nlinarith [mul_le_mul_of_nonneg_left hb hu]
  · subst hu'
    rw [zero_rpow (by linarith)]
    nlinarith

/-- Lemma 1(1), second inequality. -/
theorem breg_ge_pow {α u : ℝ} (hα : 2 ≤ α) (hu : 0 ≤ u) :
    |u - 1| ^ α ≤ breg α u := by
  rcases le_or_gt u 1 with h | h
  · have habs : |u - 1| = 1 - u := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have h01 : 0 ≤ 1 - u := by linarith
    have h1 : (1 - u) ^ α ≤ (1 - u) ^ (2:ℝ) := by
      rcases h01.lt_or_eq with h0 | h0
      · exact rpow_le_rpow_of_exponent_ge h0 (by linarith) hα
      · rw [← h0, zero_rpow (by linarith), zero_rpow (by norm_num)]
    have h2 : (1 - u) ^ (2:ℝ) = (u - 1) ^ 2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]; ring
    have h3 := breg_ge_sq hα hu
    calc (1 - u) ^ α ≤ (1 - u) ^ (2:ℝ) := h1
      _ = (u - 1) ^ 2 := h2
      _ ≤ (α - 1) * (u - 1) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ ≤ breg α u := h3
  · have habs : |u - 1| = u - 1 := abs_of_pos (by linarith)
    rw [habs]
    unfold breg
    set t := u - 1 with ht
    have ht0 : 0 ≤ t := by linarith
    have hu' : u = 1 + t := by ring
    rw [hu']
    -- (1+t)^α = (1+t)^(α-1) + t (1+t)^(α-1)
    have hsplit : (1 + t) ^ α = (1 + t) ^ (α - 1) + t * (1 + t) ^ (α - 1) := by
      have hpos : 0 < 1 + t := by linarith
      rw [rpow_sub hpos, rpow_one]; field_simp
    have hb := one_add_mul_self_le_rpow_one_add (s := t) (by linarith) (p := α - 1) (by linarith)
    have hs := rpow_add_ge (p := α - 1) (by linarith) zero_le_one ht0
    rw [one_rpow] at hs
    have htt : t * t ^ (α - 1) = t ^ α := by
      rcases ht0.lt_or_eq with ht' | ht'
      · rw [rpow_sub ht', rpow_one]; field_simp
      · rw [← ht']
        simp [zero_rpow (by linarith : α ≠ 0), zero_rpow (by linarith : α - 1 ≠ 0)]
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hs ht0]

/-- Lemma 1(2). -/
theorem breg_le_of_le_one {α μ : ℝ} (hα : 1 ≤ α) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    breg α μ ≤ (α - 1) * (1 - μ) := by
  unfold breg
  have : μ ^ α ≤ μ := rpow_le_self_of_le_one hμ0 hμ1 hα
  nlinarith

theorem two_rpow_mul_max_le {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ (2:ℝ) ^ q * (a ^ q + b ^ q) := by
  have hm : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (a + b) ^ q ≤ (2 * max a b) ^ q :=
    rpow_le_rpow (add_nonneg ha hb) hm hq
  rw [mul_rpow (by norm_num) (le_max_of_le_left ha)] at h1
  have h2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [rpow_nonneg hb q]
  have h2' := mul_le_mul_of_nonneg_left h2 (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) q)
  linarith

/-- Lemma 1(3): Taylor-type bound, `α > 2`, with `C₁(α) = α(α-1)2^{α-2}`. -/
theorem taylor_bound {α s d : ℝ} (hα : 2 < α) (hs : 0 ≤ s) (hsd : 0 ≤ s + d) :
    (s + d) ^ α - s ^ α - α * s ^ (α - 1) * d ≤
      C1 α * (s ^ (α - 2) * d ^ 2 + |d| ^ α) := by
  set b := s + d with hbdef
  -- (i) tangent at b for x^α
  have hi : b ^ α - s ^ α ≤ α * b ^ (α - 1) * d := by
    have := tangent_rpow (p := α) (by linarith) hsd hs
    have : b ^ α + α * b ^ (α - 1) * (s - b) ≤ s ^ α := this
    have hsb : s - b = -d := by rw [hbdef]; ring
    rw [hsb] at this; linarith
  -- (ii) (b^q - s^q) d ≤ q (s+|d|)^(q-1) d^2, q = α - 1
  have hq : 1 ≤ α - 1 := by linarith
  have hii : (b ^ (α - 1) - s ^ (α - 1)) * d ≤ (α - 1) * (s + |d|) ^ (α - 2) * d ^ 2 := by
    have hq2 : α - 1 - 1 = α - 2 := by ring
    rcases le_total 0 d with hd | hd
    · have ht := tangent_rpow (p := α - 1) hq hsd hs
      rw [hq2] at ht
      have hsb : s - b = -d := by rw [hbdef]; ring
      rw [hsb] at ht
      have hmono : b ^ (α - 2) ≤ (s + |d|) ^ (α - 2) := by
        apply rpow_le_rpow hsd _ (by linarith)
        rw [abs_of_nonneg hd]
      have : b ^ (α - 1) - s ^ (α - 1) ≤ (α - 1) * b ^ (α - 2) * d := by linarith
      calc (b ^ (α - 1) - s ^ (α - 1)) * d ≤ (α - 1) * b ^ (α - 2) * d * d :=
            mul_le_mul_of_nonneg_right this hd
        _ = (α - 1) * b ^ (α - 2) * d ^ 2 := by ring
        _ ≤ (α - 1) * (s + |d|) ^ (α - 2) * d ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
            exact mul_le_mul_of_nonneg_left hmono (by linarith)
    · have ht := tangent_rpow (p := α - 1) hq hs hsd
      rw [hq2] at ht
      have hbs : b - s = d := by rw [hbdef]; ring
      rw [hbs] at ht
      have hmono : s ^ (α - 2) ≤ (s + |d|) ^ (α - 2) := by
        apply rpow_le_rpow hs _ (by linarith)
        linarith [abs_nonneg d]
      have : s ^ (α - 1) - b ^ (α - 1) ≤ -((α - 1) * s ^ (α - 2) * d) := by linarith
      calc (b ^ (α - 1) - s ^ (α - 1)) * d = (s ^ (α - 1) - b ^ (α - 1)) * (-d) := by ring
        _ ≤ -((α - 1) * s ^ (α - 2) * d) * (-d) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = (α - 1) * s ^ (α - 2) * d ^ 2 := by ring
        _ ≤ (α - 1) * (s + |d|) ^ (α - 2) * d ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
            exact mul_le_mul_of_nonneg_left hmono (by linarith)
  -- (iii) split the power
  have hiii := two_rpow_mul_max_le (q := α - 2) (by linarith) hs (abs_nonneg d)
  have hdd : |d| ^ (α - 2) * d ^ 2 = |d| ^ α := by
    rcases (abs_nonneg d).lt_or_eq with hd | hd
    · have : d ^ 2 = |d| ^ (2:ℝ) := by
        rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, sq_abs]
      rw [this, ← rpow_add hd]; ring_nf
    · rw [← hd, zero_rpow (by linarith), zero_rpow (by linarith)]
      have : d = 0 := abs_eq_zero.mp hd.symm
      simp [this]
  have hfinal : (s + |d|) ^ (α - 2) * d ^ 2 ≤
      (2:ℝ) ^ (α - 2) * (s ^ (α - 2) * d ^ 2 + |d| ^ α) := by
    rw [← hdd]
    have := mul_le_mul_of_nonneg_right hiii (sq_nonneg d)
    linarith
  have hα0 : 0 ≤ α := by linarith
  have h2 : α * ((b ^ (α - 1) - s ^ (α - 1)) * d) ≤
      α * ((α - 1) * ((2:ℝ) ^ (α - 2) * (s ^ (α - 2) * d ^ 2 + |d| ^ α))) := by
    apply mul_le_mul_of_nonneg_left _ hα0
    calc (b ^ (α - 1) - s ^ (α - 1)) * d ≤ (α - 1) * (s + |d|) ^ (α - 2) * d ^ 2 := hii
      _ = (α - 1) * ((s + |d|) ^ (α - 2) * d ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (by linarith)
  unfold C1
  nlinarith

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
