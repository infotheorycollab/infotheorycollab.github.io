import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Numerics

/-!
# Theorem 1(a), negative `ρ`: the family `σ₁ = σ₂ = 1`, `s = (t - r)/(1 + r)`

At `ρ = -t` this instance is in the negative difference regime with normalized `r` (any `r < t`)
and `c = 1`.  Every common shift `g` that moves the scheme pair `R*` into `RBTG(γ₀ V)` satisfies
`g ≥ ½ log₂ L(r) - 1.025` with `L(r)² = (1 + r)/(4(1 - r))`, and for `r ≥ 0.9712` the scheme pair
itself lies outside `RBTG(γ₀ V)`.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- `γ̄ = 3.216 · 10⁻⁴`. -/
abbrev gbar : ℝ := 3216 / 10 ^ 7

lemma neg_instance {t r s : ℝ} (ht1 : t < 1) (hr0 : 0 < r) (hrt : r < t)
    (hsdef : s = (t - r) / (1 + r)) :
    0 < s ∧ s + ceoK 1 1 (-t) < 0 ∧ ceoR s 1 1 (-t) = r ∧ ceoC s 1 1 (-t) = 1 := by
  have hk : ceoK 1 1 (-t) = -t := by simp [ceoK]
  have hs : 0 < s := by rw [hsdef]; exact div_pos (by linarith) (by linarith)
  have hst : s < t := by
    rw [hsdef, div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨hs, by rw [hk]; linarith, ?_, ?_⟩
  · unfold ceoR
    rw [hk, Real.sqrt_mul_self (by linarith), abs_of_neg (by linarith), div_eq_iff (by linarith),
      hsdef]
    field_simp
    ring
  · unfold ceoC
    rw [hk, abs_of_pos (by linarith), div_self (by linarith), div_self (by linarith),
      Real.sqrt_one, mul_one]

/-- Exact form of the distortion-normalized BT quantity on the family. -/
lemma neg_A_ge {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hγ0 : 0 < γ) (hγ : γ ≤ gbar) :
    (1 + r) / (4 * (1 - r)) * (4 * (1 - gbar) / gbar ^ 2) ≤
      4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1))) /
        (γ * (1 + 1 ^ 2 - 2 * r * 1)) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hg0 : (0 : ℝ) < gbar := by unfold gbar; norm_num
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (pow_pos hg0 2))
    (pow_pos (mul_pos hγ0 (by linarith)) 2)]
  have key : (1 + r) * (1 - gbar) * γ ^ 2 ≤ (1 + r - 2 * r * γ) * gbar ^ 2 := by
    have k1 : (1 - gbar) * γ ^ 2 ≤ (1 - γ) * gbar ^ 2 := by
      have : 0 ≤ (gbar - γ) * (γ + gbar - γ * gbar) := by
        apply mul_nonneg (by linarith)
        have : γ * gbar ≤ γ * 1 := mul_le_mul_of_nonneg_left (by norm_num) hγ0.le
        norm_num at this ⊢; nlinarith
      nlinarith
    have k2 : (1 + r) * (1 - γ) ≤ 1 + r - 2 * r * γ := by nlinarith
    calc (1 + r) * (1 - gbar) * γ ^ 2 = (1 + r) * ((1 - gbar) * γ ^ 2) := by ring
      _ ≤ (1 + r) * ((1 - γ) * gbar ^ 2) := mul_le_mul_of_nonneg_left k1 (by linarith)
      _ = (1 + r) * (1 - γ) * gbar ^ 2 := by ring
      _ ≤ (1 + r - 2 * r * γ) * gbar ^ 2 := mul_le_mul_of_nonneg_right k2 (by positivity)
  have h16 := mul_le_mul_of_nonneg_left key (sq_nonneg (1 - r))
  nlinarith [h16]

/-- `2¹⁶ X̄ ≤ (4(1 - γ̄)/γ̄²) · 17.12` and `log₂ 17.12 ≤ 4.1`. -/
lemma neg_const_le : log2 (2 ^ 16 * Xbar) ≤ log2 (4 * (1 - gbar) / gbar ^ 2) + 41 / 10 := by
  have h1 : 2 ^ 16 * Xbar ≤ 4 * (1 - gbar) / gbar ^ 2 * (1712 / 100) := by
    unfold Xbar gbar; norm_num
  have h2 := log2_le_log2 (by unfold Xbar; norm_num) h1
  rw [log2_mul' (a := 4 * (1 - gbar) / gbar ^ 2) (b := 1712 / 100) (by unfold gbar; norm_num)
    (by norm_num)] at h2
  have h3 := log2_le_of_pow_le (y := (1712 / 100 : ℝ)) (by norm_num) (n := 10) (m := 41)
    (by norm_num) (by norm_num)
  norm_num at h3
  linarith

lemma gap_combine {a k A R1 R2 X Y g : ℝ} (hlog : a + k ≤ A)
    (hsum : 1 / 2 * A ≤ R1 + g + (R2 + g)) (hR : 2 * (R1 + R2) = X) (hX : X ≤ Y)
    (hc : Y ≤ k + 41 / 10) : 1 / 4 * a - 41 / 40 ≤ g := by
  linarith

lemma gap_combine' {a k A θl R1 R2 X Y g : ℝ} (hlog : a + k ≤ A)
    (hsum : 1 / 2 * (θl + A) < R1 + g + (R2 + g)) (hR : 2 * (R1 + R2) = X) (hX : X ≤ Y)
    (hc : Y ≤ k + 41 / 10) : 1 / 4 * a - 41 / 40 + 1 / 4 * θl ≤ g := by
  linarith

lemma sum_contra {A S X : ℝ} (h1 : 1 / 2 * A ≤ S) (h2 : 2 * S = X) (h3 : X < A) : False := by
  linarith

lemma sep_contra {X R1 R2 : ℝ} (h1 : 1 / 2 * X < R1 + R2) (h2 : 2 * (R1 + R2) = X) : False := by
  linarith

/-- **Theorem 1(a), negative `ρ`, per instance.** -/
theorem neg_family_gap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (g : ℝ)
    (hg : (Rstar.1 + g, Rstar.2 + g) ∈
      RBTG r 1 (gamma0 256 (11 / 2) * (1 + 1 ^ 2 - 2 * r * 1))) :
    (1 / 4) * log2 ((1 + r) / (4 * (1 - r))) - 41 / 40 ≤ g := by
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have h1r : 0 < 1 - r := by linarith
  have hV : 0 < 1 + 1 ^ 2 - 2 * r * 1 := by linarith
  have hd : 0 < γ * (1 + 1 ^ 2 - 2 * r * 1) := mul_pos hγ0 hV
  have hpos : 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1)) < 1 ^ 2 * (1 - r ^ 2) := by
    have e1 : 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1)) = (1 - r) * (2 * r * γ) := by ring
    have e2 : (1 : ℝ) ^ 2 * (1 - r ^ 2) = (1 - r) * (1 + r) := by ring
    rw [e1, e2]
    apply mul_lt_mul_of_pos_left _ h1r
    have : 2 * r * γ ≤ 2 * r * gbar := by gcongr
    unfold gbar at this; nlinarith
  have hsum := RBTG_sum_ge hr0 hr1 one_pos hd hpos hg
  have hA := neg_A_ge hr0 hr1 hγ0 hγ
  have hL2 : 0 < (1 + r) / (4 * (1 - r)) := by positivity
  have hK : 0 < 4 * (1 - gbar) / gbar ^ 2 := by unfold gbar; norm_num
  have hlog := log2_le_log2 (mul_pos hL2 hK) hA
  rw [log2_mul' hL2 hK] at hlog
  have hR := two_Rsum_eq
  have hX : log2 (2 ^ 16 * Xc) ≤ log2 (2 ^ 16 * Xbar) :=
    log2_le_log2 (by have := Xc_pos; positivity) (by have := Xc_le; nlinarith)
  have hc := neg_const_le
  simp only at hsum
  have hsum' : (1 / 2) * log2 (4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * (γ * (1 + 1 ^ 2 - 2 * r * 1))) /
      (γ * (1 + 1 ^ 2 - 2 * r * 1)) ^ 2) ≤ Rstar.1 + g + (Rstar.2 + g) := hsum
  exact gap_combine hlog hsum' hR hX hc

/-- **Theorem 1(a), negative `ρ`, separation for `|ρ| > 0.9712`.** -/
theorem neg_separation {t : ℝ} (ht : 9712 / 10000 < t) (ht1 : t < 1) :
    ∃ s : ℝ, 0 < s ∧ s + ceoK 1 1 (-t) < 0 ∧
      Rstar ∈ sqRegion (ceoR s 1 1 (-t)) (ceoC s 1 1 (-t)) (gamma0 256 (11 / 2) *
        (1 + ceoC s 1 1 (-t) ^ 2 - 2 * ceoR s 1 1 (-t) * ceoC s 1 1 (-t))) ∧
      Rstar ∉ RBTG (ceoR s 1 1 (-t)) (ceoC s 1 1 (-t)) (gamma0 256 (11 / 2) *
        (1 + ceoC s 1 1 (-t) ^ 2 - 2 * ceoR s 1 1 (-t) * ceoC s 1 1 (-t))) := by
  set r := (t + 9712 / 10000) / 2 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hrt : r < t := by rw [hrdef]; linarith
  have hr1 : r < 1 := by linarith
  have hrlo : 9712 / 10000 ≤ r := by rw [hrdef]; linarith
  obtain ⟨hs, hsk, hR, hC⟩ := neg_instance (s := (t - r) / (1 + r)) ht1 hr0 hrt rfl
  refine ⟨(t - r) / (1 + r), hs, hsk, ?_⟩
  rw [hR, hC]
  refine ⟨Rstar_mem hr0 hr1, ?_⟩
  intro hmem
  have hγ0 := gamma0_pos
  have hγ := gamma0_le
  set γ := gamma0 256 (11 / 2)
  have h1r : 0 < 1 - r := by linarith
  set d := γ * (1 + 1 ^ 2 - 2 * r * 1) with hddef
  have hd : 0 < d := mul_pos hγ0 (by linarith)
  have hdform : d = 2 * γ * (1 - r) := by rw [hddef]; ring
  have hpos : 1 * r * d < 1 ^ 2 * (1 - r ^ 2) := by
    rw [hdform]
    have : r * γ ≤ r * gbar := by gcongr
    unfold gbar at this; nlinarith
  have hsum := RBTG_sum_ge hr0 hr1 one_pos hd hpos hmem
  -- the BT quantity exceeds `2¹⁶ X`
  have hnum : 2 ^ 16 * Xc * d ^ 2 < 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) := by
    have hX := Xc_le
    have hXp := Xc_pos
    have hγ2 : γ ^ 2 ≤ gbar ^ 2 := pow_le_pow_left₀ hγ0.le hγ 2
    have e1 : 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) = 4 * (1 - r) * (1 + r - 2 * r * γ) := by
      rw [hdform]; ring
    have e2 : 2 ^ 16 * Xc * d ^ 2 = 4 * (1 - r) * (2 ^ 16 * Xc * γ ^ 2 * (1 - r)) := by
      rw [hdform]; ring
    rw [e1, e2]
    apply mul_lt_mul_of_pos_left _ (by linarith)
    have hlin : 2 ^ 16 * Xbar * gbar ^ 2 * (1 - r) < 1 + r - 2 * r * gbar := by
      unfold Xbar gbar; norm_num; nlinarith
    have hXg : Xc * γ ^ 2 ≤ Xbar * gbar ^ 2 := mul_le_mul hX hγ2 (by positivity) (by unfold Xbar; norm_num)
    have : r * γ ≤ r * gbar := by gcongr
    nlinarith
  have hA : 2 ^ 16 * Xc < 4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) / d ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; exact hnum
  have hlt := log2_lt_log2 (by have := Xc_pos; positivity) hA
  have hR2 := two_Rsum_eq
  have hsum' : (1 / 2) * log2 (4 * (1 ^ 2 * (1 - r ^ 2) - 1 * r * d) / d ^ 2) ≤
      Rstar.1 + Rstar.2 := hsum
  exact sum_contra hsum' hR2 hlt

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
