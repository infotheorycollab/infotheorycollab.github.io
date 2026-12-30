import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.Converse
import InfoTheory.PaperProofs.InformationVelocityBscTandemSupport.B2Dual

/-!
# Theorem 2 (closed-form `B = 2` converse) and Corollary 1 (low-noise slope)
-/

namespace InfoTheory.PaperProofs.InformationVelocityBscTandem

open Filter Topology

/-- The closed form `v_ub^{(2)}` of the paper, as a function of `η = (1 - 2p)^2`. -/
noncomputable def vub2 (η : ℝ) : ℝ :=
  if η ≤ 1 / 3 then 2 * η / ((1 + η) * (2 - η))
  else η * (12 + 20 * η) / ((7 + 12 * η + 13 * η ^ 2) * (2 - η))

/-- The ratio `ρ(p)` of the low-noise expansion. -/
noncomputable def rho (p : ℝ) : ℝ :=
  4 * (1 - p) * (14 + 19 * (1 - 2 * p) ^ 2 + 13 * ((1 - 2 * p) ^ 2) ^ 2) /
    ((7 + 12 * (1 - 2 * p) ^ 2 + 13 * ((1 - 2 * p) ^ 2) ^ 2) * (2 - (1 - 2 * p) ^ 2))

theorem beta1_ge {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : η ≤ beta1 η := by
  have hR := two_le_Rub η
  have hd : 0 < 1 + (Rub η - 1) * η := by nlinarith
  unfold beta1
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Rub η - 1) (sub_nonneg.mpr h1)) h0.le]

theorem beta1_le_one {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) : beta1 η ≤ 1 := by
  have hR := two_le_Rub η
  have hd : 0 < 1 + (Rub η - 1) * η := by nlinarith
  unfold beta1
  rw [div_le_one hd]
  nlinarith

theorem vB_two (b1 b2 : ℝ) : vB ![b1, b2] = b1 / (2 - b2) := by
  unfold vB
  first
    | (simp [Fin.sum_univ_two]; done)
    | (simp [Fin.sum_univ_two]; norm_num; done)
    | (simp [Fin.sum_univ_two]; ring)

/-- `v_B` for the weights of Theorem 2 equals the closed form `v_ub^{(2)}`. -/
theorem vB_b2_eq {η : ℝ} (h0 : 0 < η) (h1 : η < 1) : vB ![beta1 η, η] = vub2 η := by
  rw [vB_two]
  have h2 : 0 < 2 - η := by linarith
  unfold vub2 beta1 Rub
  split_ifs with h
  · have hd : (1 : ℝ) + (2 - 1) * η = 1 + η := by ring
    rw [hd, div_div]
  · have hq : 0 < 7 * (1 + η) := by linarith
    have hd : 1 + ((12 + 20 * η) / (7 * (1 + η)) - 1) * η =
        (7 + 12 * η + 13 * η ^ 2) / (7 * (1 + η)) := by
      have hq' : (7 : ℝ) * (1 + η) ≠ 0 := hq.ne'
      field_simp <;> ring
    rw [hd, div_mul_eq_mul_div, div_div_div_cancel_right₀ hq.ne', div_div]
    ring

theorem vub2_lt {η : ℝ} (h0 : 0 < η) (h1 : η < 1) : vub2 η < η := by
  unfold vub2
  split_ifs with h
  · have hd : 0 < (1 + η) * (2 - η) := mul_pos (by linarith) (by linarith)
    rw [div_lt_iff₀ hd]
    nlinarith [mul_pos h0 (mul_pos h0 (by linarith : (0 : ℝ) < 1 - η))]
  · have hd : 0 < (7 + 12 * η + 13 * η ^ 2) * (2 - η) := by
      have : 0 < 7 + 12 * η + 13 * η ^ 2 := by nlinarith [sq_nonneg η]
      exact mul_pos this (by linarith)
    rw [div_lt_iff₀ hd]
    have hk : 0 < (1 - η) * (2 - η + 13 * η ^ 2) :=
      mul_pos (by linarith) (by nlinarith [sq_nonneg η])
    nlinarith [mul_pos h0 hk]

/-- Both branches of `v_ub^{(2)}` equal `3/10` at `η = 1/3`. -/
theorem vub2_third :
    vub2 (1 / 3) = 3 / 10 ∧
      (1 / 3 : ℝ) * (12 + 20 * (1 / 3)) / ((7 + 12 * (1 / 3) + 13 * (1 / 3) ^ 2) * (2 - 1 / 3))
        = 3 / 10 := by
  unfold vub2
  constructor
  · rw [if_pos (le_refl _)]; norm_num
  · norm_num

/-- `1 - v_ub^{(2)}(p) = p ρ(p)` on the low-noise branch `η > 1/3`. -/
theorem one_sub_vub2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hη : 1 / 3 < (1 - 2 * p) ^ 2) :
    1 - vub2 ((1 - 2 * p) ^ 2) = p * rho p := by
  unfold vub2 rho
  rw [if_neg (not_le.mpr hη)]
  set e := (1 - 2 * p) ^ 2 with he
  have he1 : e < 1 := by rw [he]; nlinarith
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hA : 0 < 7 + 12 * e + 13 * e ^ 2 := by nlinarith [sq_nonneg e]
  have hB : 0 < 2 - e := by linarith
  have hD := (mul_pos hA hB).ne'
  rw [← mul_div_assoc, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD, he]
  ring

theorem rho_zero : rho 0 = 23 / 4 := by unfold rho; norm_num

theorem rho_continuousAt : ContinuousAt rho 0 := by
  have hc : Continuous (fun p : ℝ =>
      4 * (1 - p) * (14 + 19 * (1 - 2 * p) ^ 2 + 13 * ((1 - 2 * p) ^ 2) ^ 2)) := by fun_prop
  have hd : Continuous (fun p : ℝ =>
      (7 + 12 * (1 - 2 * p) ^ 2 + 13 * ((1 - 2 * p) ^ 2) ^ 2) * (2 - (1 - 2 * p) ^ 2)) := by
    fun_prop
  have h0 : (7 + 12 * (1 - 2 * (0 : ℝ)) ^ 2 + 13 * ((1 - 2 * (0 : ℝ)) ^ 2) ^ 2) *
      (2 - (1 - 2 * (0 : ℝ)) ^ 2) ≠ 0 := by norm_num
  unfold rho
  exact hc.continuousAt.div hd.continuousAt h0

theorem rho_tendsto : Tendsto rho (𝓝 0) (𝓝 (23 / 4)) := by
  rw [← rho_zero]; exact rho_continuousAt

theorem weights_b2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (∀ j, 0 < (![beta1 ((1 - 2 * p) ^ 2), (1 - 2 * p) ^ 2] : Fin 2 → ℝ) j) ∧
    (∀ j, (![beta1 ((1 - 2 * p) ^ 2), (1 - 2 * p) ^ 2] : Fin 2 → ℝ) j ≤ 1) ∧
    Antitone (![beta1 ((1 - 2 * p) ^ 2), (1 - 2 * p) ^ 2] : Fin 2 → ℝ) := by
  have h0 : 0 < (1 - 2 * p) ^ 2 := pow_pos (by linarith) 2
  have h1 : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith
  have hb := beta1_ge h0 h1
  have hb1 := beta1_le_one h0 h1
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j
    · show 0 < beta1 ((1 - 2 * p) ^ 2); linarith
    · show 0 < (1 - 2 * p) ^ 2; exact h0
  · fin_cases j
    · show beta1 ((1 - 2 * p) ^ 2) ≤ 1; exact hb1
    · show (1 - 2 * p) ^ 2 ≤ 1; exact h1
  · fin_cases i <;> fin_cases j
    · exact le_refl _
    · show (1 - 2 * p) ^ 2 ≤ beta1 ((1 - 2 * p) ^ 2); exact hb
    · exact absurd hij (by decide)
    · exact le_refl _

/-- **Theorem 2(1)**: for every `p ∈ (0, 1/2)` and `m ≥ 1`, every velocity achievable for
`m`-bit messages over `BSC(p)` is at most `v_ub^{(2)}(p) < (1 - 2p)^2`. -/
theorem velocity_le_vub2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {m : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hach : Achievable p m v) :
    v ≤ vub2 ((1 - 2 * p) ^ 2) ∧ vub2 ((1 - 2 * p) ^ 2) < (1 - 2 * p) ^ 2 := by
  have h0 : 0 < (1 - 2 * p) ^ 2 := pow_pos (by linarith) 2
  have h1 : (1 - 2 * p) ^ 2 < 1 := by nlinarith
  obtain ⟨hpos, hle, hanti⟩ := weights_b2 hp0 hp1
  have := velocity_le (by norm_num) hp0 hp1 hpos hle hanti (dualOp_two p hp0 hp1) hm hach
  rw [vB_b2_eq h0 h1] at this
  exact ⟨this, vub2_lt h0 h1⟩

/-- **Theorem 2(1)**, strong-converse form. -/
theorem b2_strong_converse {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {v : ℝ}
    (hv : vub2 ((1 - 2 * p) ^ 2) < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m k T : ℕ) (S : Scheme m k T), 1 ≤ k →
      T ≤ ⌈(k : ℝ) / v⌉₊ →
        succProb p S ≤ (1 / 2) ^ m + (1 - (1 / 2) ^ m) * (C * Real.exp (-(c * k))) := by
  have h0 : 0 < (1 - 2 * p) ^ 2 := pow_pos (by linarith) 2
  have h1 : (1 - 2 * p) ^ 2 < 1 := by nlinarith
  obtain ⟨hpos, hle, hanti⟩ := weights_b2 hp0 hp1
  rw [← vB_b2_eq h0 h1] at hv
  exact b_step_converse (by norm_num) hp0 hp1 hpos hle hanti (dualOp_two p hp0 hp1) hv

/-- **Corollary 1** (low-noise slope). -/
theorem cor_slope {ε : ℝ} (hε : 0 < ε) : ∃ p0 : ℝ, 0 < p0 ∧ ∀ p : ℝ, 0 < p → p < p0 →
    ∀ m : ℕ, 1 ≤ m → ∀ v : ℝ, Achievable p m v → (23 / 4 - ε) * p ≤ 1 - v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp rho_continuousAt ε hε
  refine ⟨min δ (1 / 5), lt_min hδ (by norm_num), fun p hp0 hpp m hm v hach => ?_⟩
  have hpδ : p < δ := lt_of_lt_of_le hpp (min_le_left _ _)
  have hp5 : p < 1 / 5 := lt_of_lt_of_le hpp (min_le_right _ _)
  have hη : 1 / 3 < (1 - 2 * p) ^ 2 := by nlinarith
  obtain ⟨hv, -⟩ := velocity_le_vub2 hp0 (by linarith) hm hach
  have hr := @hball p (by rw [Real.dist_eq, sub_zero, abs_of_pos hp0]; exact hpδ)
  rw [rho_zero, Real.dist_eq, abs_lt] at hr
  have := one_sub_vub2 hp0 (by linarith) hη
  nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hr.1) hp0.le]

end InfoTheory.PaperProofs.InformationVelocityBscTandem
