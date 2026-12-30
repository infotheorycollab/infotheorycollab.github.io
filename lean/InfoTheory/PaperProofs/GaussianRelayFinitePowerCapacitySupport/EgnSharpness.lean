import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EgnPerturbation
import Mathlib.Tactic.LinearCombination

/-! Sharpness of the exact EGN threshold. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

private theorem egn_strict_of_weak_relay {a b P₁ P₂ : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    decodeForwardRate a (relayStrength b P₁ P₂) P₁ < egnRate a b P₁ P₂ := by
  let t : EgnTuple := ⟨P₁, P₂, 0, 1, 1, 0⟩
  let L := 1 + a ^ 2 * P₁
  let z := (1 + P₁) / L
  have hL : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hP₁.le)
  have hF : t.F = P₁ := by simp [EgnTuple.F, t]
  have hG : t.G b = b ^ 2 * P₂ := by
    dsimp [EgnTuple.G, t]
    rw [zero_mul, zero_add, mul_pow, Real.sq_sqrt hP₂.le]
  have hw : t.w ^ 2 = P₁ := by
    change (Real.sqrt (1 * t.F)) ^ 2 = P₁
    rw [one_mul, hF, Real.sq_sqrt hP₁.le]
  have hR : t.residual a = L := by
    unfold EgnTuple.residual
    change (a * t.w + 0) ^ 2 + 1 = 1 + a ^ 2 * P₁
    rw [add_zero, mul_pow, hw, add_comm]
  have hQ : t.quadratic a b z = -(b ^ 2 * P₂ * P₁) := by
    unfold EgnTuple.quadratic EgnTuple.quadraticLead EgnTuple.quadraticLinear
    rw [hF, hG]
    dsimp only [t, z, L]
    field_simp [hL.ne']
    ring
  have hFirst : z ≤ t.firstBound a b := by
    unfold EgnTuple.firstBound
    rw [hF, hG]
    apply div_le_div_of_nonneg_right _ hL.le
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hP₂.le)
  have hSecond : z ≤ t.secondBound a b := by
    apply EgnTuple.le_secondBound_of_quadratic_nonpos hP₁.le
    rw [hQ]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) hP₂.le) hP₁.le)
  have ht : t.Feasible a b P₁ P₂ := by
    refine ⟨⟨hP₁.le, le_rfl⟩, ⟨hP₂.le, le_rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [t]
    · norm_num [t]
    · norm_num [t]
    · norm_num [t]
    · rw [hw, hR]
      exact le_min hFirst hSecond
  have hObj : t.objective a / (2 * Real.log 2) = gaussianRate P₁ := by
    unfold EgnTuple.objective gaussianRate
    rw [hF, hw, hR]
    dsimp only [t, L]
    rw [Real.log_one, add_zero, add_sub_cancel_left]
  have hA : a ^ 2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ ha.le zero_le_one).mpr ha'
  rw [decode_forward_at_zero hP₁.le (by nlinarith only [hA, sq_nonneg (relayStrength b P₁ P₂)])]
  have hLog := Real.log_lt_log
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg a) hP₁.le))
    (show 1 + a ^ 2 * P₁ < 1 + P₁ by nlinarith only [mul_lt_mul_of_pos_right hA hP₁])
  have hImprove : gaussianRate (a ^ 2 * P₁) < gaussianRate P₁ :=
    div_lt_div_of_pos_right hLog (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  refine hImprove.trans_le ?_
  unfold egnRate
  rw [← hObj]
  exact le_csSup (egn_objectives_bddAbove hb.le hP₁) ⟨t, ht, rfl⟩

private theorem egn_strict_of_saturation {a b P₁ P₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hSaturation : a ^ 2 < 1 + relayStrength b P₁ P₂ ^ 2) :
    decodeForwardRate a (relayStrength b P₁ P₂) P₁ < egnRate a b P₁ P₂ := by
  rw [decode_forward_at_zero hP₁.le hSaturation.le]
  have hSqrt : Real.sqrt (a ^ 2 * P₁) = a * Real.sqrt P₁ := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hStrict : relaySnr a 0 < destinationSnr (relayStrength b P₁ P₂) 0 := by
    simpa [relaySnr, destinationSnr] using hSaturation
  have hK : 0 < 1 + a ^ 2 * P₁ := by positivity
  have hObjective : let F₀ := (1 - (0 : ℝ) ^ 2) * P₁
      let K := 1 + a ^ 2 * F₀
      0 < -(2 * a ^ 2 * 0 * P₁ * 0) + K * (F₀ - (a * Real.sqrt F₀ - Real.sqrt (a ^ 2 * P₁)) ^ 2) := by
    dsimp only
    simpa [hSqrt] using mul_pos hK hP₁
  have h := egn_lt_improvement_of_perturbation (ρ₀ := 0) (γ := 0) (c := a ^ 2 * P₁)
    ha hb hP₁ hP₂ (by norm_num) le_rfl (mul_nonneg (sq_nonneg _) hP₁.le)
    hStrict.le hObjective (Or.inl hStrict)
  simpa [relaySnr] using h

private theorem egn_strict_in_transition {a b P₁ P₂ : ℝ}
    (ha : 1 < a) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hOutside : thresholdSq a < relayStrength b P₁ P₂ ^ 2)
    (hSat : relayStrength b P₁ P₂ ^ 2 ≤ a ^ 2 - 1) :
    decodeForwardRate a (relayStrength b P₁ P₂) P₁ < egnRate a b P₁ P₂ := by
  let s := relayStrength b P₁ P₂
  let ρ := crossingCorrelation a s
  let μ := crossingWeight a s
  let A := a ^ 2
  let F := (1 - ρ ^ 2) * P₁
  let K := 1 + A * F
  let Z := s + A * ρ
  let c := (μ * a) ^ 2 * F
  let H := F - (a * Real.sqrt F - Real.sqrt c) ^ 2
  let M := H + c
  let G := μ * M - c
  let γ := K * (M + G / 2) / (2 * Z * P₁)
  have ha₀ : 0 < a := by linarith
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hs : 0 < s := mul_pos hb (Real.sqrt_pos.mpr (div_pos hP₂ hP₁))
  obtain ⟨hρ, hCross, _⟩ := crossingCorrelation_spec ha hs.le hSat
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg hs (mul_nonneg hA₀.le hρ.1)
  have hμ₀ : 0 < μ := div_pos hs hZ
  have hμSlope : (1 - μ) * Z = A * ρ := by
    have h : μ * Z = s := div_mul_cancel₀ _ hZ.ne'
    dsimp only [Z] at h ⊢
    nlinarith only [h]
  have hμLarge : 1 - 1 / A < μ := by
    apply lt_of_not_ge
    intro h
    exact (not_le.mpr hOutside) ((thresholdSq_iff_crossingWeight ha hs.le hSat).mpr h)
  have hμA : A - 1 < μ * A := by
    have h := (lt_div_iff₀ hA₀).mp (show 1 - μ < 1 / A by linarith)
    nlinarith only [h]
  have hρSq : ρ ^ 2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hρ.1 zero_le_one).mpr hρ.2
  have hF : 0 < F := mul_pos (sub_pos.mpr hρSq) hP₁
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA₀.le hF.le)
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) hF.le
  have hSqrt : Real.sqrt c = (μ * a) * Real.sqrt F := by
    dsimp only [c]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hμ₀.le ha₀.le)]
  have hM : M = (2 * μ * A - (A - 1)) * F := by
    dsimp only [M, H]
    rw [hSqrt, show a * Real.sqrt F - μ * a * Real.sqrt F =
      ((1 - μ) * a) * Real.sqrt F by ring, mul_pow, Real.sq_sqrt hF.le]
    dsimp only [c, A]
    ring
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (by linarith only [hμA, hA]) hF
  have hG : G = μ * (μ * A - (A - 1)) * F := by
    dsimp only [G]
    rw [hM]
    dsimp only [A, c]
    ring
  have hGpos : 0 < G := by
    rw [hG]
    exact mul_pos (mul_pos hμ₀ (sub_pos.mpr hμA)) hF
  have hγ : 0 < γ := div_pos (mul_pos hK (add_pos hMpos (half_pos hGpos))) (by positivity)
  have hγEq : (2 * Z * P₁) * γ = K * (M + G / 2) :=
    mul_div_cancel₀ _ (by positivity : 2 * Z * P₁ ≠ 0)
  have hSlope : 0 < 2 * Z * P₁ * γ +
      K * ((a * Real.sqrt F - Real.sqrt c) ^ 2 - c - F) := by
    rw [hγEq]
    have h := mul_pos hK (half_pos hGpos)
    dsimp only [M, H] at ⊢
    nlinarith only [h]
  have hObjective : 0 < -(2 * A * ρ * P₁ * γ) + K * H := by
    have hObj : -(2 * A * ρ * P₁ * γ) + K * H = K * G * ((1 + μ) / 2) := calc
      _ = -((1 - μ) * (2 * Z * P₁ * γ)) + K * H := by
        linear_combination 2 * P₁ * γ * hμSlope
      _ = _ := by rw [hγEq]; dsimp only [G, M]; ring
    rw [hObj]
    exact mul_pos (mul_pos hK hGpos) (div_pos (by linarith) (by norm_num))
  rw [decode_forward_at_crossing ha hs.le hSat hP₁.le]
  exact egn_lt_improvement_of_perturbation ha₀ hb hP₁ hP₂ hρ hγ.le hc hCross.le
    hObjective (Or.inr ⟨hCross, hSlope⟩)

private theorem egn_eq_df_iff_relayStrength {a b P₁ P₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    egnRate a b P₁ P₂ = decodeForwardRate a (relayStrength b P₁ P₂) P₁ ↔
      1 < a ∧ relayStrength b P₁ P₂ ^ 2 ≤ thresholdSq a := by
  refine ⟨?_, fun ⟨ha', hOutside⟩ ↦ egn_eq_df_of_threshold ha' hb.le hP₁ hP₂.le hOutside⟩
  intro hEq
  have ha' : 1 < a := by
    by_contra! h
    rcases h.lt_or_eq with h | rfl
    · exact (egn_strict_of_weak_relay ha h hb hP₁ hP₂).ne hEq.symm
    · have hs : 0 < relayStrength b P₁ P₂ := mul_pos hb (Real.sqrt_pos.mpr (div_pos hP₂ hP₁))
      have hv : (1 : ℝ) ^ 2 < 1 + relayStrength b P₁ P₂ ^ 2 := by
        linarith only [pow_pos hs 2]
      exact (egn_strict_of_saturation ha hb hP₁ hP₂ hv).ne hEq.symm
  refine ⟨ha', ?_⟩
  by_contra! hOutside
  by_cases hSat : relayStrength b P₁ P₂ ^ 2 ≤ a ^ 2 - 1
  · exact (egn_strict_in_transition ha' hb hP₁ hP₂ hOutside hSat).ne hEq.symm
  · exact (egn_strict_of_saturation ha hb hP₁ hP₂ (by linarith)).ne hEq.symm

/-- The square of the dimensionless relay strength is the normalized relay power. -/
theorem relayStrength_sq (b : ℝ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    relayStrength b P₁ P₂ ^ 2 = b ^ 2 * P₂ / P₁ := by
  rw [relayStrength, mul_pow, Real.sq_sqrt (div_nonneg hP₂ hP₁.le), mul_div_assoc]

/-- Exact sharpness of the threshold for the EGN bound (Theorem 2). -/
theorem egn_eq_df_iff {a b P₁ P₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    egnRate a b P₁ P₂ = decodeForwardRate a (relayStrength b P₁ P₂) P₁ ↔
      1 < a ∧ b ^ 2 * P₂ / P₁ ≤ thresholdSq a := by
  rw [← relayStrength_sq b hP₁ hP₂.le]
  exact egn_eq_df_iff_relayStrength ha hb hP₁ hP₂

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
