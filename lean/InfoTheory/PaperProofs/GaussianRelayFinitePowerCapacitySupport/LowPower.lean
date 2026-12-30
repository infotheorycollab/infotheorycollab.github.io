import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EgnBound

/-! The low-power relay split and its relation to the finite-power threshold. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- Squared normalized relay strength at the DF-optimal low-power split. -/
def lowPowerDfStrengthSq (a b : ℝ) : ℝ :=
  b ^ 4 * (a ^ 2 - 1) / (a ^ 2 + 2 * b ^ 2 + b ^ 4)

/-- The relay-to-source power ratio at which the two low-power DF constraints meet optimally. -/
def lowPowerDfSplit (a b : ℝ) : ℝ :=
  b ^ 2 * (a ^ 2 - 1) / (a ^ 2 + 2 * b ^ 2 + b ^ 4)

theorem low_power_df_strength_sq (a b : ℝ) :
    b ^ 2 * lowPowerDfSplit a b = lowPowerDfStrengthSq a b := by
  unfold lowPowerDfSplit lowPowerDfStrengthSq
  ring

/-- The algebraic threshold equivalence in Corollary 1. -/
theorem low_power_df_split_iff {a b : ℝ} (ha : 1 < a) :
    lowPowerDfStrengthSq a b ≤ thresholdSq a ↔ b ^ 2 ≤ a ^ 2 * (a ^ 2 - 1) := by
  let A := a ^ 2
  let B := b ^ 2
  let D := A - 1
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hB : 0 ≤ B := sq_nonneg _
  have hD : 0 < D := sub_pos.mpr hA
  have hDen₁ : 0 < A + 2 * B + B ^ 2 := by nlinarith only [hA, hB, sq_nonneg B]
  have hDen₂ : 0 < A ^ 2 + D ^ 3 := add_pos_of_nonneg_of_pos (sq_nonneg A) (pow_pos hD _)
  have hFactor : 0 < A * D + (2 * A - 1) * B :=
    add_pos_of_pos_of_nonneg (mul_pos hA₀ hD) (mul_nonneg (by linarith) hB)
  have hIdentity : A * D ^ 3 * (A + 2 * B + B ^ 2) - B ^ 2 * D * (A ^ 2 + D ^ 3) =
      D * ((A * D - B) * (A * D + (2 * A - 1) * B)) := by
    dsimp only [D]
    ring
  unfold lowPowerDfStrengthSq thresholdSq
  rw [show a ^ 4 = A ^ 2 by dsimp [A]; ring, show b ^ 4 = B ^ 2 by dsimp [B]; ring]
  change B ^ 2 * D / (A + 2 * B + B ^ 2) ≤ A * D ^ 3 / (A ^ 2 + D ^ 3) ↔ B ≤ A * D
  rw [div_le_div_iff₀ hDen₁ hDen₂, ← sub_nonneg, hIdentity,
    mul_nonneg_iff_of_pos_left hD, mul_nonneg_iff_of_pos_right hFactor, sub_nonneg]

/-- The coefficient of total power in the optimized low-power DF expansion, in twice nats. -/
def lowPowerEfficiency (a b : ℝ) : ℝ := a ^ 2 * (1 + b ^ 2) / (a ^ 2 + b ^ 2)

/-- The energy-optimal Lagrange weight is admissible exactly up to the stated gain threshold. -/
theorem low_power_weight_admissible {a b : ℝ} (ha : 1 < a) (h : b ^ 2 ≤ a ^ 2 * (a ^ 2 - 1)) :
    b ^ 2 / (a ^ 2 + b ^ 2) ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2) := by
  have hA : 0 < a ^ 2 := pow_pos (by linarith) 2
  have hDen : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg hA (sq_nonneg _)
  refine ⟨div_nonneg (sq_nonneg _) hDen.le, ?_⟩
  rw [show 1 - 1 / a ^ 2 = (a ^ 2 - 1) / a ^ 2 by rw [sub_div, div_self hA.ne']]
  exact (div_le_div_iff₀ hDen hA).mpr (by nlinarith only [h])

/-- The weighted finite-power cut cannot exceed the low-power efficiency times total power. -/
theorem low_power_weighted_le {a b P₁ P₂ : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    weightedCutRate a (relayStrength b P₁ P₂) P₁ (b ^ 2 / (a ^ 2 + b ^ 2)) ≤
      lowPowerEfficiency a b * (P₁ + P₂) / (2 * Real.log 2) := by
  let A := a ^ 2
  let B := b ^ 2
  let s := relayStrength b P₁ P₂
  let μ := B / (A + B)
  have hA : 0 < A := pow_pos (by linarith) 2
  have hB : 0 ≤ B := sq_nonneg _
  have hDen : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  have hμ : 0 ≤ μ := div_nonneg hB hDen.le
  have hWeight : 1 - μ = A / (A + B) := by
    dsimp only [μ]
    rw [← div_self hDen.ne', ← sub_div, add_sub_cancel_right]
  have hc : 0 ≤ 1 - μ := hWeight ▸ div_nonneg hA.le hDen.le
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  change weightedCutRate a s P₁ μ ≤ _
  unfold weightedCutRate
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    let q₁ := relaySnr a ρ * P₁
    let q₂ := destinationSnr s ρ * P₁
    have hq₁ : 0 ≤ q₁ := mul_nonneg (relaySnr_nonneg a hρ) hP₁.le
    have hq₂ : 0 ≤ q₂ := mul_nonneg (destinationSnr_nonneg hs hρ.1) hP₁.le
    have hSq : 0 ≤ B * ρ ^ 2 * P₁ + P₂ - 2 * ρ * b * (Real.sqrt P₁ * Real.sqrt P₂) := by
      calc
        0 ≤ (ρ * b * Real.sqrt P₁ - Real.sqrt P₂) ^ 2 := sq_nonneg _
        _ = _ := by
          calc
            _ = b ^ 2 * ρ ^ 2 * (Real.sqrt P₁) ^ 2 + (Real.sqrt P₂) ^ 2 -
                2 * ρ * b * (Real.sqrt P₁ * Real.sqrt P₂) := by ring
            _ = _ := by rw [Real.sq_sqrt hP₁.le, Real.sq_sqrt hP₂]
    have hSnr : (1 - μ) * q₂ + μ * q₁ ≤ lowPowerEfficiency a b * (P₁ + P₂) := by
      rw [hWeight]
      change A / (A + B) * q₂ + B / (A + B) * q₁ ≤ A * (1 + B) / (A + B) * (P₁ + P₂)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hDen.le
      change A * (destinationSnr (relayStrength b P₁ P₂) ρ * P₁) + B * q₁ ≤ _
      rw [destinationSnr_relayStrength b ρ hP₁ hP₂]
      dsimp only [q₁, relaySnr]
      nlinarith only [mul_nonneg hA.le hSq]
    have hLog₁ : Real.log (1 + q₁) ≤ q₁ := by
      simpa only [add_sub_cancel_left] using (Real.log_le_sub_one_of_pos (show 0 < 1 + q₁ by linarith))
    have hLog₂ : Real.log (1 + q₂) ≤ q₂ := by
      simpa only [add_sub_cancel_left] using (Real.log_le_sub_one_of_pos (show 0 < 1 + q₂ by linarith))
    calc
      weightedGaussianRate a s P₁ μ ρ =
          ((1 - μ) * Real.log (1 + q₂) + μ * Real.log (1 + q₁)) / (2 * Real.log 2) := by
        unfold weightedGaussianRate gaussianRate
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        ((add_le_add (mul_le_mul_of_nonneg_left hLog₂ hc) (mul_le_mul_of_nonneg_left hLog₁ hμ)).trans hSnr)
        (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))

/-- At the optimal split, the finite-power DF rate has the same effective SNR per total power. -/
theorem decode_forward_at_low_power_split {a b P : ℝ} (ha : 1 < a) (hb : 0 < b) (hP : 0 < P) :
    decodeForwardRate a (relayStrength b P (lowPowerDfSplit a b * P)) P =
      gaussianRate (lowPowerEfficiency a b * (1 + lowPowerDfSplit a b) * P) := by
  let A := a ^ 2
  let B := b ^ 2
  let D := A + 2 * B + B ^ 2
  let γ := lowPowerDfSplit a b
  let s := relayStrength b P (γ * P)
  let ρ := Real.sqrt γ / b
  have hA : 1 < A := by dsimp [A]; nlinarith only [ha, sq_nonneg (a - 1)]
  have hA₀ : 0 < A := by linarith
  have hB : 0 < B := pow_pos hb _
  have hD : 0 < D := by dsimp only [D]; positivity
  have hγ_f : γ = B * (A - 1) / D := by
    unfold γ lowPowerDfSplit D
    rw [show b ^ 4 = B ^ 2 by dsimp [B]; ring]
  have hγ : 0 < γ := by rw [hγ_f]; exact div_pos (mul_pos hB (sub_pos.mpr hA)) hD
  have hs_f : s = b * Real.sqrt γ := by
    dsimp only [s, relayStrength]
    rw [mul_div_cancel_right₀ _ hP.ne']
  have hs : 0 < s := by rw [hs_f]; exact mul_pos hb (Real.sqrt_pos.mpr hγ)
  have hρ : 0 < ρ := div_pos (Real.sqrt_pos.mpr hγ) hb
  have hρSq : ρ ^ 2 = γ / B := by dsimp only [ρ, B]; rw [div_pow, Real.sq_sqrt hγ.le]
  have hsSq : s ^ 2 = B * γ := by rw [hs_f, mul_pow, Real.sq_sqrt hγ.le]
  have hProduct : s * ρ = γ := by
    rw [hs_f]
    dsimp only [ρ]
    calc
      _ = Real.sqrt γ * Real.sqrt γ * (b * b⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [mul_inv_cancel₀ hb.ne', mul_one, ← pow_two, Real.sq_sqrt hγ.le]
  have hSat : s ^ 2 < a ^ 2 - 1 := by
    rw [hsSq, hγ_f, ← mul_div_assoc]
    apply (div_lt_iff₀ hD).mpr
    have hPositive := mul_pos (sub_pos.mpr hA) (add_pos hA₀ (mul_pos (show (0 : ℝ) < 2 by norm_num) hB))
    dsimp only [D, A] at *
    nlinarith only [hPositive]
  have hCross : relaySnr a ρ = destinationSnr s ρ := by
    unfold relaySnr destinationSnr
    rw [hρSq, hsSq, mul_assoc 2, hProduct]
    change A * (1 - γ / B) = 1 + B * γ + 2 * γ
    rw [hγ_f]
    field_simp [hB.ne', hD.ne']
    dsimp only [D]
    ring
  obtain ⟨hρStar, hCrossStar, _⟩ := crossingCorrelation_spec ha hs.le hSat.le
  let ρStar := crossingCorrelation a s
  have hFactor : (ρ - ρStar) * (A * (ρ + ρStar) + 2 * s) = 0 := by
    unfold relaySnr destinationSnr at hCross hCrossStar
    change A * (1 - ρ ^ 2) = 1 + s ^ 2 + 2 * s * ρ at hCross
    change A * (1 - ρStar ^ 2) = 1 + s ^ 2 + 2 * s * ρStar at hCrossStar
    nlinarith only [hCross, hCrossStar]
  have hPos : 0 < A * (ρ + ρStar) + 2 * s :=
    add_pos_of_nonneg_of_pos (mul_nonneg hA₀.le (add_nonneg hρ.le hρStar.1)) (by positivity)
  have hρEq : ρ = ρStar := sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right hPos.ne')
  rw [decode_forward_at_crossing ha hs.le hSat.le hP.le]
  change gaussianRate (relaySnr a ρStar * P) = gaussianRate (lowPowerEfficiency a b * (1 + γ) * P)
  rw [← hρEq]
  congr 2
  unfold relaySnr lowPowerEfficiency
  rw [hρSq]
  change A * (1 - γ / B) = A * (1 + B) / (A + B) * (1 + γ)
  rw [hγ_f]
  have hAB : 0 < A + B := add_pos hA₀ hB
  field_simp [hAB.ne', hB.ne', hD.ne']
  dsimp only [D]
  ring

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
