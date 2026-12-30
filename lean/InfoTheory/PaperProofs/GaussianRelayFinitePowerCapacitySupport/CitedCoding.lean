import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.GapBounds
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.OperationalModel

/-! Published coding theorems used explicitly as premises for the operational bounds. -/

noncomputable section

open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The Gaussian specialization of Cover–El Gamal's decode-and-forward achievability theorem. -/
def GaussianDecodeForwardAchievable : Prop :=
  ∀ {a b P₁ P₂ : ℝ}, 0 < a → 0 ≤ b → 0 < P₁ → 0 ≤ P₂ →
    ENNReal.ofReal (decodeForwardRate a (relayStrength b P₁ P₂) P₁) ≤ relayCapacity a b P₁ P₂

/-- The Gaussian specialization of Cover–El Gamal's compress-and-forward achievability theorem. -/
def GaussianCompressForwardAchievable : Prop :=
  ∀ {a b P₁ P₂ : ℝ}, 0 < a → 0 ≤ b → 0 < P₁ → 0 ≤ P₂ →
    ENNReal.ofReal (compressForwardRate a (relayStrength b P₁ P₂) P₁) ≤ relayCapacity a b P₁ P₂

/-- The Gaussian strengthened cutset converse of El Gamal, Gohari, and Nair, Theorem 2. -/
def GaussianEgnConverse : Prop :=
  ∀ {a b P₁ P₂ : ℝ}, 0 < a → 0 < b → 0 < P₁ → 0 < P₂ →
    relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (egnRate a b P₁ P₂)

/-- The usual Gaussian cutset bound, including both cut constraints for each correlation. -/
def gaussianCutsetRate (a s P : ℝ) : ℝ :=
  sSup ((fun ρ : ℝ ↦ min (gaussianRate ((1 + a ^ 2) * (1 - ρ ^ 2) * P))
    (gaussianRate (destinationSnr s ρ * P))) '' Set.Icc 0 1)

/-- Classical Gaussian cutset converse, in the exact correlation form of equation (18) of EGN. -/
def GaussianCutsetConverse : Prop :=
  ∀ {a b P₁ P₂ : ℝ}, 0 < a → 0 ≤ b → 0 < P₁ → 0 ≤ P₂ →
    relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (gaussianCutsetRate a (relayStrength b P₁ P₂) P₁)

theorem gaussian_cutset_le_broadcast {a s P : ℝ} (hP : 0 ≤ P) :
    gaussianCutsetRate a s P ≤ gaussianRate ((1 + a ^ 2) * P) := by
  unfold gaussianCutsetRate
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    have hA : 0 ≤ 1 + a ^ 2 := by positivity
    have hρ₂ : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hρ.1 hρ.2)
    refine (min_le_left _ _).trans (gaussianRate_mono (mul_nonneg (mul_nonneg hA hρ₂) hP) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA (sub_le_self _ (sq_nonneg _))) hP

theorem gaussian_cutset_zero_relay_le (a P : ℝ) : gaussianCutsetRate a 0 P ≤ gaussianRate P := by
  unfold gaussianCutsetRate
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩
  · rintro _ ⟨ρ, _, rfl⟩
    have h : destinationSnr 0 ρ * P = P := by simp [destinationSnr]
    change min (gaussianRate ((1 + a ^ 2) * (1 - ρ ^ 2) * P))
      (gaussianRate (destinationSnr 0 ρ * P)) ≤ gaussianRate P
    rw [h]
    exact min_le_right _ _

/-- At zero effective relay strength the classical destination cut proves the needed EGN bound. -/
theorem relay_capacity_le_egn (hEGN : GaussianEgnConverse) (hCut : GaussianCutsetConverse)
    {a b P₁ P₂ : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hP₁ : 0 < P₁) (hP₂ : 0 ≤ P₂) :
    relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal (egnRate a b P₁ P₂) := by
  let s := relayStrength b P₁ P₂
  have ha₀ : 0 < a := by linarith
  have hs : 0 ≤ s := mul_nonneg hb (Real.sqrt_nonneg _)
  rcases hs.eq_or_lt with hZero | hPos
  · have hs₀ : relayStrength b P₁ P₂ = 0 := hZero.symm
    have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
    have hThresh : 0 ≤ thresholdSq a := by
      unfold thresholdSq
      exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr hA.le) _))
        (add_nonneg (pow_nonneg ha₀.le _) (pow_nonneg (sub_nonneg.mpr hA.le) _))
    have hDecomp := egn_eq_df_of_threshold ha hb hP₁ hP₂ (by rw [hs₀]; simpa using hThresh)
    rw [hs₀] at hDecomp
    have hSat : (0 : ℝ) ^ 2 ≤ a ^ 2 - 1 := by nlinarith only [hA]
    have hCross := (crossingCorrelation_spec ha (show (0 : ℝ) ≤ 0 from le_rfl) hSat).2.1
    rw [decode_forward_at_crossing ha (show (0 : ℝ) ≤ 0 from le_rfl) hSat hP₁.le, hCross] at hDecomp
    have hGauss : egnRate a b P₁ P₂ = gaussianRate P₁ := by
      simpa [destinationSnr] using hDecomp
    rw [hGauss]
    have hCap := hCut ha₀ hb hP₁ hP₂
    rw [hs₀] at hCap
    exact hCap.trans (ENNReal.ofReal_le_ofReal (gaussian_cutset_zero_relay_le a P₁))
  · change 0 < relayStrength b P₁ P₂ at hPos
    have hb' : 0 < b := lt_of_le_of_ne hb (fun h ↦ by
      rw [← h] at hPos
      simp [relayStrength] at hPos)
    have hP₂' : 0 < P₂ := lt_of_le_of_ne hP₂ (fun h ↦ by
      rw [← h] at hPos
      simp [relayStrength] at hPos)
    exact hEGN ha₀ hb' hP₁ hP₂'

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
