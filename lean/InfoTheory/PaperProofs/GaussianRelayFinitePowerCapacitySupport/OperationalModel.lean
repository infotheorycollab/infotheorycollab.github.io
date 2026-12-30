import InfoTheory.Bridge.GaussianConverse

/-! The average-power, strictly causal Gaussian relay model used in the manuscript. -/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

open InfoTheory

/-- A deterministic block code for the normalized Gaussian relay channel. -/
structure RelayCode (n M : ℕ) where
  source : Fin M → Fin n → ℝ
  relay : ∀ i : Fin n, (Fin i.val → ℝ) → ℝ
  decoder : (Fin n → ℝ) → Fin M
  measurable_relay : ∀ i : Fin n, Measurable (relay i)
  measurable_decoder : Measurable decoder

namespace RelayCode

variable {n M : ℕ}

/-- Relay observations for a given source message and relay noise block. -/
def relayOutput (code : RelayCode n M) (a : ℝ) (m : Fin M) (zr : Fin n → ℝ) (i : Fin n) : ℝ :=
  a * code.source m i + zr i

/-- Relay transmissions depend only on earlier relay observations. -/
def relayInput (code : RelayCode n M) (a : ℝ) (m : Fin M) (zr : Fin n → ℝ) (i : Fin n) : ℝ :=
  code.relay i (fun j ↦ code.relayOutput a m zr ⟨j.val, j.isLt.trans i.isLt⟩)

/-- The destination observes the sum of the two inputs with fresh noise. -/
def destinationOutput (code : RelayCode n M) (a b : ℝ) (m : Fin M)
    (zr z : Fin n → ℝ) (i : Fin n) : ℝ :=
  code.source m i + b * code.relayInput a m zr i + z i

/-- Average source energy per block for a uniformly distributed message. -/
def sourceEnergy (code : RelayCode n M) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ENNReal.ofReal (∑ i : Fin n, (code.source m i) ^ 2)

/-- Average relay energy per block for a uniformly distributed message. -/
def relayEnergy (code : RelayCode n M) (a : ℝ) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ∫⁻ zr : Fin n → ℝ,
    ENNReal.ofReal (∑ i : Fin n, (code.relayInput a m zr i) ^ 2) ∂(awgnNoise n 1)

/-- The two average power constraints, with the blocklength cleared. -/
def RespectsPowers (code : RelayCode n M) (a P₁ P₂ : ℝ) : Prop :=
  code.sourceEnergy ≤ ENNReal.ofReal ((n : ℝ) * P₁) ∧
    code.relayEnergy a ≤ ENNReal.ofReal ((n : ℝ) * P₂)

/-- Average error over the message and independent standard Gaussian noise blocks. -/
def avgError (code : RelayCode n M) (a b : ℝ) : ℝ≥0∞ :=
  (M : ℝ≥0∞)⁻¹ * ∑ m : Fin M, ((awgnNoise n 1).prod (awgnNoise n 1))
    {p | code.decoder (code.destinationOutput a b m p.1 p.2) ≠ m}

end RelayCode

/-- The manuscript's convention of ceiling the exponential message count. -/
def relayMessageCount (n : ℕ) (R : ℝ) : ℕ := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R))

/-- Vanishing average error with the same rate and power constraints at every large blocklength. -/
def RelayAchievable (a b P₁ P₂ R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∃ code : RelayCode n (relayMessageCount n R),
      code.RespectsPowers a P₁ P₂ ∧ code.avgError a b ≤ ENNReal.ofReal ε

/-- The operational capacity supremum. -/
def relayCapacity (a b P₁ P₂ : ℝ) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : RelayAchievable a b P₁ P₂ R), ENNReal.ofReal R

/-- The infimum of finite-power energy per bit from the manuscript. -/
def relayMinEnergyPerBit (a b : ℝ) : ℝ≥0∞ :=
  ⨅ (P₁ : ℝ) (P₂ : ℝ) (_ : 0 < P₁) (_ : 0 ≤ P₂),
    ENNReal.ofReal (P₁ + P₂) / relayCapacity a b P₁ P₂

theorem relayMessageCount_pos (n : ℕ) (R : ℝ) : 0 < relayMessageCount n R :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

theorem relayMessageCount_log_ge (n : ℕ) (R : ℝ) :
    (n : ℝ) * R * Real.log 2 ≤ Real.log (relayMessageCount n R : ℝ) := by
  have h := Real.log_le_log (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) ((n : ℝ) * R))
    (Nat.le_ceil ((2 : ℝ) ^ ((n : ℝ) * R)))
  rw [Real.log_rpow (by norm_num)] at h
  exact h

/-- Converts a finite-block average-error bound into the corresponding capacity bound. -/
theorem relay_capacity_le_of_block_converse {a b P₁ P₂ B : ℝ} (hB : 0 ≤ B)
    (hBlock : ∀ {n M : ℕ}, 0 < n → 0 < M → (code : RelayCode n M) →
      code.RespectsPowers a P₁ P₂ → (1 - (code.avgError a b).toReal) * Real.log (M : ℝ) ≤
        (n : ℝ) * (B * Real.log 2) + 1) :
    relayCapacity a b P₁ P₂ ≤ ENNReal.ofReal B := by
  unfold relayCapacity
  apply iSup_le
  intro R
  apply iSup_le
  intro hR
  apply ENNReal.ofReal_le_ofReal
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLift := InfoTheory.Bridge.rate_le_of_eventually_converse
    (R := R) (c := 0) (mul_nonneg hB hlog.le) (by
      intro δ hδ hδ₁
      obtain ⟨N, hN, hCodes⟩ := hR.2 δ hδ
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨code, hPow, hErr⟩ := hCodes n hn
      have hErr' : (code.avgError a b).toReal ≤ δ := by
        rw [← ENNReal.toReal_ofReal hδ.le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hErr
      have hCard := relayMessageCount_log_ge n R
      have hRate : 0 ≤ (n : ℝ) * R * Real.log 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hR.1) hlog.le
      rw [sub_zero]
      refine (mul_le_mul (sub_le_sub_left hErr' 1) hCard hRate (by linarith)).trans ?_
      exact hBlock (hN.trans_le hn) (relayMessageCount_pos n R) code hPow)
  simpa only [mul_div_cancel_right₀ _ hlog.ne'] using hLift

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
