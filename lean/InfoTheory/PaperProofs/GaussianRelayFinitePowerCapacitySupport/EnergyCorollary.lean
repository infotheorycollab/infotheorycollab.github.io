import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.CitedCoding
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.LowPower

/-! The exact low-power energy per bit from the weighted Gaussian relay bounds. -/

noncomputable section

open Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The energy per bit attained by DF in the low-power limit at its preferred split. -/
def lowPowerEnergy (a b : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2) / (a ^ 2 * (1 + b ^ 2)) * (2 * Real.log 2)

theorem low_power_efficiency_pos {a b : ℝ} (ha : 0 < a) : 0 < lowPowerEfficiency a b := by
  have hA : 0 < a ^ 2 := pow_pos ha 2
  unfold lowPowerEfficiency
  exact div_pos (mul_pos hA (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    (add_pos_of_pos_of_nonneg hA (sq_nonneg _))

theorem low_power_energy_eq_div {a b : ℝ} (ha : 0 < a) :
    lowPowerEnergy a b = (2 * Real.log 2) / lowPowerEfficiency a b := by
  have hA : 0 < a ^ 2 := pow_pos ha 2
  have hB₁ : 0 < 1 + b ^ 2 := by positivity
  have hDen : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg hA (sq_nonneg _)
  unfold lowPowerEnergy lowPowerEfficiency
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm (a ^ 2 + b ^ 2)]

private theorem log_one_add_ge_div {q : ℝ} (hq : 0 ≤ q) : q / (1 + q) ≤ Real.log (1 + q) := by
  have hn : 0 < 1 + q := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [Real.log_inv] at h
  have hAlg : (1 + q)⁻¹ - 1 = -(q / (1 + q)) := by
    field_simp [hn.ne']
    ring
  linarith only [h, hAlg]

private theorem low_power_df_split_nonneg {a b : ℝ} (ha : 1 < a) : 0 ≤ lowPowerDfSplit a b := by
  have hA : 1 < a ^ 2 := by nlinarith only [ha, sq_nonneg (a - 1)]
  unfold lowPowerDfSplit
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hA.le)) (by positivity)

/-- Pointwise energy bounds along the preferred DF power split. -/
theorem low_power_df_energy_bounds {a b P : ℝ} (ha : 1 < a) (hb : 0 < b) (hP : 0 < P) :
    let γ := lowPowerDfSplit a b
    let E := (P + γ * P) / decodeForwardRate a (relayStrength b P (γ * P)) P
    lowPowerEnergy a b ≤ E ∧ E ≤ lowPowerEnergy a b * (1 + lowPowerEfficiency a b * (1 + γ) * P) := by
  intro γ E
  let L := 2 * Real.log 2
  let k := lowPowerEfficiency a b
  let q := k * (1 + γ) * P
  let r := q / (1 + q) / L
  have ha₀ : 0 < a := by linarith
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hk : 0 < k := low_power_efficiency_pos ha₀
  have hγ : 0 ≤ γ := low_power_df_split_nonneg ha
  have hγ₁ : 0 < 1 + γ := by linarith
  have hq : 0 < q := mul_pos (mul_pos hk hγ₁) hP
  have hq₁ : 0 < 1 + q := by linarith
  have hr : 0 < r := div_pos (div_pos hq hq₁) hL
  have hLower : r ≤ gaussianRate q :=
    div_le_div_of_nonneg_right (log_one_add_ge_div hq.le) hL.le
  have hUpper : gaussianRate q ≤ q / L := by
    apply div_le_div_of_nonneg_right _ hL.le
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hq₁
  have hRate : 0 < gaussianRate q := hr.trans_le hLower
  have hEnergy : E = (P + γ * P) / gaussianRate q := by
    dsimp only [E]
    rw [decode_forward_at_low_power_split ha hb hP]
  rw [hEnergy, low_power_energy_eq_div ha₀]
  have hTotal : 0 ≤ P + γ * P := add_nonneg hP.le (mul_nonneg hγ hP.le)
  constructor
  · have h := div_le_div_of_nonneg_left hTotal hRate hUpper
    have hFirst : (P + γ * P) / (q / L) = L / k := by
      dsimp only [q]
      field_simp [hL.ne', hk.ne', hγ₁.ne', hP.ne']
    simpa only [hFirst] using h
  · refine (div_le_div_of_nonneg_left hTotal hr hLower).trans_eq ?_
    change (P + γ * P) / r = (L / k) * (1 + q)
    dsimp only [r, q]
    field_simp [hL.ne', hk.ne', hγ₁.ne', hP.ne', hq₁.ne']

/-- The DF energy tends to the claimed value as source power decreases to zero. -/
theorem low_power_df_energy_tendsto {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    Tendsto (fun P : ℝ ↦ (P + lowPowerDfSplit a b * P) /
      decodeForwardRate a (relayStrength b P (lowPowerDfSplit a b * P)) P)
      (𝓝[>] 0) (𝓝 (lowPowerEnergy a b)) := by
  have hUpper : Continuous (fun P : ℝ ↦ lowPowerEnergy a b *
      (1 + lowPowerEfficiency a b * (1 + lowPowerDfSplit a b) * P)) := by fun_prop
  have hLim : Tendsto (fun P : ℝ ↦ lowPowerEnergy a b *
      (1 + lowPowerEfficiency a b * (1 + lowPowerDfSplit a b) * P))
      (𝓝[>] 0) (𝓝 (lowPowerEnergy a b)) := by
    simpa using (hUpper.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with P (hP : 0 < P)
    exact (low_power_df_energy_bounds ha hb hP).1
  · filter_upwards [self_mem_nhdsWithin] with P (hP : 0 < P)
    exact (low_power_df_energy_bounds ha hb hP).2

/-- Every positive tolerance is achieved along the preferred DF power split. -/
theorem low_power_df_energy_approx {a b ε : ℝ} (ha : 1 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ P > 0, (P + lowPowerDfSplit a b * P) /
      decodeForwardRate a (relayStrength b P (lowPowerDfSplit a b * P)) P ≤ lowPowerEnergy a b + ε := by
  let L := 2 * Real.log 2
  let k := lowPowerEfficiency a b
  let γ := lowPowerDfSplit a b
  let P := ε / (L * (1 + γ))
  let q := k * (1 + γ) * P
  have ha₀ : 0 < a := by linarith
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hk : 0 < k := low_power_efficiency_pos ha₀
  have hγ : 0 ≤ γ := low_power_df_split_nonneg ha
  have hγ₁ : 0 < 1 + γ := by linarith
  have hP : 0 < P := div_pos hε (mul_pos hL hγ₁)
  have hScale : (L / k) * q = ε := by
    dsimp only [q, P]
    field_simp [hL.ne', hk.ne', hγ₁.ne']
  refine ⟨P, hP, (low_power_df_energy_bounds ha hb hP).2.trans_eq ?_⟩
  change lowPowerEnergy a b * (1 + q) = lowPowerEnergy a b + ε
  rw [low_power_energy_eq_div ha₀, mul_add, mul_one, hScale]

private theorem low_power_energy_of_bounds {a b : ℝ} {C : ℝ → ℝ → ℝ≥0∞}
    (ha : 1 < a) (hb : 0 < b)
    (hLower : ∀ {P₁ P₂ : ℝ}, 0 < P₁ → 0 ≤ P₂ →
      ENNReal.ofReal (decodeForwardRate a (relayStrength b P₁ P₂) P₁) ≤ C P₁ P₂)
    (hUpper : ∀ {P₁ P₂ : ℝ}, 0 < P₁ → 0 ≤ P₂ →
      C P₁ P₂ ≤ ENNReal.ofReal (lowPowerEfficiency a b * (P₁ + P₂) / (2 * Real.log 2))) :
    (⨅ (P₁ : ℝ) (P₂ : ℝ) (_ : 0 < P₁) (_ : 0 ≤ P₂), ENNReal.ofReal (P₁ + P₂) / C P₁ P₂) =
      ENNReal.ofReal (lowPowerEnergy a b) := by
  let L := 2 * Real.log 2
  let k := lowPowerEfficiency a b
  have ha₀ : 0 < a := by linarith
  have hk : 0 < k := low_power_efficiency_pos ha₀
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hEnergy : lowPowerEnergy a b = L / k := low_power_energy_eq_div ha₀
  have hE₀ : 0 ≤ lowPowerEnergy a b := hEnergy ▸ div_nonneg hL.le hk.le
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
    have hε' : 0 < (ε : ℝ) := hε
    obtain ⟨P, hP, hApprox⟩ := low_power_df_energy_approx ha hb hε'
    let γ := lowPowerDfSplit a b
    have hγ : 0 ≤ γ := low_power_df_split_nonneg ha
    let P₂ := γ * P
    have hP₂ : 0 ≤ P₂ := mul_nonneg hγ hP.le
    let R := decodeForwardRate a (relayStrength b P P₂) P
    have hR : 0 < R := by
      have hq : 0 < k * (1 + γ) * P := mul_pos (mul_pos hk (by linarith)) hP
      have hLog : 0 < Real.log (1 + k * (1 + γ) * P) := Real.log_pos (by linarith)
      rw [show R = gaussianRate (k * (1 + γ) * P) from decode_forward_at_low_power_split ha hb hP]
      exact div_pos hLog hL
    have hCap := hLower hP hP₂
    have hInf : (⨅ (u : ℝ) (v : ℝ) (_ : 0 < u) (_ : 0 ≤ v), ENNReal.ofReal (u + v) / C u v) ≤
        ENNReal.ofReal (P + P₂) / C P P₂ := by
      exact iInf_le_of_le P (iInf_le_of_le P₂ (iInf_le_of_le hP (iInf_le _ hP₂)))
    refine hInf.trans ((ENNReal.div_le_div_left hCap _).trans ?_)
    change ENNReal.ofReal (P + P₂) / ENNReal.ofReal R ≤ ENNReal.ofReal (lowPowerEnergy a b) + (ε : ℝ≥0∞)
    rw [← ENNReal.ofReal_div_of_pos hR, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add hE₀ hε'.le]
    exact ENNReal.ofReal_le_ofReal hApprox
  · refine le_iInf fun P₁ ↦ le_iInf fun P₂ ↦ le_iInf fun hP₁ ↦ le_iInf fun hP₂ ↦ ?_
    have hTotal : 0 < P₁ + P₂ := add_pos_of_pos_of_nonneg hP₁ hP₂
    have hRate : 0 < k * (P₁ + P₂) / L := div_pos (mul_pos hk hTotal) hL
    have hFrac : lowPowerEnergy a b = (P₁ + P₂) / (k * (P₁ + P₂) / L) := by
      rw [hEnergy, div_div_eq_mul_div]
      field_simp [hk.ne', hTotal.ne']
    rw [hFrac, ENNReal.ofReal_div_of_pos hRate]
    exact ENNReal.div_le_div_left (hUpper hP₁ hP₂) _

/-- A DF rate is bounded by each weighted Gaussian cut with weights in the unit interval. -/
theorem decode_forward_le_weighted_cut {a s P μ : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ P)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) : decodeForwardRate a s P ≤ weightedCutRate a s P μ := by
  unfold decodeForwardRate
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩
  · rintro _ ⟨ρ, hρ, rfl⟩
    let x := gaussianRate (relaySnr a ρ * P)
    let y := gaussianRate (destinationSnr s ρ * P)
    calc
      min x y = (1 - μ) * min x y + μ * min x y := by ring
      _ ≤ (1 - μ) * y + μ * x := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hμ.2))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.1)
      _ ≤ weightedCutRate a s P μ := weighted_gaussian_le_weighted_cut hs hP hμ hρ

/-- DF's preferred low-power split is globally optimal among DF power allocations. -/
theorem low_power_df_optimal_energy {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    (⨅ (P₁ : ℝ) (P₂ : ℝ) (_ : 0 < P₁) (_ : 0 ≤ P₂), ENNReal.ofReal (P₁ + P₂) /
        ENNReal.ofReal (decodeForwardRate a (relayStrength b P₁ P₂) P₁)) =
      ENNReal.ofReal (lowPowerEnergy a b) := by
  have hA : 0 < a ^ 2 := pow_pos (by linarith) _
  have hDen : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg hA (sq_nonneg _)
  let μ := b ^ 2 / (a ^ 2 + b ^ 2)
  have hμ : μ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sq_nonneg _) hDen.le, (div_le_one hDen).mpr (le_add_of_nonneg_left hA.le)⟩
  refine low_power_energy_of_bounds ha hb (fun _ _ ↦ le_rfl) ?_
  intro P₁ P₂ hP₁ hP₂
  exact ENNReal.ofReal_le_ofReal ((decode_forward_le_weighted_cut
    (mul_nonneg hb.le (Real.sqrt_nonneg _)) hP₁.le hμ).trans (low_power_weighted_le ha hb.le hP₁ hP₂))

/-- The operational energy per bit in the gains of Corollary 1. -/
theorem low_power_energy_exact (hDF : GaussianDecodeForwardAchievable)
    (hEgn : GaussianEgnConverse) (hCut : GaussianCutsetConverse) {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hGain : b ^ 2 ≤ a ^ 2 * (a ^ 2 - 1)) :
    relayMinEnergyPerBit a b = ENNReal.ofReal (lowPowerEnergy a b) := by
  have ha₀ : 0 < a := by linarith
  refine low_power_energy_of_bounds ha hb (hDF ha₀ hb.le) ?_
  intro P₁ P₂ hP₁ hP₂
  exact (relay_capacity_le_egn hEgn hCut ha hb.le hP₁ hP₂).trans (ENNReal.ofReal_le_ofReal
    ((egn_le_weighted_cut ha hb.le hP₁ hP₂ (low_power_weight_admissible ha hGain)).trans
      (low_power_weighted_le ha hb.le hP₁ hP₂)))

/-- Recovery of the low-power DF energy-per-bit regime (Corollary 1). -/
theorem low_power_df_energy_regime (hDF : GaussianDecodeForwardAchievable)
    (hEgn : GaussianEgnConverse) (hCut : GaussianCutsetConverse) {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    b ^ 2 * lowPowerDfSplit a b = b ^ 4 * (a ^ 2 - 1) / (a ^ 2 + 2 * b ^ 2 + b ^ 4) ∧
      (b ^ 2 * lowPowerDfSplit a b ≤ thresholdSq a ↔ b ^ 2 ≤ a ^ 2 * (a ^ 2 - 1)) ∧
      (b ^ 2 ≤ a ^ 2 * (a ^ 2 - 1) → relayMinEnergyPerBit a b = ENNReal.ofReal
        ((a ^ 2 + b ^ 2) / (a ^ 2 * (1 + b ^ 2)) * (2 * Real.log 2))) := by
  rw [low_power_df_strength_sq]
  exact ⟨rfl, low_power_df_split_iff ha, low_power_energy_exact hDF hEgn hCut ha hb⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
