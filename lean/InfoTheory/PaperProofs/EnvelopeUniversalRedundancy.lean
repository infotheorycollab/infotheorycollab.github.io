import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.GeneralEnvelopes
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Constants
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Saddle

/-! Universal compression over envelope classes on the positive integers, with the letter `k + 1`
stored at index `k`.

* `critical_powerLaw`: a power-law envelope of total mass one has zero redundancy and regret.
* `regret_variational`: the regret of a general envelope is a one-dimensional minimum, up to
  `O(log n)`.
* `redundancy_sum`: the redundancy of a general envelope is a sum of scalar Poisson
  redundancies, up to `O(log n)`.
* `redundancy_powerLaw`, `regret_powerLaw`: the two quantities for power laws up to `O(log n)`.
* `regret_powerLaw_expansion`, `second_order_contrast`: the second-order term of the regret,
  which the redundancy does not have when `1 < α < 2`.
* `powerLaw_first_order`, `powerLaw_constants`: the leading constants and their comparison. -/

open MeasureTheory InformationTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The power-law envelope `f(k) = C k ^ (-α)`. -/
noncomputable def powerEnvelope (C α : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (powerLaw C α k)

/-- `A_c`, the leading constant of the redundancy. -/
noncomputable def redundancyConstant (C α : ℝ) : ℝ := envelopeConstant scalarRedundancy α C

/-- `A_s`, the leading constant of the regret. -/
noncomputable def regretConstant (C α : ℝ) : ℝ := envelopeConstant scalarRegret α C

variable {C α : ℝ}

theorem powerLaw_pos (hC : 0 < C) (k : ℕ) : 0 < powerLaw C α k := by unfold powerLaw; positivity

theorem powerLaw_summable (hα : 1 < α) : Summable (powerLaw C α) := by
  have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-α)) := Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff 1).mpr hp).mul_left C

/-- The letter sums of a power law against the constants, for intensities up to the length. -/
theorem powerLaw_letter_sum {h : ℝ → ℝ} (hh : ScalarGrowth h) (hC : 0 < C) (hα : 1 < α)
    {n t : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (htn : t ≤ n) :
    envelopeConstant h α C * t ^ (1 / α) - (Real.log n + Real.log (C + 2) + α) ≤
        ∑' j, h (t * ((powerLaw C α j).toNNReal : ℝ)) ∧
      ∑' j, h (t * ((powerLaw C α j).toNNReal : ℝ)) ≤ envelopeConstant h α C * t ^ (1 / α) := by
  have hb := letter_sum_bounds hh hα (D := t * C) (by positivity)
  rw [envelopeConstant_scale h (by linarith) ht] at hb
  have e : ∑' j, h (t * ((powerLaw C α j).toNNReal : ℝ)) =
      ∑' j : ℕ, h (t * C * ((j + 1 : ℕ) : ℝ) ^ (-α)) := by
    refine tsum_congr fun j => ?_
    rw [Real.coe_toNNReal _ (powerLaw_pos hC j).le, powerLaw]
    congr 1
    ring
  have hlog : Real.log (t * C + 2) ≤ Real.log n + Real.log (C + 2) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    nlinarith
  rw [e]
  constructor <;> linarith [hb.1, hb.2, mul_comm (t ^ (1 / α)) (envelopeConstant h α C)]

private theorem mass_toNNReal (hC : 0 < C) (hmass : 1 < ∑' k, powerLaw C α k) :
    1 < ∑' j, ((powerLaw C α j).toNNReal : ℝ) := by
  simpa only [Real.coe_toNNReal _ (powerLaw_pos hC _).le] using hmass

private theorem summable_toNNReal (hC : 0 < C) (hα : 1 < α) :
    Summable fun j => ((powerLaw C α j).toNNReal : ℝ) := by
  simpa only [Real.coe_toNNReal _ (powerLaw_pos hC _).le] using powerLaw_summable hα

/-- **Redundancy of a power law.** The fixed-length minimax redundancy is
`A_c n ^ (1/α)` up to `O(log n)`. -/
theorem redundancy_powerLaw (C α : ℝ) (hC : 0 < C) (hα : 1 < α)
    (hmass : 1 < ∑' k, powerLaw C α k) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → expectedRedundancy (powerEnvelope C α) n ≠ ∞ ∧
      |(expectedRedundancy (powerEnvelope C α) n).toReal -
        redundancyConstant C α * (n : ℝ) ^ (1 / α)| ≤ K * Real.log n := by
  obtain ⟨K, hK⟩ := redundancy_sum (fun j => (powerLaw C α j).toNNReal)
    (summable_toNNReal hC hα)
    (mass_toNNReal hC hmass)
  have hC2 : 0 ≤ Real.log (C + 2) := Real.log_nonneg (by linarith)
  refine ⟨K + 1 + (Real.log (C + 2) + α) / Real.log 2, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hK n hn
  refine ⟨h1, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h3 := powerLaw_letter_sum scalarGrowth_redundancy hC hα hn1 (by linarith) le_rfl
  have h4 := const_le_mul_log (show 0 ≤ Real.log (C + 2) + α by linarith) hn
  have h5 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h6 := abs_le.mp h2
  have e : (K + 1 + (Real.log (C + 2) + α) / Real.log 2) * Real.log n =
      K * Real.log n + Real.log n + (Real.log (C + 2) + α) / Real.log 2 * Real.log n := by ring
  rw [e, abs_le]
  unfold redundancyConstant
  have h7 : expectedRedundancy (powerEnvelope C α) n =
      expectedRedundancy (fun j => ((powerLaw C α j).toNNReal : ℝ≥0∞)) n := rfl
  rw [h7]
  constructor <;> linarith [h3.1, h3.2, h6.1, h6.2]

/-- **Regret of a power law.** The Shtarkov regret is the value of the one-dimensional
potential at its unique saddle, up to `O(log n)`. -/
theorem regret_powerLaw (C α : ℝ) (hC : 0 < C) (hα : 1 < α) (hmass : 1 < ∑' k, powerLaw C α k) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∃ r t : ℝ, shtarkovRegret (powerEnvelope C α) n = (r : EReal) ∧
        0 < t ∧ t + 1 / α * regretConstant C α * t ^ (1 / α) = n ∧
        (∀ s : ℝ, 0 < s → s + 1 / α * regretConstant C α * s ^ (1 / α) = n → s = t) ∧
        (∀ s : ℝ, 0 < s → powerPotential (regretConstant C α) (1 / α) n t ≤
          powerPotential (regretConstant C α) (1 / α) n s) ∧
        |r - powerPotential (regretConstant C α) (1 / α) n t| ≤ K * Real.log n := by
  obtain ⟨K, hK0, hK⟩ := regret_two_sided (fun j => (powerLaw C α j).toNNReal)
    (summable_toNNReal hC hα) (mass_toNNReal hC hmass)
  have hA : 0 < regretConstant C α :=
    (redundancyConstant_pos hα hC).trans (redundancyConstant_lt_regretConstant hα hC)
  have hβ : 0 < 1 / α := by positivity
  have hC2 : 0 ≤ Real.log (C + 2) := Real.log_nonneg (by linarith)
  refine ⟨K + 1 + (Real.log (C + 2) + α) / Real.log 2, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr, hup, t', ht', htn', hlo⟩ := hK n hn
  obtain ⟨t, ⟨ht, hteq⟩, huniq⟩ := existsUnique_regret_saddle hβ hA hn0
  have hmin (s : ℝ) (hs : 0 < s) := powerPotential_saddle_le hA.le hn0 ht hteq hs
  refine ⟨r, t, hr, ht, hteq, fun s hs hse => huniq s ⟨hs, hse⟩, hmin, ?_⟩
  have htn : t ≤ n := by
    have : 0 ≤ 1 / α * regretConstant C α * t ^ (1 / α) := by positivity
    linarith
  have h1 := (powerLaw_letter_sum scalarGrowth_regret hC hα hn1 ht htn).2
  have h2 := (powerLaw_letter_sum scalarGrowth_regret hC hα hn1 ht' htn').1
  have h3 := hup t ht
  have h4 := hmin t' ht'
  have h5 := const_le_mul_log (show 0 ≤ Real.log (C + 2) + α by linarith) hn
  have h6 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have e : (K + 1 + (Real.log (C + 2) + α) / Real.log 2) * Real.log n =
      K * Real.log n + Real.log n + (Real.log (C + 2) + α) / Real.log 2 * Real.log n := by ring
  unfold regretPotential at h3 hlo
  unfold powerPotential regretConstant at h4 ⊢
  rw [e, abs_le]
  constructor <;> linarith

/-- **Second-order expansion of the regret of a power law.** -/
theorem regret_powerLaw_expansion (C α : ℝ) (hC : 0 < C) (hα : 1 < α)
    (hmass : 1 < ∑' k, powerLaw C α k) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ r : ℝ, shtarkovRegret (powerEnvelope C α) n = (r : EReal) ∧
      |r - (regretConstant C α * (n : ℝ) ^ (1 / α) -
          (1 / α * regretConstant C α) ^ 2 / 2 * (n : ℝ) ^ (2 * (1 / α) - 1))| ≤
        K * (Real.log n + (n : ℝ) ^ (3 * (1 / α) - 2)) := by
  obtain ⟨K₁, h1⟩ := regret_powerLaw C α hC hα hmass
  have hA : 0 < regretConstant C α :=
    (redundancyConstant_pos hα hC).trans (redundancyConstant_lt_regretConstant hα hC)
  obtain ⟨K₂, N, h2⟩ := powerPotential_expansion hA.le (show 0 < 1 / α by positivity)
    (by rw [div_lt_one (by linarith)]; exact hα)
  refine ⟨max K₁ K₂, max N 2, fun n hn => ?_⟩
  obtain ⟨r, t, hr, ht, hteq, -, -, hrt⟩ := h1 n ((le_max_right _ _).trans hn)
  refine ⟨r, hr, ?_⟩
  have h3 := h2 n ((le_max_left _ _).trans hn) t ht hteq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h5 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h6 : 0 ≤ (n : ℝ) ^ (3 * (1 / α) - 2) := by positivity
  have h7 := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) h5
  have h8 := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) h6
  refine (abs_sub_le _ (powerPotential (regretConstant C α) (1 / α) n t) _).trans ?_
  rw [mul_add]
  linarith

private theorem log_div_rpow_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ p) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- **Leading terms.** Both quantities grow like `n ^ (1/α)`, with constants `A_c` and `A_s`. -/
theorem powerLaw_first_order (C α : ℝ) (hC : 0 < C) (hα : 1 < α)
    (hmass : 1 < ∑' k, powerLaw C α k) :
    Tendsto (fun n : ℕ => (expectedRedundancy (powerEnvelope C α) n).toReal / (n : ℝ) ^ (1 / α))
        atTop (𝓝 (redundancyConstant C α)) ∧
      Tendsto (fun n : ℕ => (shtarkovRegret (powerEnvelope C α) n).toReal / (n : ℝ) ^ (1 / α))
        atTop (𝓝 (regretConstant C α)) := by
  have hβ : 0 < 1 / α := by positivity
  have hβ1 : 1 / α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  have hlog := log_div_rpow_tendsto hβ
  constructor
  · obtain ⟨K, hK⟩ := redundancy_powerLaw C α hC hα hmass
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz := hlog.const_mul K
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp : 0 < (n : ℝ) ^ (1 / α) := by positivity
    have e : (expectedRedundancy (powerEnvelope C α) n).toReal / (n : ℝ) ^ (1 / α) -
        redundancyConstant C α = ((expectedRedundancy (powerEnvelope C α) n).toReal -
          redundancyConstant C α * (n : ℝ) ^ (1 / α)) / (n : ℝ) ^ (1 / α) := by field_simp
    rw [e, norm_div, Real.norm_of_nonneg hp.le, Real.norm_eq_abs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hK n hn).2 hp.le
  · obtain ⟨K, N, hK⟩ := regret_powerLaw_expansion C α hC hα hmass
    set A := regretConstant C α with hA
    set G := (1 / α * A) ^ 2 / 2 with hG
    have hpow (q : ℝ) (hq : q < 1 / α) :
        Tendsto (fun n : ℕ => (n : ℝ) ^ q / (n : ℝ) ^ (1 / α)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [Function.comp_apply]
      rw [← Real.rpow_sub hn0]; congr 1; ring
    have hz := ((hlog.add (hpow (3 * (1 / α) - 2) (by linarith))).const_mul K).add
      ((hpow (2 * (1 / α) - 1) (by linarith)).const_mul G)
    simp only [add_zero, mul_zero] at hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    obtain ⟨r, hr, hrb⟩ := hK n ((le_max_left _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp : 0 < (n : ℝ) ^ (1 / α) := by positivity
    rw [hr, EReal.toReal_coe]
    have e : r / (n : ℝ) ^ (1 / α) - A = (r - A * (n : ℝ) ^ (1 / α)) / (n : ℝ) ^ (1 / α) := by
      field_simp
    have e2 : K * (Real.log n / (n : ℝ) ^ (1 / α) + (n : ℝ) ^ (3 * (1 / α) - 2) / (n : ℝ) ^ (1 / α)) +
        G * ((n : ℝ) ^ (2 * (1 / α) - 1) / (n : ℝ) ^ (1 / α)) =
        (K * (Real.log n + (n : ℝ) ^ (3 * (1 / α) - 2)) + G * (n : ℝ) ^ (2 * (1 / α) - 1)) /
          (n : ℝ) ^ (1 / α) := by ring
    rw [e, e2, norm_div, Real.norm_of_nonneg hp.le, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hG0 : 0 ≤ G * (n : ℝ) ^ (2 * (1 / α) - 1) := by positivity
    have := abs_le.mp hrb
    rw [abs_le]
    constructor <;> linarith

/-- **Second-order contrast.** For `1 < α < 2` the regret has a negative second-order term of
order `n ^ (2/α - 1)`, while the redundancy has no term of that order. -/
theorem second_order_contrast (C α : ℝ) (hC : 0 < C) (hα : 1 < α) (hα2 : α < 2)
    (hmass : 1 < ∑' k, powerLaw C α k) :
    Tendsto (fun n : ℕ => ((shtarkovRegret (powerEnvelope C α) n).toReal -
        regretConstant C α * (n : ℝ) ^ (1 / α)) / (n : ℝ) ^ (2 * (1 / α) - 1))
        atTop (𝓝 (-((1 / α * regretConstant C α) ^ 2 / 2))) ∧
      Tendsto (fun n : ℕ => ((expectedRedundancy (powerEnvelope C α) n).toReal -
        redundancyConstant C α * (n : ℝ) ^ (1 / α)) / (n : ℝ) ^ (2 * (1 / α) - 1))
        atTop (𝓝 0) := by
  have hβ1 : 1 / α < 1 := by rw [div_lt_one (by linarith)]; exact hα
  have hβ2 : 1 / 2 < 1 / α := one_div_lt_one_div_of_lt (by linarith) hα2
  have hp0 : 0 < 2 * (1 / α) - 1 := by linarith
  have hlog := log_div_rpow_tendsto hp0
  constructor
  · obtain ⟨K, N, hK⟩ := regret_powerLaw_expansion C α hC hα hmass
    set A := regretConstant C α with hA
    set G := (1 / α * A) ^ 2 / 2 with hG
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 * (1 / α) - 2) / (n : ℝ) ^ (2 * (1 / α) - 1))
        atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp tendsto_natCast_atTop_atTop
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      simp only [Function.comp_apply]
      rw [← Real.rpow_sub hn0]; congr 1; ring
    have hz := (hlog.add hpow).const_mul K
    simp only [add_zero, mul_zero] at hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop (max N 2)] with n hn
    obtain ⟨r, hr, hrb⟩ := hK n ((le_max_left _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp : 0 < (n : ℝ) ^ (2 * (1 / α) - 1) := by positivity
    rw [hr, EReal.toReal_coe]
    have e : (r - A * (n : ℝ) ^ (1 / α)) / (n : ℝ) ^ (2 * (1 / α) - 1) - -G =
        (r - (A * (n : ℝ) ^ (1 / α) - G * (n : ℝ) ^ (2 * (1 / α) - 1))) /
          (n : ℝ) ^ (2 * (1 / α) - 1) := by
      field_simp
      ring
    have e2 : K * (Real.log n / (n : ℝ) ^ (2 * (1 / α) - 1) +
        (n : ℝ) ^ (3 * (1 / α) - 2) / (n : ℝ) ^ (2 * (1 / α) - 1)) =
        K * (Real.log n + (n : ℝ) ^ (3 * (1 / α) - 2)) / (n : ℝ) ^ (2 * (1 / α) - 1) := by ring
    rw [e, e2, norm_div, Real.norm_of_nonneg hp.le, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right hrb hp.le
  · obtain ⟨K, hK⟩ := redundancy_powerLaw C α hC hα hmass
    have hz := hlog.const_mul K
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp : 0 < (n : ℝ) ^ (2 * (1 / α) - 1) := by positivity
    have e2 : K * (Real.log n / (n : ℝ) ^ (2 * (1 / α) - 1)) =
        K * Real.log n / (n : ℝ) ^ (2 * (1 / α) - 1) := by ring
    rw [e2, norm_div, Real.norm_of_nonneg hp.le, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hK n hn).2 hp.le

/-- **The two leading constants.** -/
theorem powerLaw_constants (C α : ℝ) (hC : 0 < C) (hα : 1 < α) :
    0 < redundancyConstant C α ∧ redundancyConstant C α < regretConstant C α ∧
      C ^ (1 / α) * 2 ^ (1 / α - 1) / (α - 1) * (1 / 2 - (Real.exp 1)⁻¹) ≤
        regretConstant C α - redundancyConstant C α ∧
      Tendsto (fun a => regretConstant C a / redundancyConstant C a) (𝓝[>] 1) (𝓝 (Real.exp 1)) :=
  ⟨redundancyConstant_pos hα hC, redundancyConstant_lt_regretConstant hα hC, constant_gap hα hC,
    constant_ratio_tendsto hC⟩

/-- **Scalar bounds.** -/
theorem scalar_bounds (a : ℝ) (ha : 0 ≤ a) :
    scalarRedundancy a ≤ a / Real.exp 1 ∧ scalarRedundancy a ≤ scalarRegret a ∧
      scalarRegret a ≤ a ∧ scalarRegret a ≤ Real.log (a + 2) ∧
      (a ≤ 1 → a / Real.exp 1 - a ^ 2 ≤ scalarRedundancy a ∧ a - a ^ 2 ≤ scalarRegret a) :=
  ⟨scalarRedundancy_le ha, scalarRedundancy_le_scalarRegret a, scalarRegret_le_self ha,
    scalarRegret_le_log ha, fun h => ⟨scalarRedundancy_ge ha h, scalarRegret_ge ha h⟩⟩

run_cmd do
  for result in #[``critical_powerLaw, ``unit_mass_envelope, ``regret_variational, ``regret_two_sided,
      ``redundancy_sum, ``redundancy_powerLaw, ``regret_powerLaw, ``regret_powerLaw_expansion,
      ``powerLaw_first_order, ``second_order_contrast, ``powerLaw_constants, ``scalar_bounds,
      ``shtarkovSum_le_product, ``product_le_shtarkovSum, ``expectedRedundancy_le_of_lift,
      ``shtarkovSum_le_of_lift, ``mergedEnvelope_lift, ``count_isBinomialLaw,
      ``iInf_iSup_klDiv_add_le, ``expectedRedundancy_step, ``binomial_le_poisson,
      ``klDiv_poisson_le_binomial, ``klDiv_binomial_le_poisson, ``expectedRedundancy_le_of_codes,
      ``poissonRedundancy_le_binomialRedundancy, ``letter_sum_bounds, ``envelopeConstant_scale,
      ``powerPotential_expansion, ``poisson_local, ``good_event, ``scalarRegret_mono,
      ``scalarRedundancy_mono, ``klDiv_le_of_smoothed, ``sum_binomialRedundancy_le,
      ``scalar_integrable, ``scalarGrowth_regret, ``scalarGrowth_redundancy,
      ``two_point_bound, ``scalarRedundancy_le_binomialRedundancy, ``exists_letter_code_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
