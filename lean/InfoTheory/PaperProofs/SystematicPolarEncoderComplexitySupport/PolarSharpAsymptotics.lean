import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpLower
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarAffineComplexity
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Ring

/-! The normalized mixed-prefix law and its exact pruned gate-count form. -/

open Matrix MeasureTheory Filter Asymptotics
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def polarMixedSum (U : InteriorBms) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (mixedDensity (mixtureThresholdInformation U.val (f m) : Word m → Prop) j : ℝ)

private noncomputable def polarSharpLeading (U : InteriorBms) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  2 * ((1 - mixtureCapacity U.val) * Real.logb 2 (m : ℝ) +
    mixtureCapacity U.val * Real.logb 2 ((m : ℝ) + f m))

/-- The integral over mixed-prefix depths has the two printed logarithmic
    contributions and a little-o remainder at the larger scale. -/
theorem mixtureSharp_mixed_sum_law (U : InteriorBms) (f : ℕ → ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    (fun m => polarMixedSum U f m - polarSharpLeading U f m) =o[atTop]
      fun m => Real.logb 2 ((m : ℝ) + f m) := by
  obtain ⟨C,_,hUpper⟩ := mixtureSharp_upper_sum U f
  let β' := (β + 1 / 2) / 2
  have hβ' : β < β' := by dsimp [β']; linarith only [hβ.2]
  have hβ'₀ : 0 < β' := hβ.1.trans hβ'
  have hβ'₂ : β' < 1 / 2 := by dsimp [β']; linarith only [hβ.2]
  let B (m : ℕ) := Real.logb 2 ((m : ℝ) + f m)
  have hScale := polarLogScale_eventually_bounds f hβ.1 hβ' hf
  have hA : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [hA.eventually_ge_atTop d,hScale] with m hm hSm
    exact hm.trans hSm.2.1
  apply IsLittleO.of_bound
  intro c hc
  let K := max C 11
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 11).trans_le (le_max_right _ _)
  let slack := (1 - 2 * β') / β'
  have hSlack : 0 < slack := div_pos (by linarith only [hβ'₂]) hβ'₀
  let η := min 1 (min slack (c / (2 * K)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min hSlack (by positivity))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hEtaBeta : η ≤ slack := (min_le_right _ _).trans (min_le_left _ _)
  have hEtaK : η ≤ c / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hAllow : (2 + η) * β' ≤ 1 := by
    have h := (le_div_iff₀ hβ'₀).mp hEtaBeta
    nlinarith only [h]
  have hLoss : K * η ≤ c / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp hEtaK
    nlinarith only [h]
  have hLower := mixtureSharp_lower_sum U f hβ.1 hβ' hη hη₁ hAllow hf
  have hUpper' := hUpper hβ.1 hβ' hη hη₁ hAllow hf
  filter_upwards [hLower,hUpper',hScale,hB.eventually_ge_atTop (4 / c)] with m hlo hup hlog hLarge
  have hB₀ : 0 ≤ B m := zero_le_one.trans (hlog.1.trans hlog.2.1)
  have hLarge' : 4 ≤ B m * c := (div_le_iff₀ hc).mp hLarge
  have hCη : C * η ≤ c / 2 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le).trans hLoss
  have h11η : 11 * η ≤ c / 2 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le).trans hLoss
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hB₀]
  apply abs_le.mpr
  have hLow : polarSharpLeading U f m - 11 * η * B m - 1 ≤ polarMixedSum U f m := hlo
  have hUp : polarMixedSum U f m ≤ polarSharpLeading U f m + C * η * B m + 2 := hup.1
  exact ⟨by nlinarith only [hLow,hLarge',mul_le_mul_of_nonneg_right h11η hB₀],
    by nlinarith only [hUp,hLarge',mul_le_mul_of_nonneg_right hCη hB₀]⟩

/-- The actual compiled pruned butterfly realizes the printed gate profile
    with two capacity-weighted terms. -/
theorem mixtureSharp_pruned_gate_law (μ : ProbabilityMeasure OverlapLabel) (f : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    ∃ remainder : ℕ → ℝ,
      (remainder =o[atTop] fun m => Real.logb 2 ((m : ℝ) + f m)) ∧
      ∀ m : ℕ, ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ) =
        (2 : ℝ) ^ m * (2 * (1 - mixtureCapacity μ) * Real.logb 2 (m : ℝ) +
          2 * mixtureCapacity μ * Real.logb 2 ((m : ℝ) + f m) + remainder m) := by
  let U : InteriorBms := ⟨μ, interiorBms_of_capacity hI⟩
  refine ⟨fun m => polarMixedSum U f m - polarSharpLeading U f m, mixtureSharp_mixed_sum_law U f hβ hf,?_⟩
  intro m
  have h := congrArg (fun r : ℚ => (r : ℝ))
    (gates_eq_mixed_density_sum (mixtureThresholdInformation μ (f m) : Word m → Prop))
  have hg : ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ) =
      (2 : ℝ) ^ m * polarMixedSum U f m := by
    simpa only [polarMixedSum, U, Rat.cast_natCast, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat] using h
  rw [hg]
  dsimp [polarSharpLeading,U]
  ring

/-- The actual pruned cost satisfies the printed logarithmic upper bound
    and the strict sub-square-root-log bound in the stipulated regime. -/
theorem mixtureSharp_pruned_growth (μ : ProbabilityMeasure OverlapLabel) (f : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    let gates (m : ℕ) := ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ)
    (gates =O[atTop] fun m => (2 : ℝ) ^ m * (Real.logb 2 (m : ℝ) + Real.logb 2 (f m))) ∧
    (((fun m => Real.logb 2 (f m)) =o[atTop] fun m => Real.sqrt (m : ℝ)) →
      gates =o[atTop] fun m => (2 : ℝ) ^ m * Real.sqrt (m : ℝ)) := by
  have hFn := mixtureSharp_pruned_gate_law μ f hI hβ hf
  obtain ⟨r,hr,hGates⟩ := hFn
  dsimp only
  let gates (m : ℕ) := ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ)
  let scale (m : ℕ) := Real.logb 2 ((m : ℝ) + f m)
  let Q (m : ℕ) := Real.logb 2 (m : ℝ) + Real.logb 2 (f m)
  have hGateO : gates =O[atTop] fun m => (2 : ℝ) ^ m * Q m := by
    refine IsBigO.of_bound 6 ?_
    filter_upwards [hf,eventually_ge_atTop (2 : ℕ),hr.bound zero_lt_one] with m hfm hm hRem
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm₀ : (0 : ℝ) < m := by linarith only [hmR]
    have hf₀ : 0 < f m := zero_lt_one.trans_le hfm.1
    have hA : 1 ≤ Real.logb 2 (m : ℝ) := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hmR
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hB : Real.logb 2 (m : ℝ) ≤ scale m :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) hm₀ (by linarith only [hf₀])
    have hQ : 1 ≤ Q m := hA.trans (le_add_of_nonneg_right
      (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hfm.1))
    have hQsum : scale m ≤ 2 * Q m := by
      have h1 : (m : ℝ) ≤ (m : ℝ) * f m := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hfm.1 hm₀.le
      have h2 : f m ≤ (m : ℝ) * f m := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m by linarith only [hmR]) hf₀.le
      have hProd : (m : ℝ) + f m ≤ 2 * ((m : ℝ) * f m) := by linarith only [h1,h2]
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hProd
      rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hm₀.ne' hf₀.ne'),
        Real.logb_mul hm₀.ne' hf₀.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
      change scale m ≤ 1 + Q m at h
      linarith only [h,hQ]
    have hRem' : r m ≤ scale m := by
      change ‖r m‖ ≤ 1 * ‖scale m‖ at hRem
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (zero_le_one.trans (hA.trans hB)), one_mul] at hRem
      exact (le_abs_self _).trans hRem
    have hCoeff := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hI.2.le)
    have hPrimary : gates m ≤ (2 : ℝ) ^ m * (3 * scale m) := by
      change ((PrunedCircuit.compile m (mixtureThresholdInformation μ (f m))).gates : ℝ) ≤ _
      rw [hGates]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hCoeff,hRem']
    rw [Real.norm_of_nonneg (by dsimp [gates]; positivity),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hQ))]
    calc
      _ ≤ (2 : ℝ) ^ m * (3 * scale m) := hPrimary
      _ ≤ (2 : ℝ) ^ m * (3 * (2 * Q m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQsum (by norm_num)) (by positivity)
      _ = _ := by ring
  refine ⟨hGateO,?_⟩
  intro hF
  have hLog : (fun m : ℕ => Real.logb 2 (m : ℝ)) =o[atTop] fun m => Real.sqrt (m : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' : (fun m : ℕ => (Real.log 2)⁻¹ * Real.log (m : ℝ)) =o[atTop]
        fun m : ℕ => (m : ℝ) ^ (1 / 2 : ℝ) := h.const_mul_left (Real.log 2)⁻¹
    simpa only [Real.sqrt_eq_rpow, Real.logb, div_eq_mul_inv, mul_comm] using h'
  exact hGateO.trans_isLittleO ((isBigO_refl (fun m : ℕ => (2 : ℝ)^m) atTop).mul_isLittleO (hLog.add hF))

/-- The sharp pruned budget bounds the minimum circuit cost of the actual
    systematic parity map of the threshold code. The upward-closure input
    is the published coordinatewise polar degradation order. -/
theorem mixtureSharp_systematic_growth (μ : ProbabilityMeasure OverlapLabel) (f : ℕ → ℝ)
    (hI : mixtureCapacity μ ∈ Set.Ioo (0 : ℝ) 1) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 2 : ℝ))
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ)))
    (hUp : ∀ (m : ℕ) (x y : Word m), x ≤ y →
      mixtureThresholdInformation μ (f m) x → mixtureThresholdInformation μ (f m) y) :
    let p (m : ℕ) : Word m → Prop := mixtureThresholdInformation μ (f m)
    let gates (m : ℕ) := ((PrunedCircuit.compile m (p m)).gates : ℝ)
    let k (m : ℕ) :=
      letI : DecidablePred (p m) := Classical.decPred _
      (xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator (p m)).mulVecLin)
        (p m) (polarCanonical_information_bijective (p m) (hUp m))) : ℝ)
    (∀ m, k m ≤ gates m) ∧
    (k =O[atTop] fun m : ℕ => (2 : ℝ) ^ m * (Real.logb 2 (m : ℝ) + Real.logb 2 (f m))) ∧
    (((fun m : ℕ => Real.logb 2 (f m)) =o[atTop] fun m : ℕ => Real.sqrt (m : ℝ)) →
      k =o[atTop] fun m : ℕ => (2 : ℝ) ^ m * Real.sqrt (m : ℝ)) := by
  classical
  dsimp only
  let p (m : ℕ) : Word m → Prop := mixtureThresholdInformation μ (f m)
  let gates (m : ℕ) := ((PrunedCircuit.compile m (p m)).gates : ℝ)
  let k (m : ℕ) := (xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator (p m)).mulVecLin)
    (p m) (polarCanonical_information_bijective (p m) (hUp m))) : ℝ)
  have hk (m : ℕ) : k m ≤ gates m := by
    change (xorGateComplexity _ : ℝ) ≤ ((PrunedCircuit.compile m (p m)).gates : ℝ)
    exact_mod_cast polarCanonical_xorGateComplexity_le (p m) (hUp m)
  have hBigO : k =O[atTop] gates := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun m => ?_)
    rw [one_mul, Real.norm_of_nonneg (by dsimp [k]; positivity),
      Real.norm_of_nonneg (by dsimp [gates]; positivity)]
    exact hk m
  obtain ⟨hBudget, hSmall⟩ := mixtureSharp_pruned_growth μ f hI hβ hf
  exact ⟨hk, hBigO.trans hBudget, fun h => hBigO.trans_isLittleO (hSmall h)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
