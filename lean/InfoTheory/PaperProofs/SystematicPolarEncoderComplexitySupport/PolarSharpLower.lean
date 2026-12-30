import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpUpper
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPureFractionBounds

/-! The two necessary purification windows for the actual BMS threshold set. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem eventual_constant_mul_sublinear_power_le (x : ℕ → ℝ) (hx : Tendsto x atTop atTop)
    {δ c k : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ m in atTop, (x m) ^ (1 - δ) * k ≤ c * x m := by
  have hRatio : 0 < k / c := div_pos hk hc
  filter_upwards [hx.eventually_gt_atTop 0, hx.eventually_ge_atTop ((k / c) ^ (1 / δ))] with m hm hLarge
  have he : ((k / c) ^ (1 / δ)) ^ δ = k / c := by
    rw [← Real.rpow_mul hRatio.le, show 1 / δ * δ = 1 by field_simp [hδ.ne'], Real.rpow_one]
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (k / c) ^ (1 / δ)) hLarge hδ.le
  rw [he] at h
  calc
    _ ≤ (x m) ^ (1 - δ) * ((x m) ^ δ * c) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h) (by positivity)
    _ = ((x m) ^ (1 - δ) * (x m) ^ δ) * c := by ring
    _ = _ := by rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one, mul_comm]

/-- The lower half of the exact universal law, with the two necessary
    cutoffs measured in the actual mixed prefix profile. -/
theorem mixtureSharp_lower_sum (U : InteriorBms) (f : ℕ → ℝ)
    {β β' η : ℝ} (hβ : 0 < β) (hβ' : β < β') (hη : 0 < η) (hη₁ : η ≤ 1)
    (hBeta : (2 + η) * β' ≤ 1)
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    ∀ᶠ m : ℕ in atTop,
      let A := Real.logb 2 (m : ℝ)
      let B := Real.logb 2 ((m : ℝ) + f m)
      let I := mixtureCapacity U.val
      2 * ((1 - I) * A + I * B) - 11 * η * B - 1 ≤
        ∑ j ∈ Finset.range m, (mixedDensity (mixtureThresholdInformation U.val (f m) : Word m → Prop) j : ℝ) := by
  let Z := mixtureOverlap U.val
  have hZ : Z ∈ Set.Ioo (0 : ℝ) 1 := U.property
  have hβ'₀ : 0 < β' := hβ.trans hβ'
  have hβ'₂ : 0 < 1 - 2 * β' := by nlinarith only [hBeta,mul_pos hη hβ'₀]
  let γ := (1 - β) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hβ',hβ'₂]
  have hLn : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLn5 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  let cG := min (Real.log 2) ((1 - 2 * β') * Real.log (5 / 4))
  let cB := γ * Real.log 2
  have hcG : 0 < cG := lt_min hLn (mul_pos hβ'₂ hLn5)
  have hcB : 0 < cB := mul_pos hγ hLn
  have hLogZ : 0 < -Real.log Z := neg_pos.mpr (Real.log_neg hZ.1 hZ.2)
  have hLogD : 0 < -Real.log (1 - Z) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hZ.2) (by linarith only [hZ.1]))
  have hδ : 0 < η / 4 := by positivity
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp hNat
  have hTotal : Tendsto (fun m : ℕ => (m : ℝ) + f m) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hf,hNat.eventually_ge_atTop r] with m hfm hr
    linarith only [hr,hfm.1]
  have hSlow := (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp hNat
  obtain ⟨_,_,hRate⟩ := mixtureSharp_upper_sum U f
  filter_upwards [hf, eventually_ge_atTop (2 : ℕ), polarLogScale_eventually_bounds f hβ hβ' hf,
    hLog.eventually_ge_atTop (8 / η ^ 3), (tendsto_order.1 hSlow).2 (γ / 2) (by positivity),
    eventual_constant_mul_sublinear_power_le _ hTotal hδ hcG hLogZ,
    eventual_constant_mul_sublinear_power_le _ hNat hδ hcB hLogD,
    hRate hβ hβ' hη hη₁ hBeta hf] with m hfm hm hScale hLarge hEarly hPowerG hPowerB hRateM
  dsimp only
  let A := Real.logb 2 (m : ℝ)
  let B := Real.logb 2 ((m : ℝ) + f m)
  let I := mixtureCapacity U.val
  let ε (j : ℕ) := (mixedDensity (mixtureThresholdInformation U.val (f m) : Word m → Prop) j : ℝ)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hmR]
  have hmf₀ : 0 < (m : ℝ) + f m := by linarith only [hmR,hfm.1]
  have hA : 0 < A := zero_lt_one.trans_le hScale.1
  have hAB : A ≤ B := hScale.2.1
  have hB : 0 < B := hA.trans_le hAB
  have hI : I ∈ Set.Icc 0 1 := by
    have h := mixtureEntropy_mem U.val
    have he := mixtureEntropy_complement_capacity U.val
    exact ⟨by linarith only [h.2,he], by linarith only [h.1,he]⟩
  have hη₂ : η ≤ 2 := by linarith only [hη₁]
  have hCoeff : 0 ≤ 2 - η := by linarith only [hη₂]
  have hRight : ⌊(2 - η) * B⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    have h := mul_le_mul_of_nonneg_left hScale.2.2 hCoeff
    have h' := mul_le_mul_of_nonneg_right hBeta (Nat.cast_nonneg (α := ℝ) m)
    nlinarith only [h,h',mul_nonneg hη.le (mul_nonneg hβ'₀.le (Nat.cast_nonneg m))]
  have hLogf : Real.log (f m) ≤ β * m * Real.log 2 := by
    have h := Real.log_le_log (zero_lt_one.trans_le hfm.1) hfm.2
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hLogLn : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos hLn.le (by linarith only [Real.log_two_lt_d9])
  have hInputA : A ≤ (γ / 2) * (m : ℝ) := ((div_lt_iff₀ hm₀).mp hEarly).le
  have hLargeA : 8 ≤ A * η ^ 3 := (div_le_iff₀ (by positivity)).mp hLarge
  have hVarA : 8 / (η ^ 2 * A) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < η^2*A)).mpr
    nlinarith only [hLargeA]
  have hVarB : 8 / (η ^ 2 * B) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < η^2*B)).mpr
    have h := mul_le_mul_of_nonneg_right hAB (by positivity : (0 : ℝ) ≤ η^3)
    nlinarith only [hLargeA,h]
  have hPoint (j : ℕ) (hj : j ≤ m) :
      (j ≤ ⌊(2 - η) * A⌋₊ → 1 - 5 * η ≤ ε j) ∧
      (j ≤ ⌊(2 - η) * B⌋₊ → I - 5 * η ≤ ε j) := by
    let t := m - j
    let p : Word (j+t) → Prop := mixtureThresholdInformation U.val (f m)
    have hM : j + t = m := Nat.add_sub_of_le hj
    have hM' : (j : ℝ) + t = m := by exact_mod_cast hM
    have hMix := pureMixed_density_sum (s := j) (t := t) p
    have hDensity : (mixedDensity p j : ℝ) = ε j := congrArg (fun l =>
      (mixedDensity (mixtureThresholdInformation U.val (f m) : Word l → Prop) j : ℝ)) hM
    rw [hDensity] at hMix
    have hRate' : I - 4 * η ≤ selectedWordFraction p := by
      have h := hRateM.2
      change I - 4 * η ≤ selectedWordFraction
        (mixtureThresholdInformation U.val (f m) : Word (j+t) → Prop)
      rwa [hM]
    have hGood (hc : j ≤ ⌊(2 - η) * B⌋₊) : purePrefixFraction (s := j) (t := t) p ≤ η := by
      obtain ⟨hd,hVar,hPow⟩ := polar_necessary_window_margin hB hη hη₂ hc
      have hjR : (j : ℝ) ≤ (2 - η) * B :=
        (by exact_mod_cast hc : (j : ℝ) ≤ (⌊(2 - η) * B⌋₊ : ℕ)).trans
          (Nat.floor_le (mul_nonneg hCoeff hB.le))
      have hTime : (1 - 2 * β') * (m : ℝ) ≤ (t : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hScale.2.2 hCoeff
        have h2 := mul_nonneg hη.le (mul_nonneg hβ'₀.le hm₀.le)
        nlinarith only [hjR,h1,h2,hM']
      refine (mixtureRateOne_early_fraction_le (s := j) (t := t) U.val hfm.1 hd hZ ?_).trans
        (hVar.trans hVarB)
      calc
        _ ≤ (2 : ℝ) ^ ((1 - η / 4) * B) * (-Real.log Z) := mul_le_mul_of_nonneg_right hPow hLogZ.le
        _ = ((m : ℝ) + f m) ^ (1 - η / 4) * (-Real.log Z) := by
          rw [mul_comm (1 - η / 4) B, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [show (2 : ℝ) ^ B = (m : ℝ) + f m from Real.rpow_logb (by norm_num) (by norm_num) hmf₀]
        _ ≤ cG * ((m : ℝ) + f m) := hPowerG
        _ ≤ f m * Real.log 2 + (t : ℝ) * Real.log (5 / 4) := by
          have h1 := mul_le_mul_of_nonneg_right (min_le_left (Real.log 2) ((1 - 2 * β') * Real.log (5 / 4)))
            (zero_le_one.trans hfm.1)
          have h2 := mul_le_mul_of_nonneg_right (min_le_right (Real.log 2) ((1 - 2 * β') * Real.log (5 / 4))) hm₀.le
          have h3 := mul_le_mul_of_nonneg_right hTime hLn5.le
          nlinarith only [h1,h2,h3]
    have hBad (hc : j ≤ ⌊(2 - η) * A⌋₊) :
        purePrefixFraction (s := j) (t := t) (fun w => ¬p w) ≤ η := by
      obtain ⟨hd,hVar,hPow⟩ := polar_necessary_window_margin hA hη hη₂ hc
      have hjR : (j : ℝ) ≤ (2 - η) * A :=
        (by exact_mod_cast hc : (j : ℝ) ≤ (⌊(2 - η) * A⌋₊ : ℕ)).trans
          (Nat.floor_le (mul_nonneg hCoeff hA.le))
      have hTime : (1 - γ) * (m : ℝ) ≤ t := by
        nlinarith only [hjR,hInputA,hM',mul_nonneg hη.le hA.le]
      refine (mixtureRateZero_early_fraction_le (s := j) (t := t) U.val hfm.1 hd hZ ?_).trans
        (hVar.trans hVarA)
      calc
        _ ≤ (2 : ℝ) ^ ((1 - η / 4) * A) * (-Real.log (1 - Z)) :=
          mul_le_mul_of_nonneg_right hPow hLogD.le
        _ = (m : ℝ) ^ (1 - η / 4) * (-Real.log (1 - Z)) := by
          rw [mul_comm (1 - η / 4) A, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [show (2 : ℝ) ^ A = (m : ℝ) from Real.rpow_logb (by norm_num) (by norm_num) hm₀]
        _ ≤ cB * (m : ℝ) := hPowerB
        _ ≤ (t : ℝ) * Real.log 2 - Real.log (f m) - Real.log (Real.log 2) := by
          have h := mul_le_mul_of_nonneg_right hTime hLn.le
          dsimp [cB,γ]
          dsimp [γ] at h
          nlinarith only [h,hLogf,hLogLn]
    constructor
    · intro h
      have hc := Nat.floor_mono (mul_le_mul_of_nonneg_left hAB hCoeff)
      linarith only [hMix,hGood (h.trans hc),hBad h,hη]
    · intro h
      have hRateBound := (purePrefixFraction_sandwich_rate p).2
      linarith only [hMix,hGood h,hRate',hRateBound]
  have hOrder := Nat.floor_mono (mul_le_mul_of_nonneg_left hAB hCoeff)
  have hSum := polar_depth_rounding_lower ε hA.le hAB hI hη.le hη₂
    (show 0 ≤ 5*η by positivity) hRight
    (fun _ => by dsimp [ε,mixedDensity]; positivity)
    (fun j hj => (hPoint j (hj.le.trans (hOrder.trans hRight))).1 hj.le)
    (fun j _ hj => (hPoint j (hj.le.trans hRight)).2 hj.le)
  nlinarith only [hSum]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
