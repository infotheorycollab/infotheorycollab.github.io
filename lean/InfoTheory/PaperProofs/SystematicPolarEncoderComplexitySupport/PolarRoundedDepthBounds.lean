import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedPrefixDepthWindows
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Rounding the two purification depths preserves their capacity-dependent coefficient. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The early lower windows give the desired leading coefficient with an
    error paid only at the larger logarithmic scale. -/
theorem polar_depth_rounding_lower {m : ℕ} (ε : ℕ → ℝ) {A B I η δ : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hI : I ∈ Set.Icc 0 1)
    (hη : 0 ≤ η) (hη₂ : η ≤ 2) (hδ : 0 ≤ δ)
    (hl : ⌊(2 - η) * B⌋₊ ≤ m) (hnonneg : ∀ j, 0 ≤ ε j)
    (hEarly : ∀ j < ⌊(2 - η) * A⌋₊, 1 - δ ≤ ε j)
    (hLate : ∀ j, ⌊(2 - η) * A⌋₊ ≤ j → j < ⌊(2 - η) * B⌋₊ → I - δ ≤ ε j) :
    2 * ((1 - I) * A + I * B) - (η + 2 * δ) * B - 1 ≤ ∑ j ∈ Finset.range m, ε j := by
  let e := ⌊(2 - η) * A⌋₊
  let l := ⌊(2 - η) * B⌋₊
  have hCoeff : 0 ≤ 2 - η := by linarith only [hη₂]
  have he : e ≤ l := Nat.floor_mono (mul_le_mul_of_nonneg_left hAB hCoeff)
  have heLow : (2 - η) * A - 1 ≤ (e : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((2 - η) * A)]
  have hlLow : (2 - η) * B - 1 ≤ (l : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((2 - η) * B)]
  have hlUp : (l : ℝ) ≤ 2 * B :=
    (Nat.floor_le (mul_nonneg hCoeff (hA.trans hAB))).trans
      (by nlinarith only [mul_nonneg hη (hA.trans hAB)])
  have hBlend : (1 - I) * A + I * B ≤ B := by
    have h := mul_le_mul_of_nonneg_left hAB (sub_nonneg.mpr hI.2)
    linarith only [h, show (1 - I) * B + I * B = B by ring]
  have hBound := mixedPrefix_depth_window_lower he hl ε I δ hnonneg hEarly hLate
  have h1 := mul_le_mul_of_nonneg_right heLow (sub_nonneg.mpr hI.2)
  have h2 := mul_le_mul_of_nonneg_right hlLow hI.1
  have h3 := mul_le_mul_of_nonneg_right hlUp hδ
  have h4 := mul_le_mul_of_nonneg_left hBlend hη
  nlinarith only [hBound, h1, h2, h3, h4]

/-- For the sufficient windows, the two ceilings cost at most one, and the
    warmup and tail errors enter additively. -/
theorem polar_depth_rounding_upper {m tail : ℕ} (ε : ℕ → ℝ) {A B I η δ τ C : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hI : I ∈ Set.Icc 0 1)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hl : ⌈(2 + η) * B⌉₊ ≤ tail) (ht : tail ≤ m) (hClip : (tail : ℝ) ≤ C * B)
    (hEarly : ∀ j < ⌈(2 + η) * A⌉₊, ε j ≤ 1)
    (hMid : ∀ j, ⌈(2 + η) * A⌉₊ ≤ j → j < ⌈(2 + η) * B⌉₊ → ε j ≤ I + δ)
    (hLate : ∀ j, ⌈(2 + η) * B⌉₊ ≤ j → j < tail → ε j ≤ δ)
    (hTail : ∀ j, tail ≤ j → j < m → ε j ≤ τ) :
    (∑ j ∈ Finset.range m, ε j) ≤
      2 * ((1 - I) * A + I * B) + (η + C * δ) * B + 1 + (m : ℝ) * τ := by
  have hCoeff : 0 ≤ 2 + η := by positivity
  have hOrder := Nat.ceil_mono (mul_le_mul_of_nonneg_left hAB hCoeff)
  have hEarlyCeil := (Nat.ceil_lt_add_one (mul_nonneg hCoeff hA)).le
  have hLateCeil := (Nat.ceil_lt_add_one (mul_nonneg hCoeff (hA.trans hAB))).le
  have hBlend : (1 - I) * A + I * B ≤ B := by
    have h := mul_le_mul_of_nonneg_left hAB (sub_nonneg.mpr hI.2)
    linarith only [h, show (1 - I) * B + I * B = B by ring]
  have hWindow := mixedPrefix_depth_window_upper hOrder hl ht ε I δ τ hδ hτ hEarly hMid hLate hTail
  have h1 := mul_le_mul_of_nonneg_right hEarlyCeil (sub_nonneg.mpr hI.2)
  have h2 := mul_le_mul_of_nonneg_right hLateCeil hI.1
  have h3 := mul_le_mul_of_nonneg_right hClip hδ
  have h4 := mul_le_mul_of_nonneg_left hBlend hη
  nlinarith only [hWindow,h1,h2,h3,h4]

/-- Before the rounded necessary cutoff, the centered branch count
    remains below the logarithmic target after allowing a fixed margin. -/
theorem polar_necessary_window_margin {j : ℕ} {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hη₂ : η ≤ 2) (hDepth : j ≤ ⌊(2 - η) * A⌋₊) :
    let d : ℝ := η * A / 4
    0 < d ∧ (j : ℝ) / (4 * d ^ 2) ≤ 8 / (η ^ 2 * A) ∧
      (2 : ℝ) ^ ((j : ℝ) / 2 + d) ≤ (2 : ℝ) ^ ((1 - η / 4) * A) := by
  dsimp only
  have hJR : (j : ℝ) ≤ (2 - η) * A :=
    (by exact_mod_cast hDepth : (j : ℝ) ≤ (⌊(2 - η) * A⌋₊ : ℕ)).trans
      (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hη₂) hA.le))
  let d := η * A / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hJA : (j : ℝ) ≤ 2 * A := by nlinarith only [hJR, mul_nonneg hη.le hA.le]
  refine ⟨hd, ?_, ?_⟩
  · apply (div_le_div_iff₀ (show 0 < 4 * d ^ 2 by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hJA (show 0 ≤ η ^ 2 * A by positivity)
    dsimp [d]
    nlinarith only [h]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hJR]

/-- A depth past the rounded sufficient cutoff leaves a linear margin
    in the fair suffix count after subtracting the constant warmup. -/
theorem polar_sufficient_window_margin {s n : ℕ} {A η : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hWarm : (s : ℝ) ≤ η * A / 4)
    (hDepth : ⌈(2 + η) * A⌉₊ ≤ s + n)
    (hVariance : 64 ≤ η ^ 3 * (n : ℝ)) :
    let d : ℝ := η * (n : ℝ) / 16
    0 < d ∧ (n : ℝ) / (4 * d ^ 2) ≤ η ∧ (2 : ℝ) ^ A ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - d) := by
  dsimp only
  have hDepthR : (2 + η) * A ≤ (s : ℝ) + n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hDepth)
  have hLen : (2 + 3 * η / 4) * A ≤ (n : ℝ) := by linarith only [hDepthR,hWarm]
  have hn : (0 : ℝ) < n :=
    (mul_pos (by linarith only [hη]) hA).trans_le hLen
  let d := η * (n : ℝ) / 16
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨hd, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hVariance hn.le
    apply (div_le_iff₀ (show 0 < 4 * d ^ 2 by positivity)).mpr
    dsimp [d]
    nlinarith only [hmul]
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hCoef : 0 ≤ 1 / 2 - η / 16 := by linarith only [hη₁]
    have hMargin : 1 ≤ (1 / 2 - η / 16) * (2 + 3 * η / 4) := by
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁),hη]
    have h1 := mul_le_mul_of_nonneg_right hMargin hA.le
    have h2 := mul_le_mul_of_nonneg_left hLen hCoef
    change A ≤ n / 2 - d
    dsimp [d]
    linarith only [h1,h2]

/-- The admissible threshold range keeps the larger logarithmic scale
    below any slightly greater linear exponent, uniformly for large blocks. -/
theorem polarLogScale_eventually_bounds (f : ℕ → ℝ) {β β' : ℝ}
    (hβ : 0 < β) (hβ' : β < β')
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ Real.logb 2 (m : ℝ) ∧ Real.logb 2 (m : ℝ) ≤ Real.logb 2 (m + f m) ∧
      Real.logb 2 (m + f m) ≤ β' * (m : ℝ) := by
  have hLog := (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hGap : 0 < β' - β := sub_pos.mpr hβ'
  filter_upwards [hf, eventually_ge_atTop (2 : ℕ),
    (tendsto_order.1 hLog).2 β hβ, eventually_ge_atTop ⌈1 / (β' - β)⌉₊] with m hfm hm hSlow hLarge
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hmR]
  have hmExp : (m : ℝ) ≤ (2 : ℝ) ^ (β * (m : ℝ)) := by
    have h : Real.logb 2 (m : ℝ) / m < β := hSlow
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hm0).mp
      ((div_lt_iff₀ hm0).mp h).le
  have hMono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < 2 by norm_num) hmR
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hMono
  have hUpper : Real.logb 2 (m + f m) ≤ 1 + β * (m : ℝ) := by
    have hh : (m : ℝ) + f m ≤ 2 * (2 : ℝ) ^ (β * (m : ℝ)) := by linarith only [hmExp, hfm.2]
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show 0 < (m : ℝ) + f m by linarith only [hm0,hfm.1]) hh
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num)] at h
    exact h
  have hCeil : 1 / (β' - β) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLarge)
  have hProduct := (div_le_iff₀ hGap).mp hCeil
  refine ⟨hMono, Real.logb_le_logb_of_le (by norm_num) hm0 (by linarith only [hfm.1]), ?_⟩
  nlinarith only [hUpper,hProduct]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
