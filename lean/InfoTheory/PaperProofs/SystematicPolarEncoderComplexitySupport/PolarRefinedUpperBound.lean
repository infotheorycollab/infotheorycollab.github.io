import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarRefinedSplitCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTailPrunedCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Corollary 1(a) with the cited circuit bound as an explicit premise. -/

open Matrix MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Minimum XOR count of the canonical parity map at the actual threshold. -/
noncomputable def thresholdParityCost {m : ℕ} (μ : ProbabilityMeasure OverlapLabel) (f : ℝ)
    (hUp : ∀ x y : Word m, x ≤ y → mixtureThresholdInformation μ f x → mixtureThresholdInformation μ f y) : ℕ := by
  classical
  let p : Word m → Prop := mixtureThresholdInformation μ f
  exact xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
    (polarCanonical_information_bijective p hUp))

private theorem logThreshold_scale_bound {m : ℕ} {f : ℝ} (hm : 2 ≤ m) (hf : 1 ≤ f) :
    let X := Real.logb 2 (m : ℝ) + Real.logb 2 f
    1 ≤ X ∧ Real.logb 2 ((m : ℝ) + f) ≤ 2 * X := by
  let X := Real.logb 2 (m : ℝ) + Real.logb 2 f
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₂]
  have hf₀ := zero_lt_one.trans_le hf
  have hA : 1 ≤ Real.logb 2 (m : ℝ) := by
    simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hm₂
  have hX : 1 ≤ X := hA.trans (le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) hf))
  have hp : (m : ℝ) + f ≤ 2 * ((m : ℝ) * f) := by
    nlinarith only [mul_nonneg hm₀.le (sub_nonneg.mpr hf),
      mul_nonneg hf₀.le (show 0 ≤ (m : ℝ) - 1 by linarith only [hm₂])]
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hm₀.ne' hf₀.ne'),
    Real.logb_mul hm₀.ne' hf₀.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  exact ⟨hX, by change _ ≤ 2 * X; change _ ≤ 1 + X at h; linarith only [h, hX]⟩

/-- Every positive slack in the prefix transform exponent yields the
    corresponding refined upper bound with a fixed multiplicative constant. -/
theorem polarThreshold_refined_fixedPower (μ : ProbabilityMeasure OverlapLabel) {a D : ℝ}
    (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hPrefix : ∀ s : ℕ, (xorGateComplexity (fun x => upper s *ᵥ x) : ℝ) ≤ D * 2 ^ s * (1 + (s : ℝ)) ^ a) :
    ∃ D' : ℝ, 0 ≤ D' ∧ ∀ {m : ℕ} {f : ℝ}, 2 ≤ m → 1 ≤ f →
      ∀ hUp : ∀ x y : Word m, x ≤ y → mixtureThresholdInformation μ f x → mixtureThresholdInformation μ f y,
      (thresholdParityCost μ f hUp : ℝ) ≤
        D' * 2 ^ m * (Real.logb 2 (m : ℝ) + Real.logb 2 f) ^ a := by
  classical
  obtain ⟨C, hC, hTail⟩ := mixture_sharp_tail_cut
  let K := 2 * (2 * C + 2)
  have hK : 0 ≤ K := by dsimp [K]; linarith only [hC]
  refine ⟨2 * D * K ^ a + 1, by positivity, ?_⟩
  intro m f hm hf hUp
  let p : Word m → Prop := mixtureThresholdInformation μ f
  let B := Real.logb 2 ((m : ℝ) + f)
  let X := Real.logb 2 (m : ℝ) + Real.logb 2 f
  let s := min m ⌈C * Real.logb 2 ((m : ℝ) + f + 2)⌉₊
  let t := m - s
  let N := (2 : ℝ) ^ m
  have hs : s ≤ m := min_le_left _ _
  have hPow : (2 : ℝ) ^ t * 2 ^ s = N := by
    change (2 : ℝ) ^ (m - s) * 2 ^ s = 2 ^ m
    rw [← pow_add, Nat.sub_add_cancel hs]
  have hTailCut := hTail μ hm hf
  have hS : (s : ℝ) ≤ (2 * C + 1) * B := hTailCut.1
  obtain ⟨hX, hBX⟩ := logThreshold_scale_bound hm hf
  have hSBound : 1 + (s : ℝ) ≤ K * X := by
    have h := mul_le_mul_of_nonneg_left hBX (show 0 ≤ 2 * C + 1 by linarith only [hC])
    dsimp [K]
    nlinarith only [hS, hX, h]
  have hMixed : (mixedCount p s : ℝ) * ((t : ℝ) * 2 ^ t) ≤ N :=
    mixedDensity_tail_gateCost_le p hm hs (fun hsm => hTailCut.2.2 s le_rfl hsm)
  have hOuter := hPrefix s
  have hPower : (1 + (s : ℝ)) ^ a ≤ K ^ a * X ^ a := by
    rw [← Real.mul_rpow hK (zero_le_one.trans hX)]
    exact Real.rpow_le_rpow (by positivity) hSBound ha
  have hOuterScaled : 2 * 2 ^ t * (xorGateComplexity (fun x => upper s *ᵥ x) : ℝ) ≤
      2 * D * K ^ a * N * X ^ a := by
    have h₁ := mul_le_mul_of_nonneg_left hOuter (show 0 ≤ (2 : ℝ) * 2 ^ t by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 2 * D * N by positivity)
    have he : 2 * 2 ^ t * (D * 2 ^ s * (1 + (s : ℝ)) ^ a) =
        2 * D * N * (1 + (s : ℝ)) ^ a := by rw [← hPow]; ring
    rw [he] at h₁
    convert h₁.trans h₂ using 1
    ring
  have hXpow : 1 ≤ X ^ a := Real.one_le_rpow hX ha
  have hMixScaled : (mixedCount p s : ℝ) * ((t : ℝ) * 2 ^ t) ≤ N * X ^ a :=
    hMixed.trans (le_mul_of_one_le_right (by positivity) hXpow)
  have hFinite : (thresholdParityCost μ f hUp : ℝ) ≤
      2 * 2 ^ t * (xorGateComplexity (fun x => upper s *ᵥ x) : ℝ) +
        (mixedCount p s : ℝ) * ((t : ℝ) * 2 ^ t) := by
    exact_mod_cast polarCanonical_refined_bound_at_depth s hs p hUp
  have h := hFinite.trans (add_le_add hOuterScaled hMixScaled)
  convert h using 1
  ring

/-- The conditional exponent bound with little-o slack spelled out by an
    eventual inequality for every positive exponent margin. -/
theorem polarThreshold_refined_upper (μ : ProbabilityMeasure OverlapLabel) (f : ℕ → ℝ)
    (hThreshold : ∀ᶠ m in atTop, 1 ≤ f m)
    (hUp : ∀ (m : ℕ) (x y : Word m), x ≤ y →
      mixtureThresholdInformation μ (f m) x → mixtureThresholdInformation μ (f m) y)
    (hPrefix : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℕ,
      (xorGateComplexity (fun x => upper s *ᵥ x) : ℝ) ≤ D * 2 ^ s * (1 + (s : ℝ)) ^ (1 / 2 + ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (thresholdParityCost μ (f m) (hUp m) : ℝ) ≤
        2 ^ m * (Real.logb 2 (m : ℝ) + Real.logb 2 (f m)) ^ (1 / 2 + ε) := by
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨D, hD, hBound⟩ := hPrefix δ hδ
  obtain ⟨D', _, hFixed⟩ := polarThreshold_refined_fixedPower μ
    (show 0 ≤ 1 / 2 + δ by positivity) hD hBound
  have hLog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hGrowth : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hLog
  filter_upwards [hThreshold, eventually_ge_atTop (2 : ℕ), hGrowth.eventually (eventually_ge_atTop D')]
    with m hf hm hBig
  let A := Real.logb 2 (m : ℝ)
  let X := A + Real.logb 2 (f m)
  have hA : 0 ≤ A := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ m by omega))
  have hX : 1 ≤ X := (logThreshold_scale_bound hm hf).1
  have hAX : A ≤ X := le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) hf)
  have hConstant : D' ≤ X ^ δ := hBig.trans (Real.rpow_le_rpow hA hAX hδ.le)
  calc
    _ ≤ D' * 2 ^ m * X ^ (1 / 2 + δ) := hFixed hm hf (hUp m)
    _ ≤ X ^ δ * 2 ^ m * X ^ (1 / 2 + δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConstant (by positivity))
        (Real.rpow_nonneg (zero_le_one.trans hX) _)
    _ = 2 ^ m * X ^ (1 / 2 + ε) := by
      rw [show X ^ δ * 2 ^ m * X ^ (1 / 2 + δ) = 2 ^ m * (X ^ δ * X ^ (1 / 2 + δ)) by ring,
        ← Real.rpow_add (zero_lt_one.trans_le hX)]
      rw [show δ + (1 / 2 + δ) = 1 / 2 + ε by dsimp [δ]; ring]

/-- A fixed power of the log-blocklength in the threshold retains the
    same refined exponent on the log-log blocklength. -/
theorem polarThreshold_refined_upper_fixedThresholdPower (μ : ProbabilityMeasure OverlapLabel)
    {d : ℝ} (hd : 0 ≤ d)
    (hUp : ∀ (m : ℕ) (x y : Word m), x ≤ y →
      mixtureThresholdInformation μ ((m : ℝ) ^ d) x → mixtureThresholdInformation μ ((m : ℝ) ^ d) y)
    (hPrefix : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℕ,
      (xorGateComplexity (fun x => upper s *ᵥ x) : ℝ) ≤ D * 2 ^ s * (1 + (s : ℝ)) ^ (1 / 2 + ε)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      (thresholdParityCost μ ((m : ℝ) ^ d) (hUp m) : ℝ) ≤
        2 ^ m * Real.logb 2 (m : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  have hf : ∀ᶠ m : ℕ in atTop, 1 ≤ (m : ℝ) ^ d := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact Real.one_le_rpow (by exact_mod_cast hm) hd
  have h := polarThreshold_refined_upper μ (fun m => (m : ℝ) ^ d) hf hUp hPrefix δ hδ
  have hLog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hGrowth : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hLog
  filter_upwards [h, eventually_ge_atTop (2 : ℕ),
    hGrowth.eventually (eventually_ge_atTop ((1 + d) ^ (1 / 2 + δ)))] with m hCost hm hBig
  let A := Real.logb 2 (m : ℝ)
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hA : 0 < A := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < m by omega))
  have he : Real.logb 2 (m : ℝ) + Real.logb 2 ((m : ℝ) ^ d) = (1 + d) * A := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hm₀]
    dsimp [A]
    ring
  rw [he, Real.mul_rpow (by positivity : 0 ≤ 1 + d) hA.le] at hCost
  calc
    _ ≤ 2 ^ m * ((1 + d) ^ (1 / 2 + δ) * A ^ (1 / 2 + δ)) := hCost
    _ ≤ 2 ^ m * (A ^ δ * A ^ (1 / 2 + δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBig (Real.rpow_nonneg hA.le _)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hA, show δ + (1 / 2 + δ) = 1 / 2 + ε by dsimp [δ]; ring]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
