import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedDepthCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarAffineComplexity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpTailCut

/-! The systematic circuit bound in the polynomial threshold range. -/

open Matrix Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Once the mixed fraction has reached the tail cutoff, the remaining
    butterflies cost at most one full layer. -/
theorem mixedDensity_tail_gateCost_le {m s : ℕ} (p : Word m → Prop)
    (hm : 2 ≤ m) (hs : s ≤ m)
    (hTail : s < m → (mixedDensity p s : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2)) :
    (mixedCount p s : ℝ) * (((m - s : ℕ) : ℝ) * 2 ^ (m - s)) ≤ (2 : ℝ) ^ m := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · let t := m - s
    have ht : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m s
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hScale : (mixedDensity p s : ℝ) * (t : ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (hTail hlt) (show 0 ≤ (t : ℝ) by positivity)
      apply h.trans
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) ^ 2)]
      nlinarith only [ht, hmR, mul_nonneg (show 0 ≤ (m : ℝ) by positivity)
        (show 0 ≤ (m : ℝ) - 1 by linarith only [hmR])]
    rw [mixedDensity] at hScale
    push_cast at hScale
    have hp : (2 : ℝ) ^ m = 2 ^ t * 2 ^ s := by
      rw [← pow_add, show t + s = m from Nat.sub_add_cancel hs]
    have h := mul_le_mul_of_nonneg_right hScale (show 0 ≤ (2 : ℝ) ^ m by positivity)
    rw [hp] at h
    rw [hp]
    convert h using 1 <;> field_simp <;> ring
  · simp

/-- The canonical encoder uses O(N log₂ log₂ N) gates for every eventually
    polynomial threshold exponent, regardless of the conditional batch input. -/
theorem mixturePolar_systematic_polynomial_upper (μ : ProbabilityMeasure OverlapLabel)
    (f : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d) (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (m : ℝ) ^ d)
    (hUp : ∀ (m : ℕ) (x y : Word m), x ≤ y →
      mixtureThresholdInformation μ (f m) x → mixtureThresholdInformation μ (f m) y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let p : Word m → Prop := mixtureThresholdInformation μ (f m)
      letI : DecidablePred p := Classical.decPred p
      (xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
        (polarCanonical_information_bijective p (hUp m))) : ℝ) ≤
        C * 2 ^ m * Real.logb 2 (m : ℝ) := by
  classical
  obtain ⟨C, hC, hTail⟩ := mixture_sharp_tail_cut
  refine ⟨(2 * C + 1) * (2 + d) + 1, by nlinarith only [hC, hd], ?_⟩
  filter_upwards [hf, eventually_ge_atTop (2 : ℕ)] with m hfm hm
  let p : Word m → Prop := mixtureThresholdInformation μ (f m)
  let s := min m ⌈C * Real.logb 2 ((m : ℝ) + f m + 2)⌉₊
  let A := Real.logb 2 (m : ℝ)
  let k := xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
    (polarCanonical_information_bijective p (hUp m)))
  have hs : s ≤ m := min_le_left _ _
  have hData := hTail μ hm hfm.1
  have hS : (s : ℝ) ≤ (2 * C + 1) * Real.logb 2 ((m : ℝ) + f m) := hData.1
  have hMix := mixedDensity_tail_gateCost_le p hm hs (fun hsm => hData.2.2 s le_rfl hsm)
  have hBound := (polarCanonical_xorGateComplexity_le p (hUp m)).trans
    (PrunedCircuit.gates_compile_le_at_depth p s hs)
  have hReal : (k : ℝ) ≤ (s : ℝ) * 2 ^ m +
      (mixedCount p s : ℝ) * (((m - s : ℕ) : ℝ) * 2 ^ (m - s)) := by
    exact_mod_cast hBound
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hmR]
  have hm₁ : (1 : ℝ) ≤ m := by linarith only [hmR]
  have hA : 1 ≤ A := by
    simpa [A] using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hmR
  have hPowM : (m : ℝ) ≤ (m : ℝ) ^ (1 + d) := by
    calc
      (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (1 + d) := Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith only [hd])
  have hPowF : f m ≤ (m : ℝ) ^ (1 + d) :=
    hfm.2.trans (Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith))
  have hLog : Real.logb 2 ((m : ℝ) + f m) ≤ (2 + d) * A := by
    have hLe : (m : ℝ) + f m ≤ 2 * (m : ℝ) ^ (1 + d) := by linarith only [hPowM, hPowF]
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by linarith only [hmR, hfm.1] : 0 < (m : ℝ) + f m) hLe
    rw [Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hm₀ _).ne',
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_rpow_eq_mul_logb_of_pos hm₀] at h
    change _ ≤ 1 + (1 + d) * A at h
    linarith only [h, hA]
  have hSP := hS.trans (mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2 * C + 1 by linarith only [hC]))
  have hCosts := hReal.trans (add_le_add_right hMix ((s : ℝ) * 2 ^ m))
  have hScale := mul_le_mul_of_nonneg_right (show (s : ℝ) + 1 ≤ ((2 * C + 1) * (2 + d) + 1) * A by
    nlinarith only [hSP, hA]) (by positivity : 0 ≤ (2 : ℝ) ^ m)
  exact hCosts.trans (by convert hScale using 1 <;> ring)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
