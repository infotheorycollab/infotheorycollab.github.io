import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BecExplicitConstants
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedDepthCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarStageOne

/-! The explicit BEC gate bound from the exact mixed-density estimate at one cut. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem gates_le_normalized_cut {m s : ℕ} (p : Word m → Prop) (hs : s ≤ m) :
    ((PrunedCircuit.compile m p).gates : ℝ) ≤
      (s + ((m - s : ℕ) : ℝ) * (mixedDensity p s : ℝ)) * 2 ^ m := by
  have h : ((PrunedCircuit.compile m p).gates : ℝ) ≤
      (s : ℝ) * 2 ^ m + (mixedCount p s : ℝ) * (((m - s : ℕ) : ℝ) * 2 ^ (m - s)) := by
    exact_mod_cast PrunedCircuit.gates_compile_le_at_depth p s hs
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  convert h using 1
  rw [mixedDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, hpow]
  field_simp
  <;> ring

/-- The stage ceilings for the BEC contraction factor give the printed
nonasymptotic encoder bound whenever those ceilings certify the mixed fraction. -/
theorem gates_le_bec_bound_of_mixed_cut {m : ℕ} (p : Word m → Prop) (f : ℝ)
    (hm : 2 ≤ m) (hf : 1 ≤ f)
    (hcut : let M : ℝ := m + f + 2
      let s := polarPrefixDepth (Real.sqrt (7/8 : ℝ)) m (polarSuffixDepth M) + polarSuffixDepth M
      s < m → (mixedDensity p s : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2)) :
    ((PrunedCircuit.compile m p).gates : ℝ) ≤
      (158 * log2 (m + f) + 292) * 2 ^ m := by
  let M : ℝ := m + f + 2
  let s := polarPrefixDepth (Real.sqrt (7/8 : ℝ)) m (polarSuffixDepth M) + polarSuffixDepth M
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hconst : (s : ℝ) + 1/4 ≤ 158 * log2 (m + f) + 292 := by
    simpa only [s, M, polarPrefixDepth, polarSuffixDepth, Nat.cast_add] using
      (bec_depth_cost_perCoordinate hm' hf)
  have hper : ((PrunedCircuit.compile m p).gates : ℝ) ≤ ((s : ℝ) + 1/4) * 2 ^ m := by
    by_cases hs : s < m
    · apply (gates_le_normalized_cut p hs.le).trans
      gcongr
      apply (mul_le_mul_of_nonneg_left (hcut hs) (Nat.cast_nonneg _)).trans
      have hmpos : (0 : ℝ) < m := by linarith
      have hms : ((m - s : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m s
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) ^ 2)).2
      nlinarith only [hms, mul_nonneg hmpos.le (show (0 : ℝ) ≤ m - 2 by linarith)]
    · have hfull := gates_le_normalized_cut p (s := m) le_rfl
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hfull
      apply hfull.trans
      have hms : (m : ℝ) ≤ s := by exact_mod_cast Nat.le_of_not_gt hs
      gcongr
      linarith
  exact hper.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
