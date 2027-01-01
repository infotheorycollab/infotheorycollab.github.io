import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Regularity
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-! Capping the strong receiver distortion in the compression closure. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Replacing a decoder with the zero estimator keeps the actual source,
encoder, and all receiver noise samples, and leaves other decoders intact. -/
def JsccCode.withZeroDecoderAt {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) : JsccCode K P N k n :=
  { code with
    g := Function.update code.g j (fun _ => 0)
    g_meas := fun i => by
      by_cases h : i = j
      · subst i
        rw [Function.update_self]
        exact measurable_const
      · rw [Function.update_of_ne h]
        exact code.g_meas i
    dist_sq_int := fun i => by
      by_cases h : i = j
      · subst i
        simp only [Function.update_self, sub_zero]
        exact code.S_sq_int
      · rw [Function.update_of_ne h]
        exact code.dist_sq_int i }

/-- The actual source has squared norm `k` in expectation. -/
theorem JsccCode.source_energy {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) : (∫ ω, vecNormSq (code.S ω) ∂code.prob) = (k : ℝ) := by
  calc
    _ = ∫ x, vecNormSq x ∂awgnNoise k 1 := by
      rw [← code.S_law, integral_map code.S_meas.aemeasurable]
      exact GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
    _ = _ := by rw [show vecNormSq = GaussianIcWeakGainSumrate.sqn from rfl,
      GaussianIcWeakGainSumrate.noise_second zero_le_one, mul_one]

/-- At a nonempty source block the zero decoder has normalized MSE one. -/
theorem JsccCode.withZeroDecoderAt_distortion_eq_one {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (hk : 0 < k) (j : Fin K) :
    (code.withZeroDecoderAt j).distortion j = 1 := by
  simp only [JsccCode.withZeroDecoderAt, JsccCode.distortion, Function.update_self, sub_zero]
  change (∫ ω, vecNormSq (code.S ω) ∂code.prob) / (k : ℝ) = 1
  rw [code.source_energy, div_self (Nat.cast_ne_zero.mpr hk.ne')]

/-- Replacing one receiver's decoder does not change another's distortion. -/
theorem JsccCode.withZeroDecoderAt_distortion_eq_of_ne {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) {i j : Fin K} (h : i ≠ j) :
    (code.withZeroDecoderAt j).distortion i = code.distortion i := by
  simp only [JsccCode.withZeroDecoderAt, JsccCode.distortion, Function.update_of_ne h]
  rfl

/-- A radially bounded code can cap the strong receiver's distortion at
one without increasing its original MSE or disturbing the weak decoder. -/
theorem JsccCode.exists_strongDistortion_capped {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ∃ reduced : JsccCode 2 P (noisePair N1 N2) k n, reduced.IsRadiallyBounded ρ ∧
      reduced.distortion 0 = min 1 (code.distortion 0) ∧ reduced.distortion 1 = code.distortion 1 := by
  by_cases h : code.distortion 0 ≤ 1
  · exact ⟨code, hρ, (min_eq_right h).symm, rfl⟩
  · refine ⟨code.withZeroDecoderAt 0, hρ, ?_, code.withZeroDecoderAt_distortion_eq_of_ne (by decide)⟩
    rw [code.withZeroDecoderAt_distortion_eq_one hk, min_eq_left (le_of_not_ge h)]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
