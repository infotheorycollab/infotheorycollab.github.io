import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyDeficit
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations

/-! The exact Gaussian marginal of the actual auxiliary source observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Normalizing the source observation by `√(1 + t)` gives its standard
Gaussian marginal for every nonnegative source gain. -/
theorem dualSnrNormalizedSourceObservation_law {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (dualSnrMeasure code).map (fun ω => (sqrt (1 + t))⁻¹ •
      (dualSnrObservation (code := code) t s ω).1) = awgnNoise k 1 := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let a := sqrt t / sqrt (1 + t)
  let b := (sqrt (1 + t))⁻¹
  let J (ω : DualSnrSample code) := (code.S ω.1, ω.2.1)
  let F (p : (Fin k → ℝ) × (Fin k → ℝ)) := a • p.1 + b • p.2
  have ht₁ : 0 < 1 + t := by positivity
  have hNorm : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [div_pow, inv_pow, sq_sqrt ht, sq_sqrt ht₁.le]
    field_simp [ht₁.ne'] <;> ring
  have hJ : MeasurePreserving J (dualSnrMeasure code) ((awgnNoise k 1).prod (awgnNoise k 1)) :=
    (show MeasurePreserving code.S code.prob (awgnNoise k 1) from
      ⟨code.S_meas, code.S_law⟩).prod measurePreserving_fst
  have hF : Measurable F := by
    change Measurable (a • (Prod.fst : (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ) + b • Prod.snd)
    exact (measurable_fst.const_smul a).add (measurable_snd.const_smul b)
  have hRead (ω : DualSnrSample code) :
      b • (dualSnrObservation (code := code) t s ω).1 = F (J ω) := by
    funext i
    change b * (sqrt t * code.S ω.1 i + ω.2.1 i) = a * code.S ω.1 i + b * ω.2.1 i
    dsimp only [a, b]
    rw [div_eq_mul_inv]
    ring
  have hLaw : ((awgnNoise k 1).prod (awgnNoise k 1)).map F = awgnNoise k 1 :=
    gaussianMehler_map_std a b hNorm
  rw [← hJ.map_eq, Measure.map_map hF hJ.measurable] at hLaw
  change (dualSnrMeasure code).map (fun ω => b • (dualSnrObservation (code := code) t s ω).1) = _
  rw [funext hRead]
  exact hLaw

/-- The actual source observation is isotropic Gaussian with variance `1+t`. -/
theorem dualSnrSourceObservation_law {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    (dualSnrMeasure code).map (fun ω => (dualSnrObservation (code := code) t s ω).1) =
      awgnNoise k (1 + t) := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let T (ω : DualSnrSample code) := (dualSnrObservation (code := code) t s ω).1
  let a := sqrt (1 + t)
  have ha : a ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hTm : Measurable T := measurable_fst.comp (dualSnrObservation_measurable code t s)
  have hNorm : (dualSnrMeasure code).map (fun ω => a⁻¹ • T ω) = awgnNoise k 1 :=
    dualSnrNormalizedSourceObservation_law code ht s
  have hScale : (awgnNoise k 1).map (fun z => a • z) = awgnNoise k (1 + t) := by
    rw [GaussianIcWeakGainSumrate.noise_scale _ zero_le_one, mul_one, sq_sqrt (by positivity : 0 ≤ 1 + t)]
  have hNormalized : Measurable (fun ω => a⁻¹ • T ω) := hTm.const_smul a⁻¹
  have hRescale : Measurable (fun z : Fin k → ℝ => a • z) := measurable_const_smul a
  rw [← hNorm, Measure.map_map hRescale hNormalized] at hScale
  have hRead : (fun z : Fin k → ℝ => a • z) ∘ (fun ω => a⁻¹ • T ω) = T := by
    funext ω
    exact smul_inv_smul₀ ha (T ω)
  rwa [hRead] at hScale

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
