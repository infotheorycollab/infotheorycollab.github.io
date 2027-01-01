import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrSourceInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianJointLogDet

/-! The normalized posterior log determinant for the actual two-SNR observations. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The actual posterior covariance A is positive definite, has integrable
log determinant, and obeys the logarithmic lower bound for Lemma 2(b). -/
theorem dualSnrSourceCovariance_logDet_ge {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let A := dualSnrSourceCovariance code t s
    (∀ᵐ ω ∂dualSnrMeasure code, (A ω).PosDef) ∧
      Integrable (fun ω => log (A ω).det) (dualSnrMeasure code) ∧
      log (dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t)) ≤
        (∫ ω, log (A ω).det ∂dualSnrMeasure code) / (k : ℝ) := by
  intro A
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let J := dualSnrSourceObservationLaw code t s
  let S := code.S ∘ (Prod.fst : DualSnrSample code → code.Ω)
  let F := dualSnrObservation (code := code) t s
  let b := (n : ℝ) / (k : ℝ)
  let d := dFn b (cParam P N1) s / (1 + t)
  have hS : MeasurePreserving S (dualSnrMeasure code) (awgnNoise k 1) :=
    (⟨code.S_meas, code.S_law⟩ : MeasurePreserving code.S code.prob (awgnNoise k 1)).comp
      (dualSnrMeasure_preserving_fst code)
  have hc := cParam_lt_one hP hN1
  have hc₀ := cParam_pos hP hN1
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have ht₀ : 0 < 1 + t := by positivity
  have hd : 0 < d := div_pos (dFn_pos hc hs) ht₀
  have hd₁ : d ≤ 1 := (div_le_one ht₀).mpr ((dFn_le_one hb hc₀ hc hs).trans (by linarith))
  obtain ⟨hSource, hInfo⟩ := dualSnrSourceObservationLaw_information_le code hk hn hP hN1 ht hs
  have hJInfo : klDiv J (J.fst.prod J.snd) ≤ ENNReal.ofReal ((k : ℝ) / 2 * log (1 / d)) := by
    rw [hSource]
    exact hInfo
  exact gaussian_sourcePosterior_logDet_ge_of_information_limit hk (dualSnrMeasure code)
    hS (dualSnrObservation_measurable code t s) hd hd₁ hJInfo

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
