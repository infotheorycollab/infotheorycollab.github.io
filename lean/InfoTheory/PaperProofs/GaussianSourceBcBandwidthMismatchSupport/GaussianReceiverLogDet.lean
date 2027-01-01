import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverSourceInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianJointLogDet
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers

/-! A log-determinant lower bound for a physical receiver with the source observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The covariance of S given a physical receiver's input and the added
source observation is positive definite, and its normalized expected log
determinant is at least log(d_j/(1+tD_j)). -/
theorem JsccCode.receiverSourcePosterior_logDet_ge {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (hk : 0 < k) (hn : 0 < n) (hP : 0 < P) (j : Fin K)
    (hN : 0 < N j) {t : ℝ} (ht : 0 ≤ t) :
    let μ := code.prob.prod (awgnNoise k 1)
    let F (ω : code.Ω × (Fin k → ℝ)) := (code.X ω.1 + code.Z j ω.1, sqrt t • code.S ω.1 + ω.2)
    let H := MeasurableSpace.comap F inferInstance
    letI : MeasurableSpace (code.Ω × (Fin k → ℝ)) := Prod.instMeasurableSpace
    let A := conditionalCrossCovariance μ H (code.S ∘ Prod.fst) (code.S ∘ Prod.fst)
    (∀ᵐ ω ∂μ, (A ω).PosDef) ∧ Integrable (fun ω => log (A ω).det) μ ∧
      log (p2pLimit P (N j) ((n : ℝ) / (k : ℝ)) / (1 + t * code.distortion j)) ≤
        (∫ ω, log (A ω).det ∂μ) / (k : ℝ) := by
  intro μ F H A
  letI : MeasurableSpace (code.Ω × (Fin k → ℝ)) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  let J := code.receiverSourceObservationLaw j t
  let S (ω : code.Ω × (Fin k → ℝ)) := code.S ω.1
  let b := (n : ℝ) / (k : ℝ)
  let d := p2pLimit P (N j) b
  let v := 1 + t * code.distortion j
  have hS : MeasurePreserving S μ (awgnNoise k 1) :=
    (⟨code.S_meas, code.S_law⟩ : MeasurePreserving code.S code.prob (awgnNoise k 1)).comp
      measurePreserving_fst
  have hGain : Measurable (fun z : Fin k → ℝ => sqrt t • z) := measurable_const_smul _
  have hF : Measurable F :=
    ((code.X_meas.add (code.Z_meas j)).comp measurable_fst).prodMk
      ((hGain.comp hS.measurable).add measurable_snd)
  have hJ : J = μ.map (fun ω => (S ω, F ω)) := code.receiverSourceObservationLaw_eq_map j t
  have hInfo := code.receiverSourceObservation_information_le hk hn hP.le j hN ht
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hd : 0 < d := p2pLimit_pos hP hN
  have hv : 1 ≤ v := le_add_of_nonneg_right (mul_nonneg ht (code.distortion_nonneg j))
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hLog : (k : ℝ) / 2 * log (1 / (d / v)) =
      (n : ℝ) / 2 * log (1 + P / N j) + (k : ℝ) / 2 * log v := by
    have hbase : 0 < 1 + P / N j := by positivity
    rw [log_div one_ne_zero (div_pos hd hv₀).ne', log_one, zero_sub, log_div hd.ne' hv₀.ne']
    unfold d p2pLimit b
    rw [log_rpow hbase]
    field_simp [Nat.cast_ne_zero.mpr hk.ne']
    ring
  have hJInfo : klDiv (μ.map (fun ω => (S ω, F ω)))
      ((μ.map (fun ω => (S ω, F ω))).fst.prod (μ.map (fun ω => (S ω, F ω))).snd) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 / (d / v))) := by
    rw [← hJ, hLog]
    exact hInfo
  have hdv : d / v ≤ 1 := (div_le_one hv₀).mpr ((p2pLimit_lt_one hP hN hb).le.trans hv)
  exact gaussian_sourcePosterior_logDet_ge_of_information_limit hk μ hS hF
    (div_pos hd hv₀) hdv hJInfo

/-- The log-determinant lower bound for the actual strong posterior A₁.
Rescaling the physical strong receiver input to G preserves conditioning. -/
theorem dualSnrStrongPosterior_logDet_ge {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {t : ℝ} (ht : 0 ≤ t) :
    let A := dualSnrStrongPosteriorCovariance code t
    (∀ᵐ ω ∂dualSnrMeasure code, (A ω).PosDef) ∧
      Integrable (fun ω => log (A ω).det) (dualSnrMeasure code) ∧
      log (p2pLimit P N1 ((n : ℝ) / (k : ℝ)) / (1 + t * code.distortion 0)) ≤
        (∫ ω, log (A ω).det ∂dualSnrMeasure code) / (k : ℝ) := by
  intro A
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let a := sqrt (P + N1)
  let F (ω : StrongSnrSample code) :=
    (code.X ω.1 + code.Z 0 ω.1, sqrt t • code.S ω.1 + ω.2)
  let G := strongSnrObservation code t
  let raw : ((Fin k → ℝ) × (Fin n → ℝ)) → ((Fin n → ℝ) × (Fin k → ℝ)) :=
    fun p => (a • p.2, p.1)
  let scaled : ((Fin n → ℝ) × (Fin k → ℝ)) → ((Fin k → ℝ) × (Fin n → ℝ)) :=
    fun p => (p.2, a⁻¹ • p.1)
  have ha : a ≠ 0 := (sqrt_pos.mpr (add_pos hP hN1)).ne'
  have hRaw : F = raw ∘ G := by
    funext ω
    apply Prod.ext
    · funext j
      change code.X ω.1 j + code.Z 0 ω.1 j =
        a * ((code.X ω.1 j + code.Z 0 ω.1 j) / a)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha]
    · rfl
  have hScaled : G = scaled ∘ F := by
    funext ω
    apply Prod.ext
    · rfl
    · funext j
      change (code.X ω.1 j + code.Z 0 ω.1 j) / a =
        a⁻¹ * (code.X ω.1 j + code.Z 0 ω.1 j)
      rw [div_eq_mul_inv, mul_comm]
  have hGain (c : ℝ) : Measurable (fun z : Fin n → ℝ => c • z) := measurable_const_smul _
  have hR : Measurable raw := ((hGain a).comp measurable_snd).prodMk measurable_fst
  have hS : Measurable scaled := measurable_snd.prodMk ((hGain a⁻¹).comp measurable_fst)
  have hSigma : MeasurableSpace.comap F inferInstance = MeasurableSpace.comap G inferInstance := by
    apply le_antisymm
    · rw [hRaw, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hR.comap_le
    · rw [hScaled, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hS.comap_le
  have hN : 0 < noisePair N1 N2 0 := by simpa [noisePair] using hN1
  have h := code.receiverSourcePosterior_logDet_ge hk hn hP 0 hN ht
  dsimp only at h
  rw [show (MeasurableSpace.comap (fun ω : StrongSnrSample code =>
      (code.X ω.1 + code.Z 0 ω.1, sqrt t • code.S ω.1 + ω.2)) inferInstance) =
      MeasurableSpace.comap G inferInstance from hSigma] at h
  change (∀ᵐ ω ∂(code.prob.prod (awgnNoise k 1)), (strongSnrSourceCovariance code t ω).PosDef) ∧
    Integrable (fun ω => log (strongSnrSourceCovariance code t ω).det) (code.prob.prod (awgnNoise k 1)) ∧
    _ ≤ _ at h
  rcases h with ⟨hPos, hInt, hLower⟩
  let pull (ω : DualSnrSample code) : StrongSnrSample code := (ω.1, ω.2.1)
  have hPull : MeasurePreserving pull (dualSnrMeasure code) (code.prob.prod (awgnNoise k 1)) :=
    measurePreserving_fst.comp (measurePreserving_prodAssoc code.prob (awgnNoise k 1) (awgnNoise n 1)).symm
  refine ⟨hPull.quasiMeasurePreserving.ae hPos, hPull.integrable_comp_of_integrable hInt, ?_⟩
  change _ ≤ (∫ ω, log (strongSnrSourceCovariance code t (pull ω)).det ∂dualSnrMeasure code) / (k : ℝ)
  have hMeas : AEStronglyMeasurable (fun ω => log (strongSnrSourceCovariance code t ω).det)
      ((dualSnrMeasure code).map pull) := hPull.map_eq.symm ▸ hInt.aestronglyMeasurable
  rw [← integral_map hPull.measurable.aemeasurable hMeas, hPull.map_eq]
  exact hLower

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
