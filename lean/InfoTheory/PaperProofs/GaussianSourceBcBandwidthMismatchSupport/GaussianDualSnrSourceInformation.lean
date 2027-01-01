import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrLaw

/-! An information budget on the actual dual-SNR source and observation law. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn noise_second push_integral)

/-- The actual joint law of the source and its pair of auxiliary observations. -/
def dualSnrSourceObservationLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    Measure ((Fin k → ℝ) × ((Fin k → ℝ) × (Fin n → ℝ))) :=
  (dualSnrMeasure code).map (fun ω => (code.S ω.1, dualSnrObservation (code := code) t s ω))

/-- The source marginal and the elementary energy-based information budget
for the actual dual-SNR observations. -/
theorem dualSnrSourceObservationLaw_information_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let b := (n : ℝ) / (k : ℝ)
    let J := dualSnrSourceObservationLaw code t s
    let d := dFn b (cParam P N1) s / (1 + t)
    J.fst = awgnNoise k 1 ∧ klDiv J ((awgnNoise k 1).prod J.snd) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 / d)) := by
  intro b
  let c := cParam P N1
  let N := 1 + s * (1 - c)
  let α := sqrt s / sqrt (P + N1)
  let X (ω : code.Ω) := (code.S ω, code.X ω)
  let μ := code.prob.map X
  let u (p : (Fin k → ℝ) × (Fin n → ℝ)) := sqrt t • p.1
  let v (p : (Fin k → ℝ) × (Fin n → ℝ)) := α • p.2
  have hu : Measurable u := (measurable_const_smul (sqrt t)).comp measurable_fst
  have hv : Measurable v := (measurable_const_smul α).comp measurable_snd
  let K := gaussianShiftKernel u hu 1 ×ₖ gaussianShiftKernel v hv N
  let J := μ ⊗ₘ K
  let χ := dualSnrMeasure code
  let F (ω : DualSnrSample code) := (X ω.1, dualSnrObservation (code := code) t s ω)
  let g (x : ((Fin k → ℝ) × (Fin n → ℝ)) × ((Fin k → ℝ) × (Fin n → ℝ))) := (x.1.1, x.2)
  let L := J.map g
  have hX : Measurable X := code.S_meas.prodMk code.X_meas
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hF : MeasurePreserving F χ J :=
    ⟨(hX.comp measurable_fst).prodMk (dualSnrObservation_measurable code t s),
      dualSnrObservation_jointLaw_eq_productChannel code hP hN1 t hs⟩
  have hG : MeasurePreserving g J L := ⟨hg, rfl⟩
  have hMap : MeasurePreserving (g ∘ F) χ L := hG.comp hF
  have hActual : dualSnrSourceObservationLaw code t s = L := hMap.map_eq
  have hSource : μ.map Prod.fst = awgnNoise k 1 := by
    change (code.prob.map X).map Prod.fst = _
    rw [Measure.map_map measurable_fst hX]
    exact code.S_law
  have hLsource : L.map Prod.fst = awgnNoise k 1 := by
    change (J.map g).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg]
    change J.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst]
    change J.fst.map Prod.fst = _
    rw [show J.fst = μ from Measure.fst_compProd μ K, hSource]
  have huNorm : Measurable (fun p => sqn (u p)) := measurable_sqn.comp hu
  have hvNorm : Measurable (fun p => sqn (v p)) := measurable_sqn.comp hv
  have huInt : Integrable (fun p => sqn (u p)) μ := by
    change Integrable (fun p => sqn (u p)) (code.prob.map X)
    rw [integrable_map_measure huNorm.aestronglyMeasurable hX.aemeasurable]
    change Integrable (fun ω => vecNormSq (sqrt t • code.S ω)) code.prob
    simp_rw [vecNormSq_smul]
    exact code.S_sq_int.const_mul _
  have hvInt : Integrable (fun p => sqn (v p)) μ := by
    change Integrable (fun p => sqn (v p)) (code.prob.map X)
    rw [integrable_map_measure hvNorm.aestronglyMeasurable hX.aemeasurable]
    change Integrable (fun ω => vecNormSq (α • code.X ω)) code.prob
    simp_rw [vecNormSq_smul]
    exact code.X_sq_int.const_mul _
  have huValue : (∫ p, sqn (u p) ∂μ) = (k : ℝ) * t := by
    change (∫ p, sqn (u p) ∂code.prob.map X) = _
    rw [integral_map hX.aemeasurable huNorm.aestronglyMeasurable]
    change (∫ ω, vecNormSq (sqrt t • code.S ω) ∂code.prob) = _
    simp_rw [vecNormSq_smul]
    rw [integral_const_mul, sq_sqrt ht]
    have hS := push_integral code.S_meas code.S_law measurable_sqn
    change (∫ ω, vecNormSq (code.S ω) ∂code.prob) = ∫ x, sqn x ∂awgnNoise k 1 at hS
    rw [hS, noise_second zero_le_one, mul_one, mul_comm]
  have hvBound : (∫ p, sqn (v p) ∂μ) ≤ (n : ℝ) * (s * c) := by
    change (∫ p, sqn (v p) ∂code.prob.map X) ≤ _
    rw [integral_map hX.aemeasurable hvNorm.aestronglyMeasurable]
    change (∫ ω, vecNormSq (α • code.X ω) ∂code.prob) ≤ _
    simp_rw [vecNormSq_smul]
    rw [integral_const_mul]
    have hPower := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp code.power_le
    refine (mul_le_mul_of_nonneg_left hPower (sq_nonneg _)).trans_eq ?_
    dsimp only [α, c, cParam]
    rw [div_pow, sq_sqrt hs, sq_sqrt (add_pos hP hN1).le]
    ring
  have hc := cParam_lt_one hP hN1
  have hN : 0 < N := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (sub_nonneg.mpr hc.le))
  have ht₁ : 0 < 1 + t := by positivity
  have hs₁ : 0 < 1 + s := by positivity
  have hInfo := gaussianProductObservation_information_le μ hu hv
    zero_lt_one hN ht₁ hs₁ huInt hvInt
    (by rw [huValue]; ring_nf <;> exact le_rfl) (by dsimp only [N]; nlinarith only [hvBound])
  have hQ : (μ.prod J.snd).map g = (awgnNoise k 1).prod L.snd := by
    have hOut : L.snd = J.snd := by
      change (J.map g).map Prod.snd = J.map Prod.snd
      rw [Measure.map_map measurable_snd hg]
      rfl
    rw [hOut]
    exact ((⟨measurable_fst, hSource⟩ : MeasurePreserving Prod.fst μ (awgnNoise k 1)).prod
      (MeasurePreserving.id J.snd)).map_eq
  have hDp := klDiv_map_le J (μ.prod J.snd) hg
  rw [hQ] at hDp
  let d := dFn b c s / (1 + t)
  have hd : 0 < d := div_pos (dFn_pos hc hs) ht₁
  have hLog : (k : ℝ) / 2 * log (1 / d) =
      (k : ℝ) / 2 * log ((1 + t) / 1) + (n : ℝ) / 2 * log ((1 + s) / N) := by
    have hμ : 0 < muFn c s := muFn_pos hc hs
    have hDpos : 0 < dFn b c s := dFn_pos hc hs
    rw [log_div one_ne_zero hd.ne']
    unfold d
    rw [log_div hDpos.ne' ht₁.ne']
    unfold dFn
    rw [log_rpow hμ, log_one, div_one]
    change _ = (k : ℝ) / 2 * log (1 + t) + (n : ℝ) / 2 * log (muFn c s)
    dsimp only [b]
    field_simp [Nat.cast_ne_zero.mpr hk.ne'] <;> ring
  have hLInfo : klDiv L ((awgnNoise k 1).prod (L.map Prod.snd)) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 / d)) := by
    rw [hLog]
    exact hDp.trans hInfo

  rw [hActual]
  exact ⟨hLsource, hLInfo⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
