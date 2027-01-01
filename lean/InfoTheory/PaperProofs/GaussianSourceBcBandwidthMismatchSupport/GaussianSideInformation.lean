import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianVectorKernelLaw

/-! Gaussian information contraction for the actual source side observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianDhtAffineBridge

private theorem klDiv_map_toVec {A : Type*} [MeasurableSpace A] {n : ℕ}
    (P Q : Measure (A × (Fin n → ℝ))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map (Prod.map id (toVec n))) (Q.map (Prod.map id (toVec n))) = klDiv P Q := by
  let f := Prod.map (id : A → A) (toVec n)
  let g := Prod.map (id : A → A) (ofVec n)
  have hf : Measurable f := measurable_id.prodMap (measurable_toVec n)
  have hg : Measurable g := measurable_id.prodMap (measurable_ofVec n)
  have hinv : g ∘ f = id := by
    funext x
    exact Prod.ext rfl (ofVec_toVec n x.2)
  refine le_antisymm (klDiv_map_le P Q hf) ?_
  have h := klDiv_map_le (P.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hinv, Measure.map_id, Measure.map_id] at h

/-- The Gaussian entropy-power contraction written directly for finite
vectors with a passive observation. -/
theorem gaussianFinVectorInformation_contraction {A : Type} [MeasurableSpace A] {n : ℕ}
    (hn : 0 < n) {J : Measure (A × (Fin n → ℝ))} [IsProbabilityMeasure J]
    (hX : J.snd = awgnNoise n 1) (hFin : klDiv J (J.fst.prod (awgnNoise n 1)) ≠ ∞)
    {a : ℝ} (ha : a ^ 2 < 1) :
    let r := (klDiv J (J.fst.prod (awgnNoise n 1))).toReal / (n : ℝ)
    let K := (J.prod (awgnNoise n 1)).map
      (fun p => (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2))
    klDiv K (J.fst.prod (awgnNoise n 1)) ≤ ENNReal.ofReal (-(n : ℝ) / 2 * log (outVar a r)) := by
  intro r K
  let f := Prod.map (id : A → A) (toVec n)
  let L := J.map f
  let ν := awgnNoise n 1
  have hf : Measurable f := measurable_id.prodMap (measurable_toVec n)
  have hK : IsProbabilityMeasure K :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun p : (A × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2))).aemeasurable).mpr inferInstance
  letI := hK
  haveI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hLFst : L.fst = J.fst := by
    change (J.map f).map Prod.fst = J.map Prod.fst
    rw [Measure.map_map measurable_fst hf]
    rfl
  have hLSnd : L.snd = vecLaw n := by
    change (J.map f).map Prod.snd = _
    rw [Measure.map_map measurable_snd hf]
    change J.map (toVec n ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_toVec n) measurable_snd]
    change J.snd.map (toVec n) = _
    rw [hX, (toVec_awgnNoise_preserving n).map_eq]
  have hProd : (J.fst.prod ν).map f = L.fst.prod (vecLaw n) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_toVec n), Measure.map_id,
      (toVec_awgnNoise_preserving n).map_eq, hLFst]
  have hSource : klDiv L (L.fst.prod (vecLaw n)) = klDiv J (J.fst.prod ν) := by
    rw [← hProd]
    exact klDiv_map_toVec J _
  have hTarget : K.map f = pushLast (vecKernel (fun _ => corrKernel a) n) L := by
    rw [pushLast_vecKernel_corr_eq_map J a]
    change ((J.prod ν).map
      (fun p => (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2))).map f = _
    rw [Measure.map_map hf (by fun_prop)]
    rfl
  have hFinL : klDiv L (L.fst.prod (vecLaw n)) ≠ ∞ := by rwa [hSource]
  have h := gaussianVectorInformation_contraction hn hLSnd hFinL ha
  rw [hSource] at h
  rw [← klDiv_map_toVec K (J.fst.prod ν), hTarget, hProd]
  exact h

/-- The source-observation noise is independent of the source and the
canonical channel observation, even though both observations use one sample. -/
theorem dualSnrSourceNoise_independent_of_channel {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (s : ℝ) :
    let μ := dualSnrMeasure code
    IndepFun
      (fun ω : DualSnrSample code => ((dualSnrObservation (code := code) 0 s ω).2, code.S ω.1))
      (fun ω : DualSnrSample code => ω.2.1) μ := by
  intro μ
  let W := awgnNoise n 1
  let V := awgnNoise k 1
  let ρ := code.prob.prod W
  let e (ω : DualSnrSample code) := ((ω.1, ω.2.2), ω.2.1)
  have hSwap : MeasurePreserving Prod.swap (V.prod W) (W.prod V) :=
    Measure.measurePreserving_swap
  have hMP : MeasurePreserving e μ (ρ.prod V) :=
    (measurePreserving_prodAssoc code.prob W V).symm.comp
      ((MeasurePreserving.id code.prob).prod hSwap)
  let J (p : code.Ω × (Fin n → ℝ)) :=
    ((fun j => sqrt s * ((code.X p.1 j + code.Z 0 p.1 j) / sqrt (P + N1)) + p.2 j), code.S p.1)
  have hJ : Measurable J := by
    unfold J
    exact (measurable_pi_iff.mpr fun j =>
      ((((measurable_pi_apply j).comp (code.X_meas.comp measurable_fst)).add
        ((measurable_pi_apply j).comp ((code.Z_meas 0).comp measurable_fst))).div_const
        (sqrt (P + N1)) |>.const_mul (sqrt s)).add
          ((measurable_pi_apply j).comp measurable_snd)).prodMk (code.S_meas.comp measurable_fst)
  let F := J ∘ (Prod.fst : (code.Ω × (Fin n → ℝ)) × (Fin k → ℝ) → _)
  let U := (Prod.snd : (code.Ω × (Fin n → ℝ)) × (Fin k → ℝ) → _)
  have hF : Measurable F := hJ.comp measurable_fst
  have hU : Measurable U := measurable_snd
  have hIndep : IndepFun F U (ρ.prod V) :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp hJ measurable_id
  change IndepFun (F ∘ e) (U ∘ e) μ
  apply (indepFun_iff_map_prod_eq_prod_map_map (hF.comp hMP.measurable).aemeasurable
    (hU.comp hMP.measurable).aemeasurable).mpr
  change μ.map ((fun p => (F p, U p)) ∘ e) = (μ.map (F ∘ e)).prod (μ.map (U ∘ e))
  rw [← Measure.map_map (hF.prodMk hU) hMP.measurable,
    ← Measure.map_map hF hMP.measurable, ← Measure.map_map hU hMP.measurable, hMP.map_eq]
  exact hIndep.map_prod_eq_prod_map_map hF.aemeasurable hU.aemeasurable


/-- The canonical channel observation together with the original Gaussian source. -/
def dualSnrChannelSourceJoint {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (s : ℝ) :
    Measure ((Fin n → ℝ) × (Fin k → ℝ)) :=
  (dualSnrMeasure code).map
    (fun ω => ((dualSnrObservation (code := code) 0 s ω).2, code.S ω.1))

/-- The original observations, with the source observation scaled to have
unit marginal covariance. -/
def dualSnrChannelNormalizedSideJoint {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    Measure ((Fin n → ℝ) × (Fin k → ℝ)) :=
  (dualSnrMeasure code).map
    (fun ω => ((dualSnrObservation (code := code) t s ω).2,
      (sqrt (1 + t))⁻¹ • (dualSnrObservation (code := code) t s ω).1))

/-- The normalized source observation is an independent isotropic
Gaussian channel applied to the original source, with the channel
observation as passive side information. -/
theorem dualSnrChannelNormalizedSideJoint_eq_gaussianMehler {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    let a := sqrt t / sqrt (1 + t)
    let J := dualSnrChannelSourceJoint code s
    dualSnrChannelNormalizedSideJoint code t s =
      (J.prod (awgnNoise k 1)).map
        (fun p => (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2)) := by
  intro a J
  let ν := awgnNoise k 1
  let μ := dualSnrMeasure code
  let S (ω : DualSnrSample code) := ((dualSnrObservation (code := code) 0 s ω).2, code.S ω.1)
  let V (ω : DualSnrSample code) := ω.2.1
  let F (p : ((Fin n → ℝ) × (Fin k → ℝ)) × (Fin k → ℝ)) :=
    (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2)
  have hS : Measurable S := (measurable_snd.comp (dualSnrObservation_measurable code 0 s)).prodMk
    (code.S_meas.comp measurable_fst)
  have hV : MeasurePreserving V μ ν := measurePreserving_fst.comp (measurePreserving_snd (μ := code.prob))
  have hSmul (b : ℝ) : Measurable (fun z : Fin k → ℝ => b • z) := measurable_const_smul b
  have hF : Measurable F := (measurable_fst.comp measurable_fst).prodMk
    (((hSmul a).comp (measurable_snd.comp measurable_fst)).add
      ((hSmul (sqrt (1 - a ^ 2))).comp measurable_snd))
  have hMP : MeasurePreserving (fun ω => (S ω, V ω)) μ (J.prod ν) := by
    refine ⟨hS.prodMk hV.measurable, ?_⟩
    rw [(dualSnrSourceNoise_independent_of_channel code s).map_prod_eq_prod_map_map
      hS.aemeasurable hV.measurable.aemeasurable, hV.map_eq]
    rfl
  have hT : 0 < 1 + t := by positivity
  have hA : a ^ 2 = t / (1 + t) := by
    change (sqrt t / sqrt (1 + t)) ^ 2 = _
    rw [div_pow, sq_sqrt ht, sq_sqrt hT.le]
  have hb : sqrt (1 - a ^ 2) = (sqrt (1 + t))⁻¹ := by
    rw [hA, show 1 - t / (1 + t) = 1 / (1 + t) by field_simp [hT.ne'] <;> ring,
      one_div, sqrt_inv]
  have hRead (ω : DualSnrSample code) :
      F (S ω, V ω) = ((dualSnrObservation (code := code) t s ω).2,
        (sqrt (1 + t))⁻¹ • (dualSnrObservation (code := code) t s ω).1) := by
    apply Prod.ext
    · rfl
    · funext j
      simp only [F, S, V, Pi.smul_apply, Pi.add_apply, smul_eq_mul, dualSnrObservation, hb]
      change sqrt t / sqrt (1 + t) * code.S ω.1 j + (sqrt (1 + t))⁻¹ * ω.2.1 j =
        (sqrt (1 + t))⁻¹ * (sqrt t * code.S ω.1 j + ω.2.1 j)
      rw [div_eq_mul_inv]
      ring
  rw [← hMP.map_eq, Measure.map_map hF hMP.measurable]
  unfold dualSnrChannelNormalizedSideJoint
  exact congrArg (fun f => μ.map f) (funext hRead).symm

/-- Conditional entropy-power bound on the actual normalized source-side
observation as a function of the source information in the channel
observation. -/
theorem dualSnrNormalizedSideInformation_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (hFin : let J := dualSnrChannelSourceJoint code s
      klDiv J (J.fst.prod (awgnNoise k 1)) ≠ ∞) :
    let J := dualSnrChannelSourceJoint code s
    let L := dualSnrChannelNormalizedSideJoint code t s
    let r := (klDiv J (J.fst.prod (awgnNoise k 1))).toReal / (k : ℝ)
    klDiv L (J.fst.prod (awgnNoise k 1)) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * log ((1 + t) / (1 + t * exp (-2 * r)))) := by
  intro J L r
  let a := sqrt t / sqrt (1 + t)
  let S (ω : DualSnrSample code) := ((dualSnrObservation (code := code) 0 s ω).2, code.S ω.1)
  have hS : Measurable S := (measurable_snd.comp (dualSnrObservation_measurable code 0 s)).prodMk
    (code.S_meas.comp measurable_fst)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hMarginal : J.snd = awgnNoise k 1 := by
    change ((dualSnrMeasure code).map S).map Prod.snd = _
    rw [Measure.map_map measurable_snd hS]
    change (dualSnrMeasure code).map (code.S ∘ Prod.fst) = _
    rw [← Measure.map_map code.S_meas measurable_fst,
      (dualSnrMeasure_preserving_fst code).map_eq, code.S_law]
  have hPos : 0 < 1 + t := by positivity
  have hA : a ^ 2 = t / (1 + t) := by
    change (sqrt t / sqrt (1 + t)) ^ 2 = _
    rw [div_pow, sq_sqrt ht, sq_sqrt hPos.le]
  have ha : a ^ 2 < 1 := by rw [hA]; exact (div_lt_one hPos).mpr (by linarith)
  have h := gaussianFinVectorInformation_contraction hk hMarginal hFin ha
  have hLaw := dualSnrChannelNormalizedSideJoint_eq_gaussianMehler code ht s
  change klDiv ((J.prod (awgnNoise k 1)).map
    (fun p => (p.1.1, a • p.1.2 + sqrt (1 - a ^ 2) • p.2))) _ ≤
      ENNReal.ofReal (-(k : ℝ) / 2 * log (outVar a r)) at h
  rw [← hLaw] at h
  have hRatio : outVar a r = (1 + t * exp (-2 * r)) / (1 + t) := by
    unfold outVar
    rw [hA]
    field_simp [hPos.ne'] <;> ring
  rw [hRatio] at h
  have hDen : 0 < 1 + t * exp (-2 * r) := by positivity
  have hLog : -(k : ℝ) / 2 * log ((1 + t * exp (-2 * r)) / (1 + t)) =
      (k : ℝ) / 2 * log ((1 + t) / (1 + t * exp (-2 * r))) := by
    rw [log_div hDen.ne' hPos.ne', log_div hPos.ne' hDen.ne']
    ring
  simpa only [hLog] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
