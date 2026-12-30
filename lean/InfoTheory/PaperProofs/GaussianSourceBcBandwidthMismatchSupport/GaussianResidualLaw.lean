import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.EntropyCalculus

/-! Gaussian rotation on the actual broadcast code and its auxiliary observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem measurePreserving_groupDataAndNoises {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (σ : Measure C) (τ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite σ] [SFinite τ] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
      ((μ.prod ν).prod (σ.prod τ)) ((μ.prod σ).prod (τ.prod ν)) := by
  have hAssoc := measurePreserving_prodAssoc μ ν (σ.prod τ)
  have hSwap := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := ν) (ν := σ.prod τ))
  have hInner := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc σ τ ν)
  have hOuter := (measurePreserving_prodAssoc μ σ (τ.prod ν)).symm
  exact hOuter.comp (hInner.comp (hSwap.comp hAssoc))

/-- The normalized strong-user receiver noise. -/
private def strongStandardNoise {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (ω : code.Ω) : Fin n → ℝ :=
  (Real.sqrt N1)⁻¹ • code.Z 0 ω

private theorem strongStandardNoise_preserving {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hN1 : 0 < N1) :
    MeasurePreserving (strongStandardNoise code) code.prob (awgnNoise n 1) := by
  have hZ : MeasurePreserving (code.Z 0) code.prob (awgnNoise n N1) :=
    ⟨code.Z_meas 0, by simpa [noisePair] using code.Z_law 0⟩
  have hVariance : ((Real.sqrt N1)⁻¹) ^ 2 * N1 = 1 := by
    rw [inv_pow, Real.sq_sqrt hN1.le, inv_mul_cancel₀ hN1.ne']
  have hScale : MeasurePreserving (fun z : Fin n → ℝ => (Real.sqrt N1)⁻¹ • z)
      (awgnNoise n N1) (awgnNoise n 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [GaussianIcWeakGainSumrate.noise_scale _ hN1.le, hVariance]
  exact hScale.comp hZ

private theorem dualSnrStrongOutput_eq_signal_add_noise {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    (ω : DualSnrSample code) (j : Fin n) :
    dualSnrStrongOutput ω j = code.X ω.1 j / Real.sqrt (P + N1) +
      Real.sqrt (1 - cParam P N1) * strongStandardNoise code ω.1 j := by
  have hc : 1 - cParam P N1 = N1 / (P + N1) := by
    unfold cParam
    field_simp [ne_of_gt (add_pos hP hN1)] <;> ring
  rw [hc, Real.sqrt_div hN1.le]
  simp only [dualSnrStrongOutput, strongStandardNoise, Pi.smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hN1).ne', (Real.sqrt_pos.mpr (add_pos hP hN1)).ne'] <;> ring

/-- The observation and orthogonal residual noise coordinates. -/
def dualSnrRotatedNoise {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (a : ℝ) (ω : DualSnrSample code) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => (ω.2.2 i + a * strongStandardNoise code ω.1 i) / Real.sqrt (1 + a ^ 2),
   fun i => (strongStandardNoise code ω.1 i - a * ω.2.2 i) / Real.sqrt (1 + a ^ 2))

/-- The source, encoder output, source-side noise, and the two rotated channel
noises have a product law. The source and encoder output retain their joint law. -/
theorem dualSnrRotatedNoise_jointLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hN1 : 0 < N1) (a : ℝ) :
    let joint := Measure.map (fun ω => (code.S ω, code.X ω)) code.prob
    MeasurePreserving (fun ω : DualSnrSample code =>
      (((code.S ω.1, code.X ω.1), ω.2.1), dualSnrRotatedNoise code a ω))
      (dualSnrMeasure code)
      ((joint.prod (awgnNoise k 1)).prod ((awgnNoise n 1).prod (awgnNoise n 1))) := by
  let SX (ω : code.Ω) := (code.S ω, code.X ω)
  let joint := Measure.map SX code.prob
  have hSX : Measurable SX := code.S_meas.prodMk code.X_meas
  letI : IsProbabilityMeasure joint :=
    (Measure.isProbabilityMeasure_map_iff hSX.aemeasurable).mpr inferInstance
  have hNoise := strongStandardNoise_preserving code hN1
  have hIndep : IndepFun SX (strongStandardNoise code) code.prob :=
    (code.indep_Z 0).comp measurable_id (by fun_prop)
  have hCodeNoise : MeasurePreserving (fun ω => (SX ω, strongStandardNoise code ω))
      code.prob (joint.prod (awgnNoise n 1)) := by
    refine ⟨hSX.prodMk hNoise.measurable, ?_⟩
    rw [hIndep.map_prod_eq_prod_map_map hSX.aemeasurable hNoise.measurable.aemeasurable,
      hNoise.map_eq]
  have hInput := hCodeNoise.prod (MeasurePreserving.id ((awgnNoise k 1).prod (awgnNoise n 1)))
  have hPermute := measurePreserving_groupDataAndNoises joint (awgnNoise n 1)
    (awgnNoise k 1) (awgnNoise n 1)
  have hRotate := (MeasurePreserving.id (joint.prod (awgnNoise k 1))).prod
    (gaussian_observation_noise_split (n := n) a)
  exact hRotate.comp (hPermute.comp hInput)

private theorem indepFun_of_measurePreserving {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : A → B} {g : B → C} {h : B → D} (hf : MeasurePreserving f μ ν)
    (hg : Measurable g) (hh : Measurable h) (hindep : IndepFun g h ν) :
    IndepFun (g ∘ f) (h ∘ f) μ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (hg.comp hf.measurable).aemeasurable (hh.comp hf.measurable).aemeasurable).mpr ?_
  change Measure.map ((fun b => (g b, h b)) ∘ f) μ = _
  rw [← Measure.map_map (hg.prodMk hh) hf.measurable,
    ← Measure.map_map hg hf.measurable, ← Measure.map_map hh hf.measurable, hf.map_eq]
  exact hindep.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable

/-- The orthogonal channel residual is standard Gaussian and is independent of
the source, channel input, and the two actual observations used in Theorem 1(b). -/
theorem dualSnrResidual_independent {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1) (t s : ℝ) :
    let a := Real.sqrt s * Real.sqrt (1 - cParam P N1)
    let R (ω : DualSnrSample code) := (dualSnrRotatedNoise code a ω).2
    MeasurePreserving R (dualSnrMeasure code) (awgnNoise n 1) ∧
    IndepFun R (fun ω : DualSnrSample code =>
      ((code.S ω.1, code.X ω.1), dualSnrObservation (code := code) t s ω)) (dualSnrMeasure code) := by
  intro a R
  let joint := Measure.map (fun ω => (code.S ω, code.X ω)) code.prob
  let dataLaw := (joint.prod (awgnNoise k 1)).prod (awgnNoise n 1)
  let ν := awgnNoise n 1
  have hRotated := dualSnrRotatedNoise_jointLaw code hN1 a
  have hAssoc := (measurePreserving_prodAssoc (joint.prod (awgnNoise k 1)) ν ν).symm
  let sample (ω : DualSnrSample code) :=
    ((((code.S ω.1, code.X ω.1), ω.2.1), (dualSnrRotatedNoise code a ω).1), R ω)
  have hCoupling : MeasurePreserving sample (dualSnrMeasure code) (dataLaw.prod ν) :=
    hAssoc.comp hRotated
  let observe (p : (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin k → ℝ)) × (Fin n → ℝ)) :=
    (p.1.1, (fun i => Real.sqrt t * p.1.1.1 i + p.1.2 i,
      fun j => Real.sqrt s * (p.1.1.2 j / Real.sqrt (P + N1)) + Real.sqrt (1 + a ^ 2) * p.2 j))
  have hObserve : Measurable observe := by unfold observe; fun_prop
  letI : IsProbabilityMeasure dataLaw := by
    dsimp only [dataLaw, joint]
    letI : IsProbabilityMeasure (Measure.map (fun ω => (code.S ω, code.X ω)) code.prob) :=
      (Measure.isProbabilityMeasure_map_iff (code.S_meas.prodMk code.X_meas).aemeasurable).mpr inferInstance
    infer_instance
  have hLast : MeasurePreserving Prod.snd (dataLaw.prod ν) ν := measurePreserving_snd
  have hLaw : MeasurePreserving R (dualSnrMeasure code) ν := hLast.comp hCoupling
  refine ⟨hLaw, ?_⟩
  have hIndep := (indepFun_prod (μ := dataLaw) (ν := ν) hObserve measurable_id).symm
  have hPull := indepFun_of_measurePreserving hCoupling measurable_snd
    (hObserve.comp measurable_fst) hIndep
  have hObserveEq : (fun ω : DualSnrSample code =>
      ((code.S ω.1, code.X ω.1), dualSnrObservation (code := code) t s ω)) =
      (observe ∘ Prod.fst) ∘ sample := by
    funext ω
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext j
        have hScale : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        change Real.sqrt s * dualSnrStrongOutput ω j + ω.2.2 j =
          Real.sqrt s * (code.X ω.1 j / Real.sqrt (P + N1)) + Real.sqrt (1 + a ^ 2) *
            ((ω.2.2 j + a * strongStandardNoise code ω.1 j) / Real.sqrt (1 + a ^ 2))
        rw [mul_div_cancel₀ _ hScale, dualSnrStrongOutput_eq_signal_add_noise code hP hN1]
        dsimp only [a]
        ring
  rw [hObserveEq]
  exact hPull

/-- The strong output is the sum of a scaled encoder input, an observable shift,
and the orthogonal residual. -/
theorem dualSnrStrongOutput_affine_residual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN1 : 0 < N1)
    (t s : ℝ) (hs : 0 ≤ s) (ω : DualSnrSample code) (j : Fin n) :
    let c := cParam P N1
    let a := Real.sqrt s * Real.sqrt (1 - c)
    let d := 1 + s * (1 - c)
    dualSnrStrongOutput ω j =
      (code.X ω.1 j / Real.sqrt (P + N1) +
        Real.sqrt s * (1 - c) * (dualSnrObservation (code := code) t s ω).2 j) / d +
      (Real.sqrt (1 - c) / Real.sqrt d) * (dualSnrRotatedNoise code a ω).2 j := by
  intro c a d
  have hc : c ≤ 1 := (cParam_lt_one hP hN1).le
  have hASq : a ^ 2 = s * (1 - c) := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (sub_nonneg.mpr hc)]
  have hd : 0 < d := by
    dsimp only [d]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs (sub_nonneg.mpr hc))
  have hG := dualSnrStrongOutput_eq_signal_add_noise code hP hN1 ω j
  have hScalar := gaussian_auxiliary_residual_identity
    (x := code.X ω.1 j / Real.sqrt (P + N1)) (u := strongStandardNoise code ω.1 j)
    (w := ω.2.2 j) hs hc
  change _ = _ + Real.sqrt (1 - c) *
    ((strongStandardNoise code ω.1 j - a * ω.2.2 j) / (1 + a ^ 2)) at hScalar
  rw [← hG] at hScalar
  change _ = _ + (Real.sqrt (1 - c) / Real.sqrt d) *
    ((strongStandardNoise code ω.1 j - a * ω.2.2 j) / Real.sqrt (1 + a ^ 2))
  rw [hASq] at hScalar ⊢
  have hScale : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hEqual (u : ℝ) : Real.sqrt (1 - c) / Real.sqrt d * (u / Real.sqrt d) =
      Real.sqrt (1 - c) * (u / d) := by
    calc
      _ = Real.sqrt (1 - c) * u / (Real.sqrt d) ^ 2 := by field_simp [hScale] <;> ring
      _ = _ := by rw [Real.sq_sqrt hd.le]; ring
  rw [hEqual]
  exact hScalar

/-- The source-side Gaussian regression residual when the channel-side SNR is zero. -/
def dualSnrSourceResidual {P N1 N2 : ℝ} {k n : ℕ} {code : JsccCode 2 P (noisePair N1 N2) k n}
    (t : ℝ) (ω : DualSnrSample code) : Fin k → ℝ :=
  fun i => (code.S ω.1 i - Real.sqrt t * ω.2.1 i) / Real.sqrt (1 + t)

/-- At channel SNR zero, the standardized source residual is independent of the
observations `T_t` and the channel noise. -/
theorem dualSnrSourceResidual_independent {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (dualSnrSourceResidual (code := code) t) (dualSnrMeasure code) (awgnNoise k 1) ∧
    IndepFun (dualSnrSourceResidual (code := code) t) (dualSnrObservation (code := code) t 0)
      (dualSnrMeasure code) := by
  let ν := awgnNoise k 1
  let τ := awgnNoise n 1
  have hSource : MeasurePreserving code.S code.prob ν := ⟨code.S_meas, code.S_law⟩
  have hSamples := hSource.prod (MeasurePreserving.id (ν.prod τ))
  have hAssoc := (measurePreserving_prodAssoc ν ν τ).symm
  have hSwap := (Measure.measurePreserving_swap (μ := ν) (ν := ν)).prod (MeasurePreserving.id τ)
  have hRotate := (gaussian_observation_noise_split (n := k) (Real.sqrt t)).prod
    (MeasurePreserving.id τ)
  let rotateSample (ω : DualSnrSample code) : (Fin k → ℝ) × ((Fin k → ℝ) × (Fin n → ℝ)) :=
    (fun i => (code.S ω.1 i - Real.sqrt t * ω.2.1 i) / Real.sqrt (1 + (Real.sqrt t) ^ 2),
     (fun i => (ω.2.1 i + Real.sqrt t * code.S ω.1 i) / Real.sqrt (1 + (Real.sqrt t) ^ 2), ω.2.2))
  have hLaws : MeasurePreserving rotateSample (dualSnrMeasure code) (ν.prod (ν.prod τ)) :=
    (measurePreserving_prodAssoc ν ν τ).comp
      (hSwap.comp (hRotate.comp (hSwap.comp (hAssoc.comp hSamples))))
  let formObs (p : (Fin k → ℝ) × (Fin n → ℝ)) :=
    (fun i => Real.sqrt (1 + t) * p.1 i, p.2)
  have hFormObs : Measurable formObs := by unfold formObs; fun_prop
  have hIndep := indepFun_prod (μ := ν) (ν := ν.prod τ) measurable_id hFormObs
  have hPull := indepFun_of_measurePreserving hLaws measurable_fst (hFormObs.comp measurable_snd) hIndep
  have hFirst : MeasurePreserving Prod.fst (ν.prod (ν.prod τ)) ν := measurePreserving_fst
  have hResidual : dualSnrSourceResidual (code := code) t = Prod.fst ∘ rotateSample := by
    funext ω i
    simp only [dualSnrSourceResidual, Function.comp_apply, rotateSample, Real.sq_sqrt ht]
  constructor
  · rw [hResidual]
    exact hFirst.comp hLaws
  · rw [hResidual]
    convert hPull using 1
    funext ω
    apply Prod.ext
    · funext i
      have hScale := (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t)).ne'
      change Real.sqrt t * code.S ω.1 i + ω.2.1 i = Real.sqrt (1 + t) *
        ((ω.2.1 i + Real.sqrt t * code.S ω.1 i) / Real.sqrt (1 + (Real.sqrt t) ^ 2))
      rw [Real.sq_sqrt ht, mul_div_cancel₀ _ hScale, add_comm]
    · funext j
      simp [dualSnrObservation, formObs, rotateSample]

/-- The source posterior at channel SNR zero has covariance `(1+t)⁻¹ I_k`. -/
theorem dualSnrSourceCovariance_zero {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂dualSnrMeasure code, dualSnrSourceCovariance code t 0 ω =
      (1 + t)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  let μ := dualSnrMeasure code
  let H := dualSnrSigma code t 0
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let R := dualSnrSourceResidual (code := code) t
  let U (i : Fin k) (ω : DualSnrSample code) := code.S ω.1 i
  let T (i : Fin k) (ω : DualSnrSample code) := (dualSnrObservation (code := code) t 0 ω).1 i
  let β := (Real.sqrt (1 + t))⁻¹
  let f (i : Fin k) (ω : DualSnrSample code) := U i ω - β * R ω i
  have hH := dualSnrSigma_le code t 0
  have hObs := dualSnrObservation_measurable code t 0
  obtain ⟨hLaw, hIndep⟩ := dualSnrSourceResidual_independent code ht
  have hU (i : Fin k) : MemLp (U i) 2 μ :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving
      (dualSnrMeasure_preserving_fst code)
  have hR (i : Fin k) : Integrable (fun ω => R ω i) μ :=
    hLaw.integrable_comp_of_integrable (integrable_eval (μ := fun _ : Fin k => gaussianReal 0 1)
      ((memLp_id_gaussianReal 2).integrable (by norm_num)))
  have hd : 0 < 1 + t := by positivity
  have hScale : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hDiv (x : ℝ) : β * (x / Real.sqrt (1 + t)) = x / (1 + t) := by
    dsimp only [β]
    calc
      _ = x / (Real.sqrt (1 + t)) ^ 2 := by field_simp [hScale] <;> ring
      _ = _ := by rw [Real.sq_sqrt hd.le]
  have hfMeas (i : Fin k) : StronglyMeasurable[H] (f i) := by
    have hfEq : f i = fun ω => Real.sqrt t / (1 + t) * T i ω := by
      funext ω
      change U i ω - β * ((U i ω - Real.sqrt t * ω.2.1 i) / Real.sqrt (1 + t)) =
        Real.sqrt t / (1 + t) * (Real.sqrt t * U i ω + ω.2.1 i)
      rw [hDiv]
      calc
        _ = ((1 + t) * U i ω - (U i ω - Real.sqrt t * ω.2.1 i)) / (1 + t) := by
          field_simp [hd.ne'] <;> ring
        _ = (Real.sqrt t * (Real.sqrt t * U i ω + ω.2.1 i)) / (1 + t) := by
          congr 1
          linear_combination -(U i ω) * Real.sq_sqrt ht
        _ = _ := by ring
    have hObsH : @Measurable (DualSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
        H inferInstance (dualSnrObservation (code := code) t 0) := Measurable.of_comap_le le_rfl
    rw [hfEq]
    exact stronglyMeasurable_const.mul
      (((measurable_pi_apply i).comp (measurable_fst.comp hObsH)).stronglyMeasurable)
  have hCenter (i : Fin k) : (U i - μ[U i | H]) =ᵐ[μ] β • (fun ω => R ω i) := by
    have hfInt : Integrable (f i) μ := ((hU i).integrable (by norm_num)).sub ((hR i).const_mul β)
    have hSum : β • (fun ω => R ω i) + f i = U i := by
      funext ω
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hShift := conditionalCenter_add_of_measurable hH ((hR i).smul β) hfInt (hfMeas i)
    rw [hSum] at hShift
    have hZero := (conditional_awgnNoise_moments hLaw hObs hIndep zero_le_one i i).1
    filter_upwards [hShift, condExp_smul (μ := μ) β (fun ω => R ω i) H, hZero] with ω hω hβ hRω
    rw [hω]
    change (β • (fun ω => R ω i)) ω - μ[β • (fun ω => R ω i) | H] ω = _
    change μ[fun ω => R ω i | H] ω = 0 at hRω
    rw [hβ]
    simp only [Pi.smul_apply, hRω, smul_zero, sub_zero]
  have hβSq : β ^ 2 = (1 + t)⁻¹ := by
    dsimp only [β]
    rw [inv_pow, Real.sq_sqrt hd.le]
  have hCoord (i j : Fin k) : ∀ᵐ ω ∂μ, dualSnrSourceCovariance code t 0 ω i j =
      ((1 + t)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) i j := by
    have hProduct : (U i - μ[U i | H]) * (U j - μ[U j | H]) =ᵐ[μ]
        β ^ 2 • (fun ω => R ω i * R ω j) := by
      filter_upwards [hCenter i, hCenter j] with ω hi hj
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hi hj ⊢
      rw [hi, hj]
      ring
    have hCovariance := (condExp_centered_mul hH (hU i) (hU j)).symm.trans
      ((condExp_congr_ae hProduct).trans (condExp_smul (μ := μ) (β ^ 2) (fun ω => R ω i * R ω j) H))
    have hSecond := (conditional_awgnNoise_moments hLaw hObs hIndep zero_le_one i j).2
    filter_upwards [hCovariance, hSecond] with ω hCov hMoment
    change (μ[U i * U j | H] - μ[U i | H] * μ[U j | H]) ω = _
    rw [hCov]
    change μ[fun ω => R ω i * R ω j | H] ω = (if i = j then 1 else 0) at hMoment
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, hβSq]
    rw [hMoment]
    simp [Matrix.one_apply]
  have hAll : ∀ᵐ ω ∂μ, ∀ i j, dualSnrSourceCovariance code t 0 ω i j =
      ((1 + t)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hCoord i j
  exact hAll.mono fun _ hω => Matrix.ext hω

/-- The normalized source MMSE at channel SNR zero is `(1+t)⁻¹`. -/
theorem dualSnrSourceMmse_zero {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (dualSnrSourceCovariance code t 0 ω).trace ∂(dualSnrMeasure code)) / (k : ℝ) =
      (1 + t)⁻¹ := by
  have hTrace : (fun ω => (dualSnrSourceCovariance code t 0 ω).trace) =ᵐ[dualSnrMeasure code]
      fun _ => (1 + t)⁻¹ * (k : ℝ) := by
    filter_upwards [dualSnrSourceCovariance_zero code ht] with ω hω
    rw [hω]
    simp [Matrix.trace_smul, smul_eq_mul]
  rw [integral_congr_ae hTrace]
  simp [Nat.cast_ne_zero.mpr hk.ne']

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
