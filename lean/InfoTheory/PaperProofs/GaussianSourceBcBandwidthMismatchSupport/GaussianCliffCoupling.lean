import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExpansionConverse
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianStrongDecoderCap

/-! Add each weak receiver's fresh Gaussian noise to a fixed strong-user code sequence. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The weak output is obtained by adding a fresh Gaussian block of the
specified variance to the same channel input. The strong sample and its
observation are pulled back along the first projection. -/
def JsccCode.withFreshWeakReceiver {P N1 : ℝ} {k n : ℕ}
    (code : JsccCode 1 P (fun _ => N1) k n) (N2 : ℝ) :
    JsccCode 2 P (noisePair N1 N2) k n := by
  let ν := awgnNoise n N2
  let μ := code.prob.prod ν
  let Z (j : Fin 2) (z : code.Ω × (Fin n → ℝ)) := if j = 0 then code.Z 0 z.1 else z.2
  have hPres : MeasurePreserving (Prod.fst : code.Ω × (Fin n → ℝ) → code.Ω) μ code.prob :=
    measurePreserving_fst
  have hZ (j : Fin 2) : Measurable (Z j) := by
    by_cases h : j = 0
    · simp only [Z, if_pos h]
      exact (code.Z_meas 0).comp measurable_fst
    · simpa only [Z, if_neg h] using (measurable_snd :
        Measurable (Prod.snd : code.Ω × (Fin n → ℝ) → Fin n → ℝ))
  refine {
    Ω := code.Ω × (Fin n → ℝ)
    prob := μ
    S := code.S ∘ Prod.fst
    X := code.X ∘ Prod.fst
    Z := Z
    g := fun _ _ => 0
    S_meas := code.S_meas.comp measurable_fst
    X_meas := code.X_meas.comp measurable_fst
    Z_meas := hZ
    g_meas := fun _ => measurable_const
    S_law := (⟨code.S_meas, code.S_law⟩ : MeasurePreserving code.S code.prob (awgnNoise k 1)).comp
      hPres |>.map_eq
    Z_law := ?_
    S_sq_int := hPres.integrable_comp_of_integrable code.S_sq_int
    X_sq_int := hPres.integrable_comp_of_integrable code.X_sq_int
    power_le := ?_
    dist_sq_int := ?_
    indep_Z := ?_ }
  · intro j
    fin_cases j
    · exact ((⟨code.Z_meas 0, code.Z_law 0⟩ :
          MeasurePreserving (code.Z 0) code.prob (awgnNoise n N1)).comp hPres).map_eq
    · exact (measurePreserving_snd :
        MeasurePreserving (Prod.snd : code.Ω × (Fin n → ℝ) → Fin n → ℝ) μ ν).map_eq
  · have hMeas : AEStronglyMeasurable (fun ω => vecNormSq (code.X ω)) (μ.map Prod.fst) :=
      (measurable_vecNormSq.comp code.X_meas).aestronglyMeasurable
    have hPower := integral_map hPres.measurable.aemeasurable hMeas
    rw [hPres.map_eq] at hPower
    change (∫ z, vecNormSq (code.X z.1) ∂μ) / (n : ℝ) ≤ P
    rw [← hPower]
    exact code.power_le
  · intro j
    simp only [sub_zero]
    exact hPres.integrable_comp_of_integrable code.S_sq_int
  · intro j
    let SX (ω : code.Ω) := (code.S ω, code.X ω)
    have hSX : Measurable SX := code.S_meas.prodMk code.X_meas
    fin_cases j
    · change IndepFun (SX ∘ Prod.fst) (code.Z 0 ∘ Prod.fst) μ
      rw [indepFun_iff_map_prod_eq_prod_map_map (hSX.comp measurable_fst).aemeasurable
        ((code.Z_meas 0).comp measurable_fst).aemeasurable]
      change μ.map ((fun ω => (SX ω, code.Z 0 ω)) ∘ Prod.fst) =
        (μ.map (SX ∘ Prod.fst)).prod (μ.map (code.Z 0 ∘ Prod.fst))
      rw [← Measure.map_map (hSX.prodMk (code.Z_meas 0)) measurable_fst,
        ← Measure.map_map hSX measurable_fst, ← Measure.map_map (code.Z_meas 0) measurable_fst,
        hPres.map_eq]
      exact (code.indep_Z 0).map_prod_eq_prod_map_map hSX.aemeasurable (code.Z_meas 0).aemeasurable
    · exact indepFun_prod (X := SX) (Y := id) hSX measurable_id

theorem JsccCode.withFreshWeakReceiver_strongMmse {P N1 : ℝ} {k n : ℕ}
    (code : JsccCode 1 P (fun _ => N1) k n) (N2 : ℝ) :
    (code.withFreshWeakReceiver N2).receiverMmse 0 = code.receiverMmse 0 := by
  let ν := awgnNoise n N2
  let H := MeasurableSpace.comap (code.receiverOutput 0) inferInstance
  let H' := H.comap (Prod.fst : code.Ω × (Fin n → ℝ) → code.Ω)
  letI : MeasurableSpace code.Ω := code.mΩ
  letI : MeasurableSpace (code.Ω × (Fin n → ℝ)) := @Prod.instMeasurableSpace code.Ω (Fin n → ℝ) code.mΩ inferInstance
  let A := conditionalCrossCovariance code.prob H code.S code.S
  let hPres : MeasurePreserving (Prod.fst : code.Ω × (Fin n → ℝ) → code.Ω)
      (code.prob.prod ν) code.prob := measurePreserving_fst
  have hS (i : Fin k) : MemLp (fun ω => code.S ω i) 2 code.prob :=
    memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i
  have hH : H ≤ code.mΩ := (code.receiverOutput_measurable 0).comap_le
  have hCov := conditionalCrossCovariance_comp hPres hH hS hS
  have hSLaw : MeasurePreserving code.S code.prob (awgnNoise k 1) := ⟨code.S_meas, code.S_law⟩
  have hS₄ (i : Fin k) : MemLp (fun ω => code.S ω i) 4 code.prob := by
    have hGaussian : MemLp (fun x : Fin k → ℝ => x i) 4 (awgnNoise k 1) :=
      (memLp_id_gaussianReal' 4 (by norm_num)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin k => gaussianReal 0 (1 : ℝ).toNNReal) i)
    exact hGaussian.comp_measurePreserving hSLaw
  have hA : Integrable (fun ω => (A ω).trace) code.prob := by
    unfold Matrix.trace Matrix.diag
    exact integrable_finsetSum Finset.univ fun i _ =>
      (conditionalCrossCovariance_entry_memLp H i i (hS₄ i) (hS₄ i)).integrable (by norm_num)
  have hH' : H' = MeasurableSpace.comap ((code.withFreshWeakReceiver N2).receiverOutput 0)
      inferInstance := by
    unfold H' H
    rw [MeasurableSpace.comap_comp]
    rfl
  unfold JsccCode.receiverMmse
  rw [← hH']
  change (∫ z, (conditionalCrossCovariance (code.prob.prod ν) H' (code.S ∘ Prod.fst)
      (code.S ∘ Prod.fst) z).trace ∂(code.prob.prod ν)) / (k : ℝ) =
    (∫ ω, (A ω).trace ∂code.prob) / (k : ℝ)
  congr 1
  rw [integral_congr_ae (hCov.mono fun z hz => congrArg Matrix.trace hz)]
  have hMeas : AEStronglyMeasurable (fun ω => (A ω).trace) ((code.prob.prod ν).map Prod.fst) :=
    hPres.map_eq.symm ▸ hA.aestronglyMeasurable
  have hInt := integral_map hPres.measurable.aemeasurable hMeas
  rw [hPres.map_eq] at hInt
  exact hInt.symm

private theorem receiverMmse_mem_unitInterval {P : ℝ} {K k n : ℕ} {N : Fin K → ℝ}
    (C : JsccCode K P N k n) (hk : 0 < k) (j : Fin K) :
    C.receiverMmse j ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [← C.withMmseDecoders_distortion j]
    exact C.withMmseDecoders.distortion_nonneg j
  · let H := MeasurableSpace.comap (C.receiverOutput j) inferInstance
    letI : MeasurableSpace C.Ω := C.mΩ
    have hS (i : Fin k) : MemLp (fun ω => C.S ω i) 2 C.prob :=
      memLp_coord_of_integrable_vecNormSq C.S_meas C.S_sq_int i
    have hUpper := conditionalTrace_integral_le_estimatorMse
      (H := H) (C.receiverOutput_measurable j).comap_le (U := C.S) (W := fun _ => 0)
      hS (fun _ => MemLp.zero') (fun _ => stronglyMeasurable_const)
    simp only [sub_zero, C.source_energy] at hUpper
    exact (div_le_one (Nat.cast_pos.mpr hk)).mpr hUpper

/-- The printed cliff with both liminfs over real-valued MMSEs. All risks
lie in the unit interval, so the filter liminfs are finite. -/
theorem theorem3_part_b_cliff_real {P N1 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hb : 1 < b)
    (k n : ℕ → ℕ) (hk : ∀ m, 0 < k m) (hn : ∀ m, 0 < n m)
    (code : ∀ m, JsccCode 1 P (fun _ => N1) (k m) (n m))
    (hRatio : Tendsto (fun m => (n m : ℝ) / (k m : ℝ)) atTop (𝓝 b))
    (hStrong : Tendsto (fun m => (code m).receiverMmse 0) atTop (𝓝 (p2pLimit P N1 b))) :
    let weak (N2 : ℝ) := liminf (fun m => ((code m).withFreshWeakReceiver N2).receiverMmse 1) atTop
    N1 / (P + N1) ≤ liminf weak (𝓝[>] N1) ∧
      (N1 / (P + N1)) ^ b < N1 / (P + N1) ∧
      (N1 / (P + N1)) ^ b = p2pLimit P N1 b := by
  intro weak
  let R (N2 : ℝ) (m : ℕ) := ((code m).withFreshWeakReceiver N2).receiverMmse 1
  have hR (N2 : ℝ) (m : ℕ) : R N2 m ∈ Set.Icc 0 1 :=
    receiverMmse_mem_unitInterval _ (hk m) _
  have hStrongPair (N2 : ℝ) :
      Tendsto (fun m => ((code m).withFreshWeakReceiver N2).receiverMmse 0) atTop
        (𝓝 (p2pLimit P N1 b)) := by
    simpa only [JsccCode.withFreshWeakReceiver_strongMmse] using hStrong
  have hCorner (N2 : ℝ) (hN2 : N1 < N2) : N2 / (P + N2) ≤ weak N2 := by
    have hExtended := receiverMmse_liminf_ge_of_strongCorner hP hN1 hN2 hk hn
      (fun m => (code m).withFreshWeakReceiver N2) hRatio (hStrongPair N2)
      (fun _ => strong_user_corner_converse_actual hP hN1 hN2 (zero_lt_one.trans hb))
    change ((N2 / (P + N2) : ℝ) : EReal) ≤ liminf (fun m => (R N2 m : EReal)) atTop at hExtended
    refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    have he := eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hy).trans_le hExtended)
    exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun m => (hR N2 m).2))
      (he.mono fun m hm => (EReal.coe_lt_coe_iff.mp hm).le)
  have hBound (N2 : ℝ) : weak N2 ≤ 1 := by
    have hUpper : ∀ᶠ m : ℕ in atTop, R N2 m ≤ 1 := Eventually.of_forall fun m => (hR N2 m).2
    have hLowerTail : ∀ᶠ m : ℕ in atTop, 0 ≤ R N2 m := Eventually.of_forall fun m => (hR N2 m).1
    have hLower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (R N2) :=
      ⟨0, eventually_map.mpr hLowerTail⟩
    exact liminf_le_of_frequently_le hUpper.frequently hLower
  have hContinuous : ContinuousAt (fun x : ℝ => x / (P + x)) N1 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (add_pos hP hN1).ne'
  have hLimit := hContinuous.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] N1 ≤ 𝓝 N1)
  have hDist := (p2pLimit_eq_ratio_rpow (b := b) hP hN1).symm
  refine ⟨?_, ?_, hDist⟩
  · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    refine le_liminf_of_le (isCoboundedUnder_ge_of_le (𝓝[>] N1) hBound) ?_
    filter_upwards [hLimit.eventually (Ioi_mem_nhds hy), self_mem_nhdsWithin] with N2 hy' hN2
    exact hy'.le.trans (hCorner N2 hN2)
  · rw [hDist]
    exact (theorem3_part_b_cliff_ereal hP hN1 hb (fun N2 => ((N2 / (P + N2) : ℝ) : EReal))
      (fun _ _ => le_rfl)).2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
