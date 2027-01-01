import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-! The matched-bandwidth Gaussian broadcast corner by uncoded transmission. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (measurable_sqn noise_second)

/-- One uncoded source sample achieves the matched-bandwidth corner
simultaneously for all positive receiver noises. -/
theorem gaussianMatchedBandwidth_achievable {K : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (hP : 0 < P) (hN : ∀ j, 0 < N j) :
    (fun j => N j / (P + N j)) ∈ AchievableRegionK P N 1 := by
  obtain ⟨base, _, _⟩ := exists_silent_gaussian_code (K := K) (k := 1) (n := 1) (N := N) hP.le
  letI : MeasurableSpace base.Ω := base.mΩ
  let B := base.prob
  let X (ω : base.Ω) := sqrt P • base.S ω
  let g (j : Fin K) (y : Fin 1 → ℝ) := (sqrt P / (P + N j)) • y
  let a (j : Fin K) := N j / (P + N j)
  let b (j : Fin K) := -(sqrt P / (P + N j))
  have hX : Measurable X := by
    exact (measurable_const_smul (sqrt P) : Measurable (fun v : Fin 1 → ℝ => sqrt P • v)).comp base.S_meas
  have hg (j : Fin K) : Measurable (g j) := measurable_const_smul (sqrt P / (P + N j))
  have hSource : MeasurePreserving base.S B (awgnNoise 1 1) := ⟨base.S_meas, base.S_law⟩
  have hNoise (j : Fin K) : MeasurePreserving (base.Z j) B (awgnNoise 1 (N j)) :=
    ⟨base.Z_meas j, base.Z_law j⟩
  have hIndep (j : Fin K) : IndepFun base.S (base.Z j) B :=
    (base.indep_Z j).comp measurable_fst measurable_id
  have hSEnergy : (∫ ω, vecNormSq (base.S ω) ∂B) = 1 := by
    have h := (integral_map (μ := B) hSource.measurable.aemeasurable measurable_sqn.aestronglyMeasurable).symm
    change (∫ ω, vecNormSq (base.S ω) ∂B) = ∫ y, _ ∂B.map base.S at h
    rw [hSource.map_eq, noise_second zero_le_one] at h
    norm_num at h
    exact h
  have hZEnergy (j : Fin K) : (∫ ω, vecNormSq (base.Z j ω) ∂B) = N j := by
    have h := (integral_map (μ := B) (hNoise j).measurable.aemeasurable measurable_sqn.aestronglyMeasurable).symm
    change (∫ ω, vecNormSq (base.Z j ω) ∂B) = ∫ y, _ ∂B.map (base.Z j) at h
    rw [(hNoise j).map_eq, noise_second (hN j).le] at h
    norm_num at h
    exact h
  have hSQ (j : Fin K) : Integrable (fun ω => vecNormSq (base.Z j ω)) B := by
    unfold vecNormSq
    exact integrable_finsetSum Finset.univ fun i _ =>
      (hNoise j).integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise (N j) i)
  have hError (j : Fin K) (ω : base.Ω) :
      base.S ω - g j (X ω + base.Z j ω) = a j • base.S ω + b j • base.Z j ω := by
    funext i
    change base.S ω i - (sqrt P / (P + N j)) * (sqrt P * base.S ω i + base.Z j ω i) =
      (N j / (P + N j)) * base.S ω i + (-(sqrt P / (P + N j))) * base.Z j ω i
    field_simp [(add_pos hP (hN j)).ne']
    nlinarith only [congrArg (fun z => z * base.S ω i) (sq_sqrt hP.le)]
  have hErrorInt (j : Fin K) : Integrable (fun ω => vecNormSq (base.S ω - g j (X ω + base.Z j ω))) B := by
    simp_rw [hError j]
    have hD := (base.S_sq_int.const_mul (a j ^ 2)).add ((hSQ j).const_mul (b j ^ 2))
    have hMeas : Measurable (fun ω => vecNormSq (a j • base.S ω + b j • base.Z j ω)) :=
      measurable_vecNormSq.comp
        (((measurable_const_smul (a j) : Measurable (fun v : Fin 1 → ℝ => a j • v)).comp base.S_meas).add
          ((measurable_const_smul (b j) : Measurable (fun v : Fin 1 → ℝ => b j • v)).comp (base.Z_meas j)))
    refine (hD.const_mul 2).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    have h := GaussianIcWeakGainSumrate.sqn_add_le (a j • base.S ω) (b j • base.Z j ω)
    change vecNormSq _ ≤ 2 * vecNormSq _ + 2 * vecNormSq _ at h
    rw [vecNormSq_smul, vecNormSq_smul] at h
    simp only [Pi.add_apply]
    linarith only [h]
  have hRisk (j : Fin K) :
      (∫ ω, vecNormSq (base.S ω - g j (X ω + base.Z j ω)) ∂B) = N j / (P + N j) := by
    simp_rw [hError j]
    have hS : Integrable (fun ω => vecNormSq (a j • base.S ω)) B := by
      simp_rw [vecNormSq_smul]
      exact base.S_sq_int.const_mul _
    have hZ : Integrable (fun ω => vecNormSq (b j • base.Z j ω)) B := by
      simp_rw [vecNormSq_smul]
      exact (hSQ j).const_mul _
    have hZi (i : Fin 1) : (∫ ω, b j * base.Z j ω i ∂B) = 0 := by
      have h := (integral_map (μ := B) (hNoise j).measurable.aemeasurable
        (measurable_pi_apply i).aestronglyMeasurable).symm
      change (∫ ω, base.Z j ω i ∂B) = _ at h
      rw [(hNoise j).map_eq, awgnNoise_integral_coord] at h
      rw [integral_const_mul, h, mul_zero]
    let U (ω : base.Ω) := a j • base.S ω
    let V (ω : base.Ω) := b j • base.Z j ω
    have hU : Measurable U := (measurable_const_smul (a j)).comp base.S_meas
    have hV : Measurable V := (measurable_const_smul (b j)).comp (base.Z_meas j)
    have hUV : IndepFun U V B :=
      (hIndep j).comp (measurable_const_smul (a j)) (measurable_const_smul (b j))
    have h := integral_vecNormSq_add_of_independent hU hV hUV hS hZ hZi
    change (∫ ω, vecNormSq (U ω + V ω) ∂B) = _ at h
    change (∫ ω, vecNormSq (U ω + V ω) ∂B) = _
    dsimp only [U, V] at h ⊢
    rw [h]
    simp_rw [vecNormSq_smul, integral_const_mul]
    rw [hSEnergy, hZEnergy]
    dsimp only [a, b]
    simp only [mul_one, neg_pow_two, div_pow, sq_sqrt hP.le]
    field_simp [(add_pos hP (hN j)).ne']
    ring
  let code : JsccCode K P N 1 1 :=
    { base with
      X := X
      g := g
      X_meas := hX
      g_meas := hg
      X_sq_int := by simp_rw [X, vecNormSq_smul]; exact base.S_sq_int.const_mul _
      power_le := by
        simp_rw [X, vecNormSq_smul, integral_const_mul]
        rw [hSEnergy, sq_sqrt hP.le]
        norm_num
      dist_sq_int := hErrorInt
      indep_Z := fun j => by
        have hm : Measurable (fun v : Fin 1 → ℝ => (v, sqrt P • v)) :=
          measurable_id.prodMk (measurable_const_smul (sqrt P))
        exact (hIndep j).comp hm (measurable_id : Measurable (id : (Fin 1 → ℝ) → (Fin 1 → ℝ))) }
  refine ⟨fun j => div_pos (hN j) (add_pos hP (hN j)), fun ε hε => ?_⟩
  refine ⟨1, 1, by decide, by decide, code, by simpa using hε, fun j => ?_⟩
  change (∫ ω, vecNormSq (base.S ω - g j (X ω + base.Z j ω)) ∂B) / (1 : ℝ) ≤
    N j / (P + N j) + ε
  rw [hRisk j, div_one]
  linarith

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
