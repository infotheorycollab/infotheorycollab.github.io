import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations

/-! Mean-square optimality of the posterior mean used in the scalar estimator bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The expected conditional variance is at most the squared error of any
square-integrable estimator measurable in the observations. -/
theorem conditionalVariance_integral_le_estimatorMse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {U W : Ω → ℝ} (hU : MemLp U 2 μ) (hW : MemLp W 2 μ) (hWMeas : StronglyMeasurable[H] W) :
    (∫ ω, (μ[U * U | H] - μ[U | H] * μ[U | H]) ω ∂μ) ≤
      ∫ ω, (U ω - W ω) ^ 2 ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  let M := μ[U | H]
  let E := U - M
  let D := M - W
  have hM : MemLp M 2 μ := hU.condExp (by norm_num)
  have hE : MemLp E 2 μ := hU.sub hM
  have hD : MemLp D 2 μ := hM.sub hW
  have hDMeas : StronglyMeasurable[H] D := stronglyMeasurable_condExp.sub hWMeas
  have hEZero : μ[E | H] =ᵐ[μ] 0 := by
    have hMean : μ[M | H] = M :=
      condExp_of_stronglyMeasurable hH stronglyMeasurable_condExp integrable_condExp
    have hSub := condExp_sub (hU.integrable (by norm_num))
      (show Integrable M μ from integrable_condExp) H
    filter_upwards [hSub] with ω hω
    change μ[U - M | H] ω = 0
    rw [hω, hMean]
    exact sub_self _
  have hOrthogonal := condExp_mul_eq_zero_of_condExp_eq_zero
    le_rfl hH hD hE hDMeas hEZero
  have hCross : (∫ ω, D ω * E ω ∂μ) = 0 := by
    calc
      _ = ∫ ω, μ[D * E | H] ω ∂μ := (integral_condExp hH).symm
      _ = ∫ ω, (0 : Ω → ℝ) ω ∂μ := integral_congr_ae hOrthogonal
      _ = 0 := integral_zero _ _
  have hVar : (∫ ω, (μ[U * U | H] - μ[U | H] * μ[U | H]) ω ∂μ) =
      ∫ ω, E ω ^ 2 ∂μ := by
    rw [integral_congr_ae (condExp_centered_mul hH hU hU).symm, integral_condExp hH]
    simp only [E, M, Pi.mul_apply, pow_two]
  have hCrossInt : Integrable (fun ω => D ω * E ω) μ := hD.integrable_mul hE
  have hExpand (ω : Ω) : (U ω - W ω) ^ 2 = (E ω ^ 2 + 2 * (D ω * E ω)) + D ω ^ 2 := by
    simp only [E, D, Pi.sub_apply]
    ring
  rw [hVar]
  calc
    _ ≤ (∫ ω, E ω ^ 2 ∂μ) + ∫ ω, D ω ^ 2 ∂μ :=
      le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    _ = _ := by
      simp_rw [hExpand]
      have hPartial : Integrable (fun ω => E ω ^ 2 + 2 * (D ω * E ω)) μ :=
        hE.integrable_sq.add (hCrossInt.const_mul 2)
      rw [integral_add hPartial hD.integrable_sq,
        integral_add hE.integrable_sq (hCrossInt.const_mul 2), integral_const_mul, hCross]
      ring

/-- Independent centered noise adds its energy to the energy of the signal. -/
theorem integral_vecNormSq_add_of_independent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {X Z : Ω → Fin n → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hIndep : IndepFun X Z μ)
    (hX2 : Integrable (fun ω => vecNormSq (X ω)) μ)
    (hZ2 : Integrable (fun ω => vecNormSq (Z ω)) μ) (hMean : ∀ i, ∫ ω, Z ω i ∂μ = 0) :
    (∫ ω, vecNormSq (X ω + Z ω) ∂μ) =
      (∫ ω, vecNormSq (X ω) ∂μ) + ∫ ω, vecNormSq (Z ω) ∂μ := by
  have hXLp := memLp_coord_of_integrable_vecNormSq hX hX2
  have hZLp := memLp_coord_of_integrable_vecNormSq hZ hZ2
  have hCoord (i : Fin n) : (∫ ω, (X ω i + Z ω i) ^ 2 ∂μ) =
      (∫ ω, (X ω i) ^ 2 ∂μ) + ∫ ω, (Z ω i) ^ 2 ∂μ := by
    have hProd : Integrable (fun ω => X ω i * Z ω i) μ := (hXLp i).integrable_mul (hZLp i)
    have hCross : (∫ ω, X ω i * Z ω i ∂μ) = 0 := by
      have hIndepCoord : IndepFun (fun ω => X ω i) (fun ω => Z ω i) μ :=
        hIndep.comp (measurable_pi_apply i) (measurable_pi_apply i)
      rw [hIndepCoord.integral_fun_mul_eq_mul_integral (hXLp i).aestronglyMeasurable
          (hZLp i).aestronglyMeasurable,
        hMean i, mul_zero]
    simp_rw [show ∀ x y : ℝ, (x + y) ^ 2 = (x ^ 2 + 2 * (x * y)) + y ^ 2 from fun x y => by ring]
    have hPartial : Integrable (fun ω => X ω i ^ 2 + 2 * (X ω i * Z ω i)) μ :=
      (hXLp i).integrable_sq.add (hProd.const_mul 2)
    rw [integral_add hPartial (hZLp i).integrable_sq,
      integral_add (hXLp i).integrable_sq (hProd.const_mul 2), integral_const_mul, hCross]
    ring
  unfold vecNormSq
  simp only [Pi.add_apply]
  have hInt (i : Fin n) : Integrable (fun ω => (X ω i + Z ω i) ^ 2) μ :=
    ((hXLp i).add (hZLp i)).integrable_sq
  rw [integral_finsetSum Finset.univ (fun i _ => hInt i),
    integral_finsetSum Finset.univ (fun i _ => (hXLp i).integrable_sq),
    integral_finsetSum Finset.univ (fun i _ => (hZLp i).integrable_sq), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hCoord i

/-- The expected posterior trace is at most the squared norm of the error of
any square-integrable estimator formed from the conditioned observations. -/
theorem conditionalTrace_integral_le_estimatorMse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {n : ℕ} {U W : Ω → Fin n → ℝ} (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ)
    (hW : ∀ i, MemLp (fun ω => W ω i) 2 μ)
    (hWMeas : ∀ i, StronglyMeasurable[H] (fun ω => W ω i)) :
    (∫ ω, (@conditionalCrossCovariance Ω (Fin n) (Fin n) mΩ μ H U U ω).trace ∂μ) ≤
      ∫ ω, vecNormSq (U ω - W ω) ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  have hVarInt (i : Fin n) : Integrable (fun ω => conditionalCrossCovariance μ H U U ω i i) μ :=
    integrable_condExp.sub (((hU i).condExp (m := H) (by norm_num)).integrable_mul
      ((hU i).condExp (m := H) (by norm_num)))
  simp only [vecNormSq, Matrix.trace, Matrix.diag, Pi.sub_apply]
  have hInt (i : Fin n) : Integrable (fun ω => (U ω i - W ω i) ^ 2) μ :=
    ((hU i).sub (hW i)).integrable_sq
  rw [integral_finsetSum Finset.univ (fun i _ => hVarInt i),
    integral_finsetSum Finset.univ (fun i _ => hInt i)]
  exact Finset.sum_le_sum fun i _ => conditionalVariance_integral_le_estimatorMse hH
    (hU i) (hW i) (hWMeas i)

/-- The power constraint gives `E‖G‖² ≤ n` for the normalized strong output. -/
theorem dualSnrStrongOutput_energy_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) :
    (∫ ω, vecNormSq (dualSnrStrongOutput (code := code) ω) ∂(dualSnrMeasure code)) ≤ (n : ℝ) := by
  have hZLaw : MeasurePreserving (code.Z 0) code.prob (awgnNoise n N1) :=
    ⟨code.Z_meas 0, by simpa [noisePair] using code.Z_law 0⟩
  have hZ2 (i : Fin n) : Integrable (fun ω => (code.Z 0 ω i) ^ 2) code.prob :=
    hZLaw.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise N1 i)
  have hZ2Block : Integrable (fun ω => vecNormSq (code.Z 0 ω)) code.prob :=
    integrable_finsetSum Finset.univ fun i _ => hZ2 i
  have hMap {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
      (∫ ω, f (code.Z 0 ω) ∂code.prob) = ∫ z, f z ∂(awgnNoise n N1) := by
    rw [← hZLaw.map_eq, integral_map hZLaw.measurable.aemeasurable hf.aestronglyMeasurable]
  have hZMean (i : Fin n) : ∫ ω, code.Z 0 ω i ∂code.prob = 0 :=
    (hMap (measurable_pi_apply i)).trans (awgnNoise_integral_coord N1 i)
  have hZEnergy : ∫ ω, vecNormSq (code.Z 0 ω) ∂code.prob = (n : ℝ) * N1 := by
    unfold vecNormSq
    rw [integral_finsetSum Finset.univ (fun i _ => hZ2 i)]
    calc
      _ = ∑ _ : Fin n, N1 := Finset.sum_congr rfl fun i _ =>
        (hMap ((measurable_pi_apply i).pow_const 2)).trans (Bridge.integral_sq_coord_awgnNoise hN1.le i)
      _ = _ := by simp
  have hXNoise : IndepFun code.X (code.Z 0) code.prob :=
    (code.indep_Z 0).comp measurable_snd measurable_id
  have hSum := integral_vecNormSq_add_of_independent code.X_meas (code.Z_meas 0)
    hXNoise code.X_sq_int hZ2Block hZMean
  have hXEnergy : ∫ ω, vecNormSq (code.X ω) ∂code.prob ≤ P * (n : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp code.power_le
  let scale := (Real.sqrt (P + N1))⁻¹
  let Y (ω : code.Ω) := scale • (code.X ω + code.Z 0 ω)
  have hY : dualSnrStrongOutput (code := code) = Y ∘ Prod.fst := by
    funext ω i
    change (code.X ω.1 i + code.Z 0 ω.1 i) / Real.sqrt (P + N1) =
      (Real.sqrt (P + N1))⁻¹ * (code.X ω.1 i + code.Z 0 ω.1 i)
    rw [div_eq_mul_inv, mul_comm]
  have hMeasY : Measurable Y := by
    change Measurable (scale • (code.X + code.Z 0))
    exact (code.X_meas.add (code.Z_meas 0)).const_smul scale
  have hPreserve := dualSnrMeasure_preserving_fst code
  have hScale : scale ^ 2 = (P + N1)⁻¹ := by
    dsimp only [scale]
    rw [inv_pow, Real.sq_sqrt (add_pos hP hN1).le]
  rw [hY]
  change (∫ ω : DualSnrSample code, (vecNormSq ∘ Y) ω.1 ∂dualSnrMeasure code) ≤ (n : ℝ)
  rw [← integral_map hPreserve.measurable.aemeasurable
    (measurable_vecNormSq.comp hMeasY).aestronglyMeasurable, hPreserve.map_eq]
  change (∫ ω, vecNormSq (scale • (code.X ω + code.Z 0 ω)) ∂code.prob) ≤ (n : ℝ)
  simp_rw [vecNormSq_smul]
  rw [integral_const_mul, hSum, hZEnergy, hScale]
  calc
    _ ≤ (P + N1)⁻¹ * (P * (n : ℝ) + (n : ℝ) * N1) :=
      mul_le_mul_of_nonneg_left (add_le_add hXEnergy le_rfl) (inv_nonneg.mpr (add_pos hP hN1).le)
    _ = _ := by field_simp [ne_of_gt (add_pos hP hN1)] <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
