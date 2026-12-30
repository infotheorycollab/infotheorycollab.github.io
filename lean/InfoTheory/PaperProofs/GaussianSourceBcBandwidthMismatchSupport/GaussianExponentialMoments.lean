import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations
import Mathlib.MeasureTheory.Integral.Pi

/-! Positive quadratic exponential moments for the clipped Gaussian code model. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem gaussianReal_exp_sq_integrable {N a : ℝ} (hN : 0 < N) (ha : a < (2 * N)⁻¹) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) (gaussianReal 0 N.toNNReal) := by
  have hNN : N.toNNReal ≠ 0 := by simpa using hN
  have hNval : (N.toNNReal : ℝ) = N := Real.coe_toNNReal _ hN.le
  rw [gaussianReal_of_var_ne_zero 0 hNN,
    integrable_withDensity_iff (measurable_gaussianPDF 0 N.toNNReal)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hExp : Integrable (fun x : ℝ => Real.exp (-((2 * N)⁻¹ - a) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (sub_pos.mpr ha)
  refine (hExp.const_mul (Real.sqrt (2 * Real.pi * N))⁻¹).congr (ae_of_all _ fun x => ?_)
  change (Real.sqrt (2 * Real.pi * N))⁻¹ * Real.exp (-((2 * N)⁻¹ - a) * x ^ 2) =
    Real.exp (a * x ^ 2) * (gaussianPDF 0 N.toNNReal x).toReal
  rw [toReal_gaussianPDF]
  unfold gaussianPDFReal
  simp only [hNval, sub_zero, one_div]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- A finite isotropic Gaussian vector has an integrable quadratic
exponential below the inverse-variance threshold. -/
theorem awgnNoise_exp_vecNormSq_integrable {n : ℕ} {N a : ℝ} (hN : 0 < N) (ha : a < (2 * N)⁻¹) :
    Integrable (fun x : Fin n → ℝ => Real.exp (a * vecNormSq x)) (awgnNoise n N) := by
  have hProd : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (a * x i ^ 2)) (awgnNoise n N) :=
    Integrable.fin_nat_prod (μ := fun _ : Fin n => gaussianReal 0 N.toNNReal)
      (f := fun _ x => Real.exp (a * x ^ 2)) (fun _ => gaussianReal_exp_sq_integrable hN ha)
  have hEq (x : Fin n → ℝ) : Real.exp (a * vecNormSq x) = ∏ i, Real.exp (a * x i ^ 2) := by
    rw [vecNormSq, Finset.mul_sum, Real.exp_sum]
  exact hProd.congr (ae_of_all _ fun x => (hEq x).symm)

/-- The actual source and normalized channel output admit a joint quadratic
exponential moment for any radially bounded encoder. -/
theorem dualSnrInput_exp_joint_energy_integrable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ∃ a > 0, Integrable (fun ω : DualSnrSample code => Real.exp
      (a * (vecNormSq (code.S ω.1) + vecNormSq (dualSnrStrongOutput (code := code) ω))))
      (dualSnrMeasure code) := by
  let d := P + N1
  let a : ℝ := min (1 / 4) (d / (8 * N1))
  let b := 2 * a / d
  let G (ω : code.Ω) := (Real.sqrt d)⁻¹ • (code.X ω + code.Z 0 ω)
  have hd : 0 < d := add_pos hP hN
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hb : 0 < b := by positivity
  have ha' : a < (2 * (1 : ℝ))⁻¹ := by
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hb' : b < (2 * N1)⁻¹ := by
    have haBound := min_le_right (1 / 4 : ℝ) (d / (8 * N1))
    calc
      b ≤ 2 * (d / (8 * N1)) / d := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left haBound (by norm_num)) hd.le
      _ = (4 * N1)⁻¹ := by field_simp [hd.ne', hN.ne'] <;> ring
      _ < (2 * N1)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div]
        exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hSZ : MeasurePreserving (fun ω => (code.S ω, code.Z 0 ω)) code.prob
      ((awgnNoise k 1).prod (awgnNoise n N1)) := by
    have hZ := code.Z_meas 0
    have hIndep : IndepFun code.S (code.Z 0) code.prob :=
      (code.indep_Z 0).comp measurable_fst measurable_id
    refine ⟨code.S_meas.prodMk hZ, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map code.S_meas.aemeasurable hZ.aemeasurable).mp hIndep,
      code.S_law]
    simp [code.Z_law, noisePair]
  have hDom : Integrable (fun ω => Real.exp (a * vecNormSq (code.S ω)) *
      Real.exp (b * vecNormSq (code.Z 0 ω))) code.prob :=
    hSZ.integrable_comp_of_integrable ((awgnNoise_exp_vecNormSq_integrable zero_lt_one ha').mul_prod
      (awgnNoise_exp_vecNormSq_integrable hN hb'))
  have hGM : Measurable G := by
    change Measurable ((Real.sqrt d)⁻¹ • (code.X + code.Z 0))
    exact (code.X_meas.add (code.Z_meas 0)).const_smul _
  have hWhole : Integrable (fun ω => Real.exp (a * (vecNormSq (code.S ω) + vecNormSq (G ω))))
      code.prob := by
    have hMeas := ((measurable_vecNormSq.comp code.S_meas).add (measurable_vecNormSq.comp hGM)).const_mul a
    apply (hDom.const_mul (Real.exp (b * ρ ^ 2))).mono' (Real.measurable_exp.comp hMeas).aestronglyMeasurable
    filter_upwards [hρ.2] with ω hω
    have hX : vecNormSq (code.X ω) ≤ ρ ^ 2 := by
      rw [← vecNorm_sq]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) hω 2
    have hG : vecNormSq (G ω) ≤ (2 / d) * (ρ ^ 2 + vecNormSq (code.Z 0 ω)) := by
      unfold G
      rw [vecNormSq_smul, inv_pow, Real.sq_sqrt hd.le]
      have h := vecNormSq_sub_le (code.X ω) (-code.Z 0 ω)
      have hNeg : vecNormSq (-code.Z 0 ω) = vecNormSq (code.Z 0 ω) := by
        simp [vecNormSq]
      rw [sub_neg_eq_add, hNeg] at h
      have hUpper : vecNormSq (code.X ω + code.Z 0 ω) ≤ 2 * ρ ^ 2 + 2 * vecNormSq (code.Z 0 ω) :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num : 0 ≤ (2 : ℝ))) le_rfl)
      calc
        _ ≤ d⁻¹ * (2 * ρ ^ 2 + 2 * vecNormSq (code.Z 0 ω)) :=
          mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hd.le)
        _ = _ := by ring
    change ‖Real.exp (a * (vecNormSq (code.S ω) + vecNormSq (G ω)))‖ ≤
      Real.exp (b * ρ ^ 2) * (Real.exp (a * vecNormSq (code.S ω)) * Real.exp (b * vecNormSq (code.Z 0 ω)))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ a * (vecNormSq (code.S ω) + (2 / d) * (ρ ^ 2 + vecNormSq (code.Z 0 ω))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) ha.le
      _ = _ := by dsimp only [b]; ring
  refine ⟨a, ha, ?_⟩
  have hG : dualSnrStrongOutput (code := code) = G ∘ Prod.fst := by
    funext ω i
    change (code.X ω.1 i + code.Z 0 ω.1 i) / Real.sqrt d =
      (Real.sqrt d)⁻¹ * (code.X ω.1 i + code.Z 0 ω.1 i)
    rw [div_eq_mul_inv, mul_comm]
  rw [hG]
  exact (dualSnrMeasure_preserving_fst code).integrable_comp_of_integrable hWhole

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
