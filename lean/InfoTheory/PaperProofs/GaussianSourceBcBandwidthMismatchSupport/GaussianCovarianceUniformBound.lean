import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability

/-! Fourth-moment bounds uniform in the conditioning sigma-algebra. -/

noncomputable section

open MeasureTheory Matrix
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem integral_condExp_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {H : MeasurableSpace Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) :
    (∫ ω, (μ[f | H] ω) ^ 2 ∂μ) ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hInt : Integrable (fun ω => ‖f ω‖ ^ (2 : ℝ)) μ := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
      using hf.integrable_sq
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    using integral_norm_condExp_rpow_le (m := H) (by norm_num : (1 : ℝ) ≤ 2) hInt

private theorem integral_abs_pow_four_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) : (∫ ω, |f ω| ^ 4 ∂μ) = ∫ ω, f ω ^ 4 ∂μ := by
  exact integral_congr_ae (ae_of_all _ fun ω => by
    change |f ω| ^ (4 : ℕ) = f ω ^ (4 : ℕ)
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul])

private theorem integral_condExp_four_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {H : MeasurableSpace Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 4 μ) :
    (∫ ω, (μ[f | H] ω) ^ 4 ∂μ) ≤ ∫ ω, f ω ^ 4 ∂μ := by
  have hInt : Integrable (fun ω => ‖f ω‖ ^ (4 : ℝ)) μ := by
    refine (hf.integrable_norm_rpow (by norm_num) (by norm_num)).congr ?_
    exact ae_of_all _ fun _ => by norm_num
  have h := integral_norm_condExp_rpow_le (m := H) (by norm_num : (1 : ℝ) ≤ 4) hInt
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.norm_eq_abs,
    integral_abs_pow_four_eq] using h

/-- The second moment of a conditional covariance entry is uniformly
bounded by the fourth moments of the original two coordinates. -/
theorem conditionalCrossCovariance_entry_sqIntegral_le {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (H : MeasurableSpace Ω)
    {U : Ω → ι → ℝ} {V : Ω → κ → ℝ} (i : ι) (j : κ)
    (hU : MemLp (fun ω => U ω i) 4 μ) (hV : MemLp (fun ω => V ω j) 4 μ) :
    (∫ ω, (@conditionalCrossCovariance Ω ι κ mΩ μ H U V ω i j) ^ 2 ∂μ) ≤
      2 * ((∫ ω, (U ω i) ^ 4 ∂μ) + ∫ ω, (V ω j) ^ 4 ∂μ) := by
  letI : MeasurableSpace Ω := mΩ
  let a (ω : Ω) := U ω i
  let b (ω : Ω) := V ω j
  let A := μ[a | H]
  let B := μ[b | H]
  let P := μ[(fun ω => a ω * b ω) | H]
  have hfour : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have htwo : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hfour, hfour⟩) htwo).mp
    norm_num [ENNReal.toReal_add hfour hfour, ENNReal.toReal_inv]⟩
  have hU4 : Integrable (fun ω => (a ω) ^ 4) μ := by
    convert (hU.fun_mul hU).integrable_sq using 1
    funext ω
    change a ω ^ 4 = (a ω * a ω) ^ 2
    ring
  have hV4 : Integrable (fun ω => (b ω) ^ 4) μ := by
    convert (hV.fun_mul hV).integrable_sq using 1
    funext ω
    change b ω ^ 4 = (b ω * b ω) ^ 2
    ring
  have hA : MemLp A 4 μ := hU.condExp (m := H) (by norm_num)
  have hB : MemLp B 4 μ := hV.condExp (m := H) (by norm_num)
  have hRaw : MemLp (fun ω => a ω * b ω) 2 μ := hU.fun_mul hV
  have hP : MemLp P 2 μ := hRaw.condExp (m := H) (by norm_num)
  have hAB : MemLp (A * B) 2 μ := hA.mul hB
  have hAB2 : Integrable (fun ω => (A ω * B ω) ^ 2) μ := hAB.integrable_sq
  have hRaw2 : Integrable (fun ω => (a ω * b ω) ^ 2) μ := hRaw.integrable_sq
  have hA4 : Integrable (fun ω => (A ω) ^ 4) μ := by
    convert (hA.mul hA).integrable_sq using 1
    funext ω
    simp only [Pi.mul_apply]
    ring
  have hB4 : Integrable (fun ω => (B ω) ^ 4) μ := by
    convert (hB.mul hB).integrable_sq using 1
    funext ω
    simp only [Pi.mul_apply]
    ring
  have hHalf {f g : Ω → ℝ} (h : Integrable (fun ω => (f ω * g ω) ^ 2) μ)
      (hf : Integrable (fun ω => f ω ^ 4) μ) (hg : Integrable (fun ω => g ω ^ 4) μ) :
      (∫ ω, (f ω * g ω) ^ 2 ∂μ) ≤ ((∫ ω, f ω ^ 4 ∂μ) + ∫ ω, g ω ^ 4 ∂μ) / 2 := by
    rw [← integral_add hf hg, ← integral_div]
    exact integral_mono h ((hf.add hg).div_const 2) fun ω => by
      nlinarith only [sq_nonneg (f ω ^ 2 - g ω ^ 2)]
  have h1 := integral_condExp_sq_le (H := H) hRaw
  have h2 := hHalf hRaw2 hU4 hV4
  have h3 := hHalf hAB2 hA4 hB4
  have h4 := integral_condExp_four_le (H := H) hU
  have h5 := integral_condExp_four_le (H := H) hV
  have hBound : (∫ ω, (P ω - A ω * B ω) ^ 2 ∂μ) ≤
      2 * ((∫ ω, (P ω) ^ 2 ∂μ) + ∫ ω, (A ω * B ω) ^ 2 ∂μ) := by
    rw [← integral_add hP.integrable_sq hAB2, ← integral_const_mul]
    exact integral_mono ((hP.sub hAB).integrable_sq)
      ((hP.integrable_sq.add hAB2).const_mul 2) fun ω => by
        nlinarith only [sq_nonneg (P ω + A ω * B ω)]
  change (∫ ω, (P ω - A ω * B ω) ^ 2 ∂μ) ≤
    2 * ((∫ ω, a ω ^ 4 ∂μ) + ∫ ω, b ω ^ 4 ∂μ)
  change (∫ ω, (P ω) ^ 2 ∂μ) ≤ ∫ ω, (a ω * b ω) ^ 2 ∂μ at h1
  change (∫ ω, (A ω) ^ 4 ∂μ) ≤ ∫ ω, a ω ^ 4 ∂μ at h4
  change (∫ ω, (B ω) ^ 4 ∂μ) ≤ ∫ ω, b ω ^ 4 ∂μ at h5
  linarith only [hBound, h1, h2, h3, h4, h5]

/-- A finite uniform bound on the source covariance bracket throughout
the entire two-SNR path. -/
theorem dualSnrSourceCovariance_bracket_uniformly_bounded {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) :
    ∃ C ≥ 0, ∀ t s, frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s) ≤ C := by
  let ambient : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) := ambient
  let μ := dualSnrMeasure code
  let U (ω : DualSnrSample code) := code.S ω.1
  let K (i j : Fin k) := 2 * ((∫ ω, (U ω i) ^ 4 ∂μ) + ∫ ω, (U ω j) ^ 4 ∂μ)
  let C := (∑ i, ∑ j, K i j) / (k : ℝ)
  have hK (i j : Fin k) : 0 ≤ K i j :=
    mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun ω => by positivity)
      (integral_nonneg fun ω => by positivity))
  refine ⟨C, div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK i j)
      (Nat.cast_nonneg k), fun t s => ?_⟩
  let A := dualSnrSourceCovariance code t s
  let H := dualSnrSigma code t s
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hEntry (i j : Fin k) : Integrable (fun ω => (A ω i j) ^ 2) μ := by
    have h : MemLp (fun ω => A ω i j) 2 μ :=
      conditionalCrossCovariance_entry_memLp (mΩ := ambient) (μ := dualSnrMeasure code)
        H (U := U) (V := U) i j (hS i) (hS j)
    exact h.integrable_sq
  have hFiniteSum (i : Fin k) : Integrable (fun ω => ∑ j, (A ω i j) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun j _ => hEntry i j
  unfold frobBracket frobNormSq
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  change (∫ ω, ∑ i, ∑ j, (A ω i j) ^ 2 ∂μ) ≤ ∑ i, ∑ j, K i j
  rw [integral_finsetSum Finset.univ (fun i _ => hFiniteSum i)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ => hEntry i j)]
  exact Finset.sum_le_sum fun j _ => conditionalCrossCovariance_entry_sqIntegral_le (mΩ := ambient) H (U := U) (V := U) i j (hS i) (hS j)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
