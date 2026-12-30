import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations

/-! Integrability of the actual posterior covariance terms for clipped codes. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem awgnNoise_coord_memLp {n : ℕ} (N : ℝ) (p : ℝ≥0∞) (hp : p ≠ ∞) (j : Fin n) :
    MemLp (fun u : Fin n → ℝ => u j) p (awgnNoise n N) :=
  (memLp_id_gaussianReal' p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 N.toNNReal) j)

/-- Every source coordinate has all finite Gaussian moments. -/
theorem dualSnrSource_coord_memLp {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (p : ℝ≥0∞) (hp : p ≠ ∞) (i : Fin k) :
    MemLp (fun ω : DualSnrSample code => code.S ω.1 i) p (dualSnrMeasure code) := by
  have hSource : MeasurePreserving code.S code.prob (awgnNoise k 1) := ⟨code.S_meas, code.S_law⟩
  exact ((awgnNoise_coord_memLp 1 p hp i).comp_measurePreserving hSource).comp_measurePreserving
    (dualSnrMeasure_preserving_fst code)

/-- Radial clipping makes each encoder coordinate uniformly bounded. -/
theorem dualSnrInput_coord_memLp_of_radiallyBounded {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (p : ℝ≥0∞) (j : Fin n) :
    MemLp (fun ω : DualSnrSample code => code.X ω.1 j) p (dualSnrMeasure code) := by
  have hMeas := (measurable_pi_apply j).comp code.X_meas
  have hCoord : MemLp (fun ω => code.X ω j) p code.prob := by
    apply (memLp_const ρ).mono' hMeas.aestronglyMeasurable
    filter_upwards [hρ.2] with ω hω
    refine le_trans ?_ hω
    rw [Real.norm_eq_abs, vecNorm]
    calc
      |code.X ω j| = Real.sqrt ((code.X ω j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (vecNormSq (code.X ω)) := Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun i _ => sq_nonneg (code.X ω i)) (Finset.mem_univ j))
  exact hCoord.comp_measurePreserving (dualSnrMeasure_preserving_fst code)

/-- With a radially bounded encoder, the normalized strong output has all
finite moments because its remaining term is Gaussian. -/
theorem dualSnrStrongOutput_coord_memLp_of_radiallyBounded {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) (j : Fin n) :
    MemLp (fun ω : DualSnrSample code => dualSnrStrongOutput ω j) p (dualSnrMeasure code) := by
  have hX := dualSnrInput_coord_memLp_of_radiallyBounded code hρ p j
  have hReceiver : MeasurePreserving (code.Z 0) code.prob (awgnNoise n N1) :=
    ⟨code.Z_meas 0, by simpa [noisePair] using code.Z_law 0⟩
  have hNoise := ((awgnNoise_coord_memLp N1 p hp j).comp_measurePreserving hReceiver).comp_measurePreserving
    (dualSnrMeasure_preserving_fst code)
  simpa only [Pi.add_apply, Function.comp_def, dualSnrStrongOutput, div_eq_mul_inv] using
    (hX.add hNoise).mul_const (Real.sqrt (P + N1))⁻¹

/-- Conditional covariance entries are square-integrable for fourth-moment inputs. -/
theorem conditionalCrossCovariance_entry_memLp {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (H : MeasurableSpace Ω)
    {U : Ω → ι → ℝ} {V : Ω → κ → ℝ} (i : ι) (j : κ)
    (hU : MemLp (fun ω => U ω i) 4 μ) (hV : MemLp (fun ω => V ω j) 4 μ) :
    MemLp (fun ω => @conditionalCrossCovariance Ω ι κ mΩ μ H U V ω i j) 2 μ := by
  letI : MeasurableSpace Ω := mΩ
  have hfour : (4 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have htwo : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨hfour, hfour⟩) htwo).mp
    norm_num [ENNReal.toReal_add hfour hfour, ENNReal.toReal_inv]⟩
  have hProd : MemLp (fun ω => U ω i * V ω j) 2 μ := hU.fun_mul hV
  have hUmean : MemLp (μ[fun ω => U ω i | H]) 4 μ := hU.condExp (by norm_num)
  have hVmean : MemLp (μ[fun ω => V ω j | H]) 4 μ := hV.condExp (by norm_num)
  have hRaw : MemLp (μ[fun ω => U ω i * V ω j | H]) 2 μ := hProd.condExp (by norm_num)
  exact hRaw.sub (hUmean.mul hVmean)

/-- Square-integrable entries give an integrable squared Frobenius norm and
a square-integrable Frobenius norm. -/
theorem covariance_frob_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {k n : ℕ} {M : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hM : ∀ i j, MemLp (fun ω => M ω i j) 2 μ) :
    Integrable (fun ω => frobNormSq (M ω)) μ ∧ MemLp (fun ω => frobNorm (M ω)) 2 μ := by
  have hSq : Integrable (fun ω => frobNormSq (M ω)) μ := by
    unfold frobNormSq
    exact integrable_finsetSum (μ := μ) (Finset.univ : Finset (Fin k)) fun i _ =>
      integrable_finsetSum (μ := μ) (Finset.univ : Finset (Fin n)) fun j _ => (hM i j).integrable_sq
  have hStrong : AEStronglyMeasurable (fun ω => frobNorm (M ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hSq.aestronglyMeasurable
  refine ⟨hSq, (memLp_two_iff_integrable_sq hStrong).mpr ?_⟩
  simpa only [frobNorm_sq] using hSq

/-- The source, channel and cross-covariance bracket terms and the product of
the source and channel-deficit Frobenius norms are integrable for clipped codes. -/
theorem dualSnrCovariance_integrability {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (t s : ℝ) :
    let μ := dualSnrMeasure code
    Integrable (fun ω => (dualSnrSourceCovariance code t s ω).trace) μ ∧
    Integrable (fun ω => frobNormSq (dualSnrSourceCovariance code t s ω)) μ ∧
    Integrable (fun ω => frobNormSq (dualSnrChannelCovariance code t s ω)) μ ∧
    Integrable (fun ω => frobNormSq (dualSnrCrossCovariance code t s ω)) μ ∧
    Integrable (fun ω => frobNormSq ((1 + s) • dualSnrChannelCovariance code t s ω - 1)) μ ∧
    Integrable (fun ω => frobNorm (dualSnrSourceCovariance code t s ω) *
      frobNorm ((1 + s) • dualSnrChannelCovariance code t s ω - 1)) μ := by
  intro μ
  let H := dualSnrSigma code t s
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hG := dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num)
  have hA (i j : Fin k) : MemLp (fun ω => dualSnrSourceCovariance code t s ω i j) 2 μ :=
    conditionalCrossCovariance_entry_memLp H i j (hS i) (hS j)
  have hB (i j : Fin n) : MemLp (fun ω => dualSnrChannelCovariance code t s ω i j) 2 μ :=
    conditionalCrossCovariance_entry_memLp H i j (hG i) (hG j)
  have hC (i : Fin k) (j : Fin n) : MemLp (fun ω => dualSnrCrossCovariance code t s ω i j) 2 μ :=
    conditionalCrossCovariance_entry_memLp H i j (hS i) (hG j)
  have hDev (i j : Fin n) : MemLp (fun ω =>
      ((1 + s) • dualSnrChannelCovariance code t s ω - 1) i j) 2 μ :=
    ((hB i j).const_smul (1 + s)).sub (memLp_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
  obtain ⟨hAint, hAnorm⟩ := covariance_frob_memLp hA
  obtain ⟨hDevint, hDevnorm⟩ := covariance_frob_memLp hDev
  have hTrace : Integrable (fun ω => (dualSnrSourceCovariance code t s ω).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ => (hA i i).integrable (by norm_num)
  exact ⟨hTrace, hAint, (covariance_frob_memLp hB).1, (covariance_frob_memLp hC).1,
    hDevint, hAnorm.integrable_mul hDevnorm⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
