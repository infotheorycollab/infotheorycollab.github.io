import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceEntropy
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianHyperplanes
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.Group.Matrix
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-! Finite source information bounds the expected log determinant of a Gaussian source posterior. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (sqn sqn_nonneg measurable_sqn noise_sqn noise_second)

/-- For a standard Gaussian source, the posterior log determinant is
integrable and its mean is at least minus twice the mutual information.
The covariance field may be any measurable version of the posterior covariance. -/
theorem gaussian_source_expected_logDet_ge_neg_information {B : Type*} [MeasurableSpace B] {k : ℕ}
    (ν : Measure B) [IsProbabilityMeasure ν] (K : Kernel B (Fin k → ℝ)) [IsMarkovKernel K]
    (hSource : (ν ⊗ₘ K).snd = awgnNoise k 1)
    (hFin : klDiv (ν ⊗ₘ K) (ν.prod (awgnNoise k 1)) ≠ ∞)
    {A : B → Matrix (Fin k) (Fin k) ℝ} (hAm : ∀ i j, Measurable (fun y => A y i j))
    (hA : ∀ᵐ y ∂ν, ∀ i j : Fin k,
      A y i j = cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; K y]) :
    (∀ᵐ y ∂ν, (A y).PosDef) ∧ Integrable (fun y => Real.log (A y).det) ν ∧
      -2 * (klDiv (ν ⊗ₘ K) (ν.prod (awgnNoise k 1))).toReal ≤ ∫ y, Real.log (A y).det ∂ν := by
  let P := awgnNoise k 1
  let e (y : B) := ∫ x, sqn x ∂K y
  let I (y : B) := (klDiv (K y) P).toReal
  let Z (y : B) := Real.log (A y).det
  have hRel : klDiv (ν ⊗ₘ K) (ν.prod P) = ∫⁻ y, klDiv (K y) P ∂ν := by
    have h := GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral K (Kernel.const B P) ν
    simpa only [Measure.compProd_const, Kernel.const_apply] using h
  have hKMeas : Measurable (fun y => klDiv (K y) P) := by
    simpa only [Kernel.const_apply] using
      (GaussianDhtAffineBridge.measurable_conditional_kl K (Kernel.const B P))
  have hLin : (∫⁻ y, klDiv (K y) P ∂ν) ≠ ∞ := hRel ▸ hFin
  have hKFin : ∀ᵐ y ∂ν, klDiv (K y) P ≠ ∞ := (ae_lt_top hKMeas hLin).mono fun _ h => h.ne
  have hI : Integrable I ν := integrable_toReal_of_lintegral_ne_top hKMeas.aemeasurable hLin
  have hIVal : (∫ y, I y ∂ν) = (klDiv (ν ⊗ₘ K) (ν.prod P)).toReal := by
    unfold I
    rw [integral_toReal hKMeas.aemeasurable (ae_lt_top hKMeas hLin), hRel]
  have hEJ : Integrable (fun p : B × (Fin k → ℝ) => sqn p.2) (ν ⊗ₘ K) := by
    have h := noise_sqn (n := k) 1
    rw [← hSource] at h
    exact h.comp_measurable measurable_snd
  have hEe : ∀ᵐ y ∂ν, Integrable sqn (K y) :=
    ((Measure.integrable_compProd_iff (by fun_prop :
      AEStronglyMeasurable (fun p : B × (Fin k → ℝ) => sqn p.2) (ν ⊗ₘ K))).mp hEJ).1
  have hE : Integrable e ν := by
    have h := ((Measure.integrable_compProd_iff hEJ.aestronglyMeasurable).mp hEJ).2
    exact h.congr (ae_of_all _ fun y => by
      change (∫ x, ‖sqn x‖ ∂K y) = ∫ x, sqn x ∂K y
      exact integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (sqn_nonneg x)))
  have hEVal : (∫ y, e y ∂ν) = (k : ℝ) := by
    unfold e
    rw [← Measure.integral_compProd hEJ,
      ← integral_map measurable_snd.aemeasurable measurable_sqn.aestronglyMeasurable]
    change (∫ x, sqn x ∂(ν ⊗ₘ K).snd) = _
    rw [hSource, noise_second zero_le_one, mul_one]
  have hZMeas : Measurable Z := by
    have hDet : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) := by fun_prop
    exact Real.measurable_log.comp (hDet.measurable.comp
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hAm i j))
  have hBounds : ∀ᵐ y ∂ν, (A y).PosDef ∧ e y - (k : ℝ) - 2 * I y ≤ Z y ∧ Z y ≤ e y := by
    filter_upwards [hA, hKFin, hEe] with y hCov hk he
    have hX (i : Fin k) : MemLp (fun x : Fin k → ℝ => x i) 2 (K y) := by
      apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
      refine he.mono' ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hP : (A y).PosDef := by
      have hAeq : (show Matrix (Fin k) (Fin k) ℝ from fun i j =>
          cov[fun x : Fin k → ℝ => x i, fun x : Fin k → ℝ => x j; K y]) = A y :=
        Matrix.ext fun i j => (hCov i j).symm
      exact hAeq ▸ covariance_posDef_of_ac_awgnNoise (klDiv_ne_top_iff.mp hk).1 hX
    have hLower := gaussian_kl_ge_covarianceDet (K y) hX hP hCov hk
    have hTrace : (A y).trace ≤ e y := by
      unfold Matrix.trace Matrix.diag e sqn
      rw [integral_finsetSum _ (fun i _ => (hX i).integrable_sq)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hCov, covariance_eq_sub (hX i) (hX i)]
      simpa only [Pi.mul_apply, ← pow_two] using
        sub_le_self (∫ x : Fin k → ℝ, x i * x i ∂K y) (mul_self_nonneg (∫ x : Fin k → ℝ, x i ∂K y))
    have hDet : Real.log (A y).det ≤ (A y).trace := by
      have hLog : Real.log (A y).det = ∑ i, Real.log (hP.isHermitian.eigenvalues i) := by
        rw [hP.isHermitian.det_eq_prod_eigenvalues]
        exact Real.log_prod (s := Finset.univ) (fun i _ => (hP.eigenvalues_pos i).ne')
      rw [hLog, hP.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_le_sum fun i _ =>
        (Real.log_le_sub_one_of_pos (hP.eigenvalues_pos i)).trans (sub_le_self _ zero_le_one)
    exact ⟨hP, by change _ ≤ Real.log (A y).det; linarith only [hLower], hDet.trans hTrace⟩
  have hZ : Integrable Z ν := by
    refine ((hE.add (integrable_const (k : ℝ))).add (hI.const_mul 2)).mono'
      hZMeas.aestronglyMeasurable ?_
    filter_upwards [hBounds] with y ⟨_, hlo, hhi⟩
    have he : 0 ≤ e y := integral_nonneg sqn_nonneg
    have hi : 0 ≤ I y := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    change |Z y| ≤ e y + (k : ℝ) + 2 * I y
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    exact abs_le.mpr ⟨by linarith only [hlo, he], by linarith only [hhi, hi, hk]⟩
  refine ⟨hBounds.mono (fun _ h => h.1), hZ, ?_⟩
  have hInt := integral_mono_ae ((hE.sub (integrable_const (k : ℝ))).sub (hI.const_mul 2))
    hZ (hBounds.mono fun _ h => h.2.1)
  change (∫ y, e y - (k : ℝ) - 2 * I y ∂ν) ≤ ∫ y, Z y ∂ν at hInt
  have hEval₁ : (∫ y, e y - (k : ℝ) ∂ν) = 0 := by
    calc
      _ = (∫ y, e y ∂ν) - ∫ _ : B, (k : ℝ) ∂ν := integral_sub hE (integrable_const _)
      _ = 0 := by simp [hEVal]
  have hEval : (∫ y, e y - (k : ℝ) - 2 * I y ∂ν) = -2 * (∫ y, I y ∂ν) := by
    calc
      _ = (∫ y, e y - (k : ℝ) ∂ν) - ∫ y, 2 * I y ∂ν :=
        integral_sub (hE.sub (integrable_const _)) (hI.const_mul _)
      _ = _ := by rw [hEval₁, integral_const_mul]; ring
  rw [hEval, hIVal] at hInt
  linarith only [hInt]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
