import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridCodingModel
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ReadoutRegression

/-! Gaussian quantizer noise is independent of the source and the other auxiliary. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters

private def noiseReadout (i : Fin 2) : Matrix (Fin 1) (Fin 5) ℝ :=
  fun _ k => if k = ![2, 3] i then 1 else 0

private theorem mul_transpose_noiseReadout {m : Type*} (P : Matrix m (Fin 5) ℝ)
    (i : Fin 2) (j : m) : (P * (noiseReadout i)ᵀ) j 0 = P j (![2, 3] i) := by
  simp [Matrix.mul_apply, noiseReadout, Finset.sum_ite_eq']

private theorem noiseReadout_eval (i : Fin 2) (z : HybridSample) :
    gaussianReadouts (noiseReadout i) z 0 = z (![2, 3] i) := by
  rw [gaussianReadouts_eval]
  simp [noiseReadout, Finset.sum_ite_eq']

private theorem noiseReadout_law (i : Fin 2) :
    (stdGaussian HybridSample).map (fun z => z (![2, 3] i)) = gaussianReal 0 1 := by
  simp_rw [← noiseReadout_eval]
  rw [gaussian_readout_scalar_law]
  have h : (noiseReadout i * (noiseReadout i)ᵀ) 0 0 = 1 := by
    simp [Matrix.mul_apply, noiseReadout, Finset.sum_ite_eq']
  rw [h]
  rfl

private theorem choose_aux_row (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    (hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
      (s.digital 0) (s.digital 1)) i.castSucc =
      (hybridObservationRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)) i.castSucc := by
  have h :
      hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) (s.digital 0) (s.digital 1) =
        !![1, 0, 0; 0, 1, 0; s.digital 0, s.digital 1, 1] *
          hybridObservationRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1) := rfl
  funext j
  fin_cases i <;> simp [h, Matrix.mul_apply, Fin.sum_univ_three]

private theorem other_aux_noise_coefficient (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    (hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
      (s.digital 0) (s.digital 1)) (1 - i).castSucc (![2, 3] i) = 0 := by
  rw [choose_aux_row s ρ (1 - i)]
  fin_cases i <;> simp [hybridObservationRows, hybridNoiseRows, hybridModeRows,
    Matrix.mul_apply, Fin.sum_univ_two]

private theorem source_noise_coefficient (ρ : ℝ) (j i : Fin 2) :
    (modeRotation * hybridModeRows ρ) j (![2, 3] i) = 0 := by
  fin_cases j <;> fin_cases i <;>
    simp [modeRotation, hybridModeRows, Matrix.mul_apply, Fin.sum_univ_two]

theorem noise_independent_source_and_other (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    IndepFun (fun z : HybridSample => (s.aux ρ (1 - i) z, source ρ z i))
      (fun z => z (![2, 3] i)) (stdGaussian HybridSample) := by
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
    (s.digital 0) (s.digital 1)
  let S := modeRotation * hybridModeRows ρ
  let P : Matrix (Fin 2) (Fin 5) ℝ := fun j k =>
    if j = 0 then O (1 - i).castSucc k else S i k
  have hOrth : P * (noiseReadout i)ᵀ = 0 := by
    ext j k
    fin_cases k
    change (P * (noiseReadout i)ᵀ) j 0 = 0
    rw [mul_transpose_noiseReadout]
    change (if j = 0 then O (1 - i).castSucc (![2, 3] i) else S i (![2, 3] i)) = 0
    split
    · exact other_aux_noise_coefficient s ρ i
    · exact source_noise_coefficient ρ i i
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h := (gaussianReadouts_independent P (noiseReadout i) hOrth).comp
    e.measurable (measurable_pi_apply 0)
  have hP : e ∘ gaussianReadouts P = fun z => (s.aux ρ (1 - i) z, source ρ z i) := rfl
  rw [hP] at h
  simpa only [Function.comp_def, noiseReadout_eval] using h

def sourceAuxRegression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    GaussianScalarRegression (stdGaussian HybridSample)
      (fun z => (s.aux ρ (1 - i) z, source ρ z i)) (s.aux ρ i) where
  mean := fun p => Real.sqrt (s.q i) * p.2
  noise := fun z => z (![2, 3] i)
  variance := 1
  variance_pos := zero_lt_one
  measurable_mean := measurable_const.mul measurable_snd
  measurable_noise := (measurable_pi_apply (![2, 3] i)).comp (WithLp.measurable_ofLp 2 _)
  independent_noise := noise_independent_source_and_other s ρ i
  noise_law := by simpa only [Real.toNNReal_one] using noiseReadout_law i
  mean_memLp := by
    simpa only [Function.comp_def, source] using
      (((gaussianReadouts_gaussian (modeRotation * hybridModeRows ρ)).eval i).memLp_two.const_mul
        (Real.sqrt (s.q i)))
  observation := by
    funext z
    exact s.aux_eq ρ i z

theorem noise_independent_source_pair (ρ : ℝ) (i : Fin 2) :
    IndepFun (fun z : HybridSample => (source ρ z 0, source ρ z 1))
      (fun z => z (![2, 3] i)) (stdGaussian HybridSample) := by
  let S := modeRotation * hybridModeRows ρ
  have hOrth : S * (noiseReadout i)ᵀ = 0 := by
    ext j k
    fin_cases k
    change (S * (noiseReadout i)ᵀ) j 0 = 0
    rw [mul_transpose_noiseReadout]
    exact source_noise_coefficient ρ j i
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have h := (gaussianReadouts_independent S (noiseReadout i) hOrth).comp
    e.measurable (measurable_pi_apply 0)
  change IndepFun (fun z : HybridSample => (source ρ z 0, source ρ z 1))
    (fun z => gaussianReadouts (noiseReadout i) z 0) (stdGaussian HybridSample) at h
  simpa only [noiseReadout_eval] using h

def sourcePairAuxRegression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    GaussianScalarRegression (stdGaussian HybridSample)
      (fun z => (source ρ z 0, source ρ z 1)) (s.aux ρ i) where
  mean := fun p => Real.sqrt (s.q i) * (![p.1, p.2] i)
  noise := fun z => z (![2, 3] i)
  variance := 1
  variance_pos := zero_lt_one
  measurable_mean := by fin_cases i <;> exact measurable_const.mul (by fun_prop)
  measurable_noise := (measurable_pi_apply (![2, 3] i)).comp (WithLp.measurable_ofLp 2 _)
  independent_noise := noise_independent_source_pair ρ i
  noise_law := by simpa only [Real.toNNReal_one] using noiseReadout_law i
  mean_memLp := by
    have h := ((gaussianReadouts_gaussian (modeRotation * hybridModeRows ρ)).eval i).memLp_two
    fin_cases i <;> exact h.const_mul _
  observation := by
    funext z
    fin_cases i <;> exact s.aux_eq ρ _ z

theorem noise_independent_source_pair_and_other (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    IndepFun (fun z : HybridSample => (s.aux ρ (1 - i) z, source ρ z 0, source ρ z 1))
      (fun z => z (![2, 3] i)) (stdGaussian HybridSample) := by
  let O := hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
    (s.digital 0) (s.digital 1)
  let S := modeRotation * hybridModeRows ρ
  let P : Matrix (Fin 3) (Fin 5) ℝ := fun j k =>
    ![O (1 - i).castSucc k, S 0 k, S 1 k] j
  have hOrth : P * (noiseReadout i)ᵀ = 0 := by
    ext j k
    fin_cases k
    change (P * (noiseReadout i)ᵀ) j 0 = 0
    rw [mul_transpose_noiseReadout]
    change ![O (1 - i).castSucc (![2, 3] i), S 0 (![2, 3] i), S 1 (![2, 3] i)] j = 0
    have hAux := other_aux_noise_coefficient s ρ i
    change O (1 - i).castSucc (![2, 3] i) = 0 at hAux
    have hFirst := source_noise_coefficient ρ 0 i
    have hSecond := source_noise_coefficient ρ 1 i
    change S 0 (![2, 3] i) = 0 at hFirst
    change S 1 (![2, 3] i) = 0 at hSecond
    rw [hAux, hFirst, hSecond]
    fin_cases j <;> rfl
  let e : (Fin 3 → ℝ) → ℝ × (ℝ × ℝ) := fun x => (x 0, x 1, x 2)
  have he : Measurable e := (measurable_pi_apply 0).prodMk
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have h := (gaussianReadouts_independent P (noiseReadout i) hOrth).comp he (measurable_pi_apply 0)
  change IndepFun (fun z : HybridSample => (s.aux ρ (1 - i) z, source ρ z 0, source ρ z 1))
    (fun z => gaussianReadouts (noiseReadout i) z 0) (stdGaussian HybridSample) at h
  simpa only [noiseReadout_eval] using h

def sourcePairOtherAuxRegression (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) :
    GaussianScalarRegression (stdGaussian HybridSample)
      (fun z => (s.aux ρ (1 - i) z, source ρ z 0, source ρ z 1)) (s.aux ρ i) where
  mean := fun p => Real.sqrt (s.q i) * (![p.2.1, p.2.2] i)
  noise := fun z => z (![2, 3] i)
  variance := 1
  variance_pos := zero_lt_one
  measurable_mean := by fin_cases i <;> exact measurable_const.mul (by fun_prop)
  measurable_noise := (measurable_pi_apply (![2, 3] i)).comp (WithLp.measurable_ofLp 2 _)
  independent_noise := noise_independent_source_pair_and_other s ρ i
  noise_law := by simpa only [Real.toNNReal_one] using noiseReadout_law i
  mean_memLp := by
    have h := ((gaussianReadouts_gaussian (modeRotation * hybridModeRows ρ)).eval i).memLp_two
    fin_cases i <;> exact h.const_mul _
  observation := by
    funext z
    fin_cases i <;> exact s.aux_eq ρ _ z

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality.GaussianHybridParameters
