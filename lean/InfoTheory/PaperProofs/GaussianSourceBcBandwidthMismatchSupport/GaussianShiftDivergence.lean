import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-! Relative entropy for a translated isotropic Gaussian. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (HasDens gd gd_eq gd_pos gd_nice kl_dens pk sqn noise_eq noise_dens noise_sqn noise_second noise_entropy
    push_integral push_integrable h0)

/-- The Gaussian shift has its usual translated density. -/
theorem gaussianShift_hasDens {n : ℕ} (u : Fin n → ℝ) {N : ℝ} (hN : 0 < N) :
    HasDens volume ((awgnNoise n N).map (fun z => u + z)) (fun y => gd N (y - u)) := by
  have hG := noise_dens (n := n) hN
  have hAdd : Measurable (fun z : Fin n → ℝ => u + z) := measurable_const.add measurable_id
  have hSub : Measurable (fun y : Fin n → ℝ => y - u) := measurable_id.sub measurable_const
  have hM : Measurable (fun y => gd N (y - u)) := hG.meas.comp hSub
  refine ⟨hM, fun _ => gd_pos hN _, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let shift (z : Fin n → ℝ) := u + z
  have hF : Measurable (f ∘ shift) := hf.comp hAdd
  rw [lintegral_map hf hAdd, noise_eq hN]
  change (∫⁻ z, (f ∘ shift) z ∂volume.withDensity (fun z => ENNReal.ofReal (gd N z))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hG.meas.ennreal_ofReal hF,
    lintegral_withDensity_eq_lintegral_mul _ hM.ennreal_ofReal hf]
  let L (z : Fin n → ℝ) := ENNReal.ofReal (gd N z) * f (u + z)
  change (∫⁻ z, L z) = _
  refine (lintegral_add_left_eq_self L (-u)).symm.trans (lintegral_congr fun y => ?_)
  simp only [L, Pi.mul_apply]
  rw [← add_assoc, add_neg_cancel, zero_add, sub_eq_add_neg, add_comm (-u) y]

/-- Twice the divergence between a translated Gaussian and an isotropic
reference Gaussian is its log variance ratio plus its normalized energy
excess. -/
theorem gaussianShift_klDiv {n : ℕ} (u : Fin n → ℝ) {N V : ℝ} (hN : 0 < N) (hV : 0 < V) :
    let P := (awgnNoise n N).map (fun z => u + z)
    let K := klDiv P (awgnNoise n V)
    K ≠ ∞ ∧ 2 * K.toReal =
      (n : ℝ) * log (V / N) + (sqn u + (n : ℝ) * N) / V - (n : ℝ) := by
  intro P K
  let ν := awgnNoise n N
  let f (z : Fin n → ℝ) := u + z
  have hf : Measurable f := measurable_const.add measurable_id
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hDens := gaussianShift_hasDens u hN
  have hNoise : MeasurePreserving (fun y : Fin n → ℝ => y - u) P ν := by
    have hMap : (fun y : Fin n → ℝ => y - u) ∘ f = id := by funext z; simp [f, add_comm u]
    have hSub : Measurable (fun y : Fin n → ℝ => y - u) := measurable_id.sub measurable_const
    refine ⟨hSub, ?_⟩
    change (ν.map f).map (fun y => y - u) = ν
    rw [Measure.map_map hSub hf, hMap, Measure.map_id]
  have hν : Integrable (fun x => vecNormSq x) ν := noise_sqn N
  have hMu : Integrable sqn P := by
    change Integrable sqn (ν.map f)
    rw [integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable hf.aemeasurable]
    refine ((integrable_const (2 * sqn u)).add (hν.const_mul 2)).mono'
      (GaussianIcWeakGainSumrate.measurable_sqn.comp hf).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖sqn (u + z)‖ ≤ 2 * sqn u + 2 * vecNormSq z
    rw [Real.norm_of_nonneg (GaussianIcWeakGainSumrate.sqn_nonneg _)]
    exact GaussianIcWeakGainSumrate.sqn_add_le u z
  have hEnergy : (∫ y, sqn y ∂P) = sqn u + (n : ℝ) * N := by
    change (∫ y, sqn y ∂ν.map f) = _
    rw [integral_map hf.aemeasurable GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable]
    change (∫ z, vecNormSq (u + id z) ∂ν) = _
    rw [integral_vecNormSq_add_of_independent (X := fun _ => u) (Z := id)
      measurable_const measurable_id (indepFun_const_left u id) (integrable_const _) hν
      (awgnNoise_integral_coord N)]
    simp only [id_eq, integral_const, probReal_univ, one_smul]
    exact congrArg (sqn u + ·) (noise_second hN.le)
  have hKL := kl_dens hDens (noise_dens (n := n) hV)
    (hNoise.integrable_comp_of_integrable ((gd_nice hN).integrable (noise_sqn N)))
    ((gd_nice hV).integrable hMu)
  have hRef : (∫ y, log (gd V y) ∂P) = pk n V - (sqn u + (n : ℝ) * N) / (2 * V) := by
    simp_rw [gd_eq hV, log_exp]
    rw [integral_sub (integrable_const _) (hMu.div_const _), integral_div, hEnergy]
    simp
  have hOriginal : (∫ y, log (gd N (y - u)) ∂P) = -h0 n N :=
    (push_integral hNoise.measurable hNoise.map_eq (gd_nice hN).meas.log).trans (noise_entropy hN)
  refine ⟨hKL.1, ?_⟩
  change 2 * (klDiv P (awgnNoise n V)).toReal = _
  rw [hKL.2, hOriginal, hRef, h0, pk,
    log_mul (by positivity : 2 * π ≠ 0) hN.ne',
    log_mul (by positivity : 2 * π ≠ 0) hV.ne', log_div hV.ne' hN.ne']
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
