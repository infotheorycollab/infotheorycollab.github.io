import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPathInformationDeficit
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush

/-! Invariance of the additive Gaussian information under rescaling its output. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (noise_scale sqn)

theorem gaussianObservationJoint_map_output_smul {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {u : A → Fin n → ℝ} (hu : Measurable u)
    (a : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    (gaussianObservationJoint μ u N).map (fun p => (p.1, a • p.2)) =
      gaussianObservationJoint μ (fun x => a • u x) (a ^ 2 * N) := by
  let f (p : A × (Fin n → ℝ)) := (p.1, u p.1 + p.2)
  let g (p : A × (Fin n → ℝ)) := (p.1, a • u p.1 + p.2)
  let scale (p : A × (Fin n → ℝ)) := (p.1, a • p.2)
  have hf : Measurable f := measurable_fst.prodMk ((hu.comp measurable_fst).add measurable_snd)
  have hSmul : Measurable (fun z : Fin n → ℝ => a • z) := measurable_const_smul a
  have hg : Measurable g :=
    measurable_fst.prodMk ((hSmul.comp (hu.comp measurable_fst)).add measurable_snd)
  have hscale : Measurable scale := measurable_fst.prodMk (hSmul.comp measurable_snd)
  have hp : MeasurePreserving (fun z : Fin n → ℝ => a • z)
      (awgnNoise n N) (awgnNoise n (a ^ 2 * N)) :=
    ⟨measurable_const_smul _, noise_scale a hN⟩
  have hProd : MeasurePreserving scale (μ.prod (awgnNoise n N)) (μ.prod (awgnNoise n (a ^ 2 * N))) :=
    (MeasurePreserving.id μ).prod hp
  change ((μ.prod (awgnNoise n N)).map f).map scale = (μ.prod (awgnNoise n (a ^ 2 * N))).map g
  rw [Measure.map_map hscale hf, ← hProd.map_eq, Measure.map_map hg hscale]
  congr 1
  funext p
  simp only [f, g, scale, Function.comp_apply, smul_add]

/-- The mutual information of the Gaussian observation is invariant under
any nonzero deterministic output scale. -/
theorem gaussianObservation_jointInformation_rescale {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {u : A → Fin n → ℝ} (hu : Measurable u)
    {a : ℝ} (ha : a ≠ 0) {N : ℝ} (hN : 0 ≤ N) :
    let J := gaussianObservationJoint μ u N
    let P := gaussianObservationJoint μ (fun x => a • u x) (a ^ 2 * N)
    klDiv P (μ.prod P.snd) = klDiv J (μ.prod J.snd) := by
  intro J P
  let s : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.smul₀ a ha
  let e := (MeasurableEquiv.refl A).prodCongr s
  have he : J.map e = P := gaussianObservationJoint_map_output_smul μ hu a hN
  have hJprob : IsProbabilityMeasure J := by
    unfold J gaussianObservationJoint
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk ((hu.comp measurable_fst).add measurable_snd)).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure J := hJprob
  have hSnd : J.snd.map s = P.snd := by
    unfold Measure.snd
    rw [← he, Measure.map_map s.measurable measurable_snd, Measure.map_map measurable_snd e.measurable]
    rfl
  have hProd : (μ.prod J.snd).map e = μ.prod P.snd := by
    have hS : MeasurePreserving s J.snd P.snd := ⟨s.measurable, hSnd⟩
    exact ((MeasurePreserving.id μ).prod hS).map_eq
  rw [← hProd, ← he, GaussianDhtAffineBridge.klDiv_map_measurableEquiv]

set_option maxHeartbeats 400000 in
/-- The finite-SNR entropy deficit bound for the unscaled observation
sqrt(s) times the input plus unit Gaussian noise. -/
theorem gaussianPath_unscaledInformation_deficit {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hμ : Integrable sqn μ)
    (hEnergy : (∫ x, sqn x ∂μ) ≤ (n : ℝ))
    (hFin : klDiv μ (awgnNoise n 1) ≠ ∞) {s : ℝ} (hs : 0 ≤ s) :
    let J := gaussianObservationJoint μ (fun x => sqrt s • x) 1
    let I := klDiv J (μ.prod J.snd)
    I ≠ ∞ ∧ (n : ℝ) * log (1 + s) - 2 * I.toReal ≤
      2 * (klDiv μ (awgnNoise n 1)).toReal + ((n : ℝ) - ∫ x, sqn x ∂μ) := by
  intro J I
  let a := sqrt (s / (1 + s))
  let b := sqrt (1 / (1 + s))
  have hS : 0 < 1 + s := by positivity
  have hb : 0 < b := sqrt_pos.mpr (div_pos one_pos hS)
  have hScale : b * sqrt s = a := by
    dsimp only [a, b]
    rw [← sqrt_mul (div_nonneg zero_le_one hS.le)]
    congr 1
    ring
  have hDrift : (fun x : Fin n → ℝ => b • (sqrt s • x)) = (fun x => a • x) := by
    funext x
    rw [smul_smul, hScale]
  let J' := gaussianObservationJoint μ (fun x => a • x) (b ^ 2)
  have hI : klDiv J' (μ.prod J'.snd) = I := by
    have hMeas : Measurable (fun x : Fin n → ℝ => sqrt s • x) := measurable_const_smul _
    have h := gaussianObservation_jointInformation_rescale μ hMeas hb.ne' (N := 1) zero_le_one
    change (let Q := gaussianObservationJoint μ (fun x => b • (sqrt s • x)) (b ^ 2 * 1)
      klDiv Q (μ.prod Q.snd) = I) at h
    rw [hDrift, mul_one] at h
    exact h
  have hDef := gaussianPath_information_deficit μ hμ hEnergy hFin hs
  have hFinite : klDiv J' (μ.prod J'.snd) ≠ ∞ := hDef.1
  have hBound : (n : ℝ) * log (1 + s) - 2 * (klDiv J' (μ.prod J'.snd)).toReal ≤
      2 * (klDiv μ (awgnNoise n 1)).toReal + ((n : ℝ) - ∫ x, sqn x ∂μ) := hDef.2.2
  rw [hI] at hFinite hBound
  exact ⟨hFinite, hBound⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
