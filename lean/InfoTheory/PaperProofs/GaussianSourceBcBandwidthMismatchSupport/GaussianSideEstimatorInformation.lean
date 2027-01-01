import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianProductObservation

/-! Source-information bounds after subtracting a side-information estimate. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_smul)
open InfoTheory.PaperProofs.GaussianDhtAffineBridge (klDiv_common_marginal_eq_lintegral)

/-- A source estimate of per-coordinate error at most D bounds the
additional information of a Gaussian source observation at SNR t
by (k/2) log(1+tD). The observed source is expressed after subtracting
the side-information estimate. -/
theorem gaussianSideEstimator_information_le {B : Type*} [MeasurableSpace B] {k : ℕ}
    (J : Measure ((Fin k → ℝ) × B)) [IsProbabilityMeasure J]
    {est : B → Fin k → ℝ} (hEst : Measurable est) {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hErr : Integrable (fun p => sqn (p.1 - est p.2)) J)
    (hD₀ : (∫ p, sqn (p.1 - est p.2) ∂J) ≤ (k : ℝ) * D) :
    let u (p : (Fin k → ℝ) × B) := sqrt t • (p.1 - est p.2)
    let κ := gaussianShiftKernel u ((measurable_const_smul (sqrt t)).comp (measurable_fst.sub (hEst.comp measurable_snd))) 1
    let e : (((Fin k → ℝ) × B) × (Fin k → ℝ)) ≃ᵐ ((Fin k → ℝ) × (B × (Fin k → ℝ))) :=
      MeasurableEquiv.prodAssoc
    let H := (J ⊗ₘ κ).map e
    klDiv H (H.fst.prod H.snd) ≤ klDiv J (J.fst.prod J.snd) +
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 + t * D)) := by
  intro u κ e H
  let V := 1 + t * D
  let Q := awgnNoise k V
  let R := J.fst.prod J.snd
  let ξ := Kernel.const ((Fin k → ℝ) × B) Q
  have hV : 0 < V := by dsimp [V]; positivity
  have hu : Measurable u := (measurable_const_smul (sqrt t)).comp (measurable_fst.sub (hEst.comp measurable_snd))
  have hEnergy : Integrable (fun p => sqn (u p)) J := by
    simpa only [u, sqn_smul, sq_sqrt ht] using hErr.const_mul t
  have hBudget : (∫ p, sqn (u p) ∂J) + (k : ℝ) ≤ (k : ℝ) * V := by
    simp_rw [u, sqn_smul, sq_sqrt ht, integral_const_mul, V]
    nlinarith only [mul_le_mul_of_nonneg_left hD₀ ht]
  let L (p : (Fin k → ℝ) × B) :=
    ((k : ℝ) * log V + (sqn (u p) + (k : ℝ)) / V - (k : ℝ)) / 2
  have hVal (p : (Fin k → ℝ) × B) : klDiv (κ p) Q = ENNReal.ofReal (L p) ∧ 0 ≤ L p := by
    have hκ : κ p = (awgnNoise k 1).map (fun z => u p + z) := gaussianShiftKernel_apply u hu 1 p
    obtain ⟨hF, hValue⟩ := gaussianShift_klDiv (u p) (by norm_num : (0 : ℝ) < 1) hV
    rw [hκ]
    have hL : (klDiv ((awgnNoise k 1).map (fun z => u p + z)) Q).toReal = L p := by
      simp only [div_one, mul_one] at hValue
      unfold L Q
      linarith only [hValue]
    refine ⟨?_, hL ▸ ENNReal.toReal_nonneg⟩
    rw [← ENNReal.ofReal_toReal hF, hL]
  have hLInt : Integrable L J :=
    ((integrable_const _).add ((hEnergy.add (integrable_const _)).div_const _)).sub
      (integrable_const _) |>.div_const _
  have hLBound : (∫ p, L p ∂J) ≤ (k : ℝ) / 2 * log V := by
    have hDiv := (div_le_iff₀ hV).mpr hBudget
    let A : (Fin k → ℝ) × B → ℝ := fun p => (sqn (u p) + (k : ℝ)) / V
    let C : (Fin k → ℝ) × B → ℝ := fun _ => (k : ℝ) * log V
    let E : (Fin k → ℝ) × B → ℝ := fun _ => (k : ℝ)
    have hA : Integrable A J := (hEnergy.add (integrable_const _)).div_const _
    have hC : Integrable C J := integrable_const _
    have hE : Integrable E J := integrable_const _
    have hIntA : (∫ p, A p ∂J) = ((∫ p, sqn (u p) ∂J) + (k : ℝ)) / V := by
      unfold A
      rw [integral_div]
      have hSum := integral_add hEnergy (integrable_const (μ := J) (k : ℝ))
      change (∫ p, sqn (u p) + (k : ℝ) ∂J) = _ at hSum
      rw [hSum, integral_const, probReal_univ, one_smul]
    change (∫ p, (C p + A p - E p) / 2 ∂J) ≤ _
    rw [integral_div]
    change (∫ p, ((C + A) - E) p ∂J) / 2 ≤ _
    rw [integral_sub' (hC.add hA) hE, integral_add' hC hA, hIntA]
    simp only [C, E, integral_const, probReal_univ, one_smul]
    linarith only [hDiv]
  have hExtra : klDiv (J ⊗ₘ κ) (J ⊗ₘ ξ) ≤ ENNReal.ofReal ((k : ℝ) / 2 * log V) := by
    rw [klDiv_common_marginal_eq_lintegral]
    simp_rw [ξ, Kernel.const_apply, fun p => (hVal p).1]
    rw [← ofReal_integral_eq_lintegral_ofReal hLInt (ae_of_all _ fun p => (hVal p).2)]
    exact ENNReal.ofReal_le_ofReal hLBound
  have hJ : H.fst = J.fst := by
    unfold H Measure.fst
    rw [Measure.map_map measurable_fst e.measurable]
    change (J ⊗ₘ κ).map (Prod.fst ∘ Prod.fst) = J.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst]
    change ((J ⊗ₘ κ).fst).map Prod.fst = J.map Prod.fst
    rw [Measure.fst_compProd]
  have hRef : (R ⊗ₘ ξ).map e = J.fst.prod (J.snd.prod Q) := by
    rw [show R ⊗ₘ ξ = R.prod Q from Measure.compProd_const]
    exact (measurePreserving_prodAssoc J.fst J.snd Q).map_eq
  haveI : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hComp : klDiv H ((R ⊗ₘ ξ).map e) ≤ klDiv (J ⊗ₘ κ) (R ⊗ₘ ξ) :=
    klDiv_map_le (J ⊗ₘ κ) (R ⊗ₘ ξ) e.measurable
  rw [hRef, ← hJ, klDiv_compProd_eq_add] at hComp
  exact (jointInformation_le_independentReference H (J.snd.prod Q)).trans
    (hComp.trans (add_le_add le_rfl hExtra))

/-- The same information inequality for the unshifted observation T_t.
Subtracting the known estimate is an invertible change of coordinates
of the joint side and Gaussian observations. -/
theorem gaussianSideEstimator_unshifted_information_le {B : Type*} [MeasurableSpace B] {k : ℕ}
    (J : Measure ((Fin k → ℝ) × B)) [IsProbabilityMeasure J]
    {est : B → Fin k → ℝ} (hEst : Measurable est) {t D : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D)
    (hErr : Integrable (fun p => sqn (p.1 - est p.2)) J)
    (hD₀ : (∫ p, sqn (p.1 - est p.2) ∂J) ≤ (k : ℝ) * D) :
    let H := (gaussianObservationJoint J (fun p => sqrt t • p.1) 1).map
      (MeasurableEquiv.prodAssoc : (((Fin k → ℝ) × B) × (Fin k → ℝ)) ≃ᵐ _)
    klDiv H (H.fst.prod H.snd) ≤ klDiv J (J.fst.prod J.snd) +
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 + t * D)) := by
  intro H
  let v (p : (Fin k → ℝ) × B) := sqrt t • p.1
  let u (p : (Fin k → ℝ) × B) := sqrt t • (p.1 - est p.2)
  let e : (((Fin k → ℝ) × B) × (Fin k → ℝ)) ≃ᵐ ((Fin k → ℝ) × (B × (Fin k → ℝ))) :=
    MeasurableEquiv.prodAssoc
  let K := (gaussianObservationJoint J u 1).map e
  let shift : B × (Fin k → ℝ) ≃ᵐ B × (Fin k → ℝ) :=
    { toFun := fun p => (p.1, p.2 - sqrt t • est p.1)
      invFun := fun p => (p.1, p.2 + sqrt t • est p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := measurable_fst.prodMk
        (measurable_snd.sub ((measurable_const_smul (sqrt t)).comp (hEst.comp measurable_fst)))
      measurable_invFun := measurable_fst.prodMk
        (measurable_snd.add ((measurable_const_smul (sqrt t)).comp (hEst.comp measurable_fst))) }
  let F := (MeasurableEquiv.refl (Fin k → ℝ)).prodCongr shift
  have hv : Measurable v := (measurable_const_smul (sqrt t)).comp measurable_fst
  have hu : Measurable u := (measurable_const_smul (sqrt t)).comp (measurable_fst.sub (hEst.comp measurable_snd))
  let fv (p : ((Fin k → ℝ) × B) × (Fin k → ℝ)) := (p.1, v p.1 + p.2)
  let fu (p : ((Fin k → ℝ) × B) × (Fin k → ℝ)) := (p.1, u p.1 + p.2)
  have hfv : Measurable fv := measurable_fst.prodMk ((hv.comp measurable_fst).add measurable_snd)
  have hfu : Measurable fu := measurable_fst.prodMk ((hu.comp measurable_fst).add measurable_snd)
  have hTransport : H.map F = K := by
    change (((J.prod (awgnNoise k 1)).map fv).map e).map F = ((J.prod (awgnNoise k 1)).map fu).map e
    rw [Measure.map_map e.measurable hfv, Measure.map_map e.measurable hfu,
      Measure.map_map F.measurable (e.measurable.comp hfv)]
    congr 1
    funext p
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · change (sqrt t • p.1.1 + p.2) - sqrt t • est p.1.2 =
          sqrt t • (p.1.1 - est p.1.2) + p.2
        rw [smul_sub]
        abel
  have hFst : K.fst = H.fst := by
    unfold Measure.fst
    rw [← hTransport, Measure.map_map measurable_fst F.measurable]
    rfl
  have hSnd : K.snd = H.snd.map shift := by
    unfold Measure.snd
    rw [← hTransport, Measure.map_map measurable_snd F.measurable,
      Measure.map_map shift.measurable measurable_snd]
    rfl
  have hJoint : IsProbabilityMeasure ((J.prod (awgnNoise k 1)).map fv) :=
    (Measure.isProbabilityMeasure_map_iff hfv.aemeasurable).mpr inferInstance
  have hH : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr hJoint
  have hRef : (H.fst.prod H.snd).map F = K.fst.prod K.snd := by
    change (H.fst.prod H.snd).map (Prod.map id shift) = _
    rw [← Measure.map_prod_map H.fst H.snd measurable_id shift.measurable, Measure.map_id,
      ← hFst, ← hSnd]
  have hKBound := gaussianSideEstimator_information_le J hEst ht hD hErr hD₀
  have hShift : J ⊗ₘ gaussianShiftKernel u hu 1 = gaussianObservationJoint J u 1 :=
    gaussianShiftKernel_compProd_eq_gaussianObservation J hu 1
  dsimp only at hKBound
  rw [hShift] at hKBound
  have hInvariant := GaussianDhtAffineBridge.klDiv_map_measurableEquiv H (H.fst.prod H.snd) F
  rw [hTransport, hRef] at hInvariant
  rw [← hInvariant]
  exact hKBound

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
