import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzFiniteCodes
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationScaling

/-! The normalized physical analog observation has the iid scalar Wyner--Ziv pair law. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

def gaussianWzAnalogPairLaw (N : ℝ≥0) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 N)).map (fun z : ℝ × ℝ => (z.1, z.1 + z.2))

instance (N : ℝ≥0) : IsProbabilityMeasure (gaussianWzAnalogPairLaw N) := by
  unfold gaussianWzAnalogPairLaw
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.prodMk (measurable_fst.add measurable_snd)).aemeasurable)).2 inferInstance

/-- The quantized normalized analog pair gives precisely the finite
source law used in the scalar test-channel proof. -/
theorem gaussianWzAnalogPair_quantized_law (N : ℝ≥0) (j : ℕ) :
    (gaussianWzAnalogPairLaw N).map
      (fun z => (gaussianWzGridQuantize j z.1, gaussianWzGridQuantize j z.2)) =
        toMeasure (gaussianWzFiniteSource N j) := by
  have hQ : Measurable (fun z : ℝ × ℝ =>
      (gaussianWzGridQuantize j z.1, gaussianWzGridQuantize j z.2)) :=
    ((gaussianWzGridQuantize_measurable j).comp measurable_fst).prodMk
      ((gaussianWzGridQuantize_measurable j).comp measurable_snd)
  have hPair : Measurable (fun z : ℝ × ℝ => (z.1, z.1 + z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  unfold gaussianWzAnalogPairLaw gaussianWzFiniteSource gaussianWzMeasuredPrior
  rw [cascade_toMeasure_finiteLaw, Measure.map_map hQ hPair]
  rfl

/-- Dividing the physical analog output by the positive channel amplitude
gives the independent-coordinate real source and side-observation law. -/
theorem gaussianWz_physicalAnalogPairLaw (k : ℕ) {P N : ℝ} (hP : 0 < P) (hN : 0 ≤ N) :
    ((awgnNoise k 1).prod (awgnNoise k N)).map
      (fun z i => (z.1 i, (Real.sqrt P * z.1 i + z.2 i) / Real.sqrt P)) =
      Measure.pi (fun _ : Fin k => gaussianWzAnalogPairLaw (N / P).toNNReal) := by
  let ν := (N / P).toNNReal
  let a := (Real.sqrt P)⁻¹
  let σ (z : (Fin k → ℝ) × (Fin k → ℝ)) := (z.1, a • z.2)
  let f (z : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) := (z.1 i, z.1 i + z.2 i)
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm
  let g (z : ℝ × ℝ) := (z.1, z.1 + z.2)
  have ha := Real.sqrt_pos.mpr hP
  have hσ : MeasurePreserving σ ((awgnNoise k 1).prod (awgnNoise k N))
      ((awgnNoise k 1).prod (awgnNoise k (N / P))) := by
    refine (MeasurePreserving.id (awgnNoise k 1)).prod ⟨measurable_const_smul _, ?_⟩
    rw [GaussianIcWeakGainSumrate.noise_scale a hN]
    simp only [a, inv_pow, Real.sq_sqrt hP.le, div_eq_mul_inv, mul_comm]
  have hg : Measurable g := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hf : Measurable f := measurable_pi_iff.mpr fun i => by
    have hEval : Measurable (fun z : (Fin k → ℝ) × (Fin k → ℝ) => (z.1 i, z.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact hg.comp hEval
  have hMap : (fun (z : (Fin k → ℝ) × (Fin k → ℝ)) i =>
      (z.1 i, (Real.sqrt P * z.1 i + z.2 i) / Real.sqrt P)) = f ∘ σ := by
    funext z i
    congr 1
    change _ = z.1 i + a * z.2 i
    dsimp only [a]
    field_simp [ha.ne']
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 ν)).symm
  have hF : f = (fun z i => g (z i)) ∘ e := rfl
  have hPi : Measurable (fun (z : Fin k → ℝ × ℝ) i => g (z i)) :=
    measurable_pi_iff.mpr fun i => hg.comp (measurable_pi_apply i)
  have hEMap : (((awgnNoise k 1).prod (awgnNoise k (N / P))).map e) =
      Measure.pi (fun _ : Fin k => (gaussianReal 0 1).prod (gaussianReal 0 ν)) := he.map_eq
  rw [hMap, ← Measure.map_map hf hσ.measurable, hσ.map_eq, hF,
    ← Measure.map_map hPi e.measurable, hEMap]
  exact Measure.pi_map_pi (fun _ : Fin k => hg.aemeasurable)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
