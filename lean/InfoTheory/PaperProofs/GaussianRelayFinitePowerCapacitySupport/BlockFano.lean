import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.NLetterModel
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFano

/-! The average-error Fano step for the Gaussian relay code. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory InfoTheory.Bridge MimoIcConstantDof

variable {n M : ℕ}

/-- Fano's inequality for the actual observation and average decoder error. -/
theorem gaussian_relay_fano (code : RelayCode n M) (hn : 0 < n) (hM : 0 < M) (a b : ℝ) :
    let ν := samplingLaw hn hM
    let msg : SamplingSpace n M → Fin M := fun p ↦ p.2.1
    let yn : SamplingSpace n M → (Fin n → ℝ) :=
      fun p ↦ code.destinationOutput a b (msg p) p.2.2.1 p.2.2.2
    ENNReal.ofReal ((1 - (code.avgError a b).toReal) * Real.log (M : ℝ) - Real.log 2) ≤
      mutualInformation ν msg yn := by
  intro ν msg yn
  let W := (awgnNoise n 1).prod (awgnNoise n 1)
  let ξ := (uniformFin hM).toMeasure
  let μ := ξ.prod W
  let mObs : Fin M × ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℝ :=
    fun p ↦ code.destinationOutput a b p.1 p.2.1 p.2.2
  let J := ν.map (fun p ↦ (msg p, yn p))
  have hmObs : Measurable mObs := measurable_from_prod_countable_right fun m ↦
    measurable_pi_iff.mpr fun i ↦ code.measurable_destinationOutput a b m i
  have hMsg : Measurable msg := measurable_fst.comp measurable_snd
  have hYn : Measurable yn := hmObs.comp measurable_snd
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (hMsg.prodMk hYn).aemeasurable).mpr inferInstance
  have hDrop : ν.map Prod.snd = μ := Measure.snd_prod
  have hJoint : J = μ.map (fun p ↦ (p.1, mObs p)) := by
    change ν.map ((fun p ↦ (p.1, mObs p)) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_fst.prodMk hmObs) measurable_snd, hDrop]
  have hJFst : J.fst = ξ := by
    rw [hJoint, Measure.fst_map_prodMk₀ measurable_fst.aemeasurable hmObs.aemeasurable]
    exact Measure.fst_prod
  have hUniform (m : Fin M) : (decodedFiniteLaw J code.decoder code.measurable_decoder).fst.pmf m =
      1 / (M : ℝ) := by
    classical
    let decode : Fin M × (Fin n → ℝ) → Fin M × Fin M := Prod.map id code.decoder
    have hDecode : Measurable decode := measurable_id.prodMap code.measurable_decoder
    let T := J.map decode
    have : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hDecode.aemeasurable).mpr inferInstance
    let A : Finset (Fin M × Fin M) := Finset.univ.image (Prod.mk m)
    have hA : (↑A : Set (Fin M × Fin M)) = Prod.fst ⁻¹' {m} := by
      ext p
      rcases p with ⟨p, q⟩
      simp [A, eq_comm]
    have hSum : (∑ k : Fin M, T.real {(m, k)}) = T.real (Prod.fst ⁻¹' {m}) := by
      have h := sum_measureReal_singleton (μ := T) A
      rw [hA, show A = Finset.univ.image (Prod.mk m) from rfl, Finset.sum_image] at h
      · exact h
      · intro k _ k' _ hEq
        exact congrArg Prod.snd hEq
    calc
      _ = ∑ k : Fin M, T.real {(m, k)} := rfl
      _ = T.real (Prod.fst ⁻¹' {m}) := hSum
      _ = (J.fst {m}).toReal := by
        rw [measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton m)]
        dsimp only [T]
        rw [Measure.map_map measurable_fst hDecode]
        rfl
      _ = _ := by
        rw [hJFst]
        unfold ξ
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]
        simp [uniformFin, one_div]
  have hError : estErrorProb (decodedFiniteLaw J code.decoder code.measurable_decoder) id =
      (code.avgError a b).toReal := by
    let E : Set (Fin M × (Fin n → ℝ)) := {p | code.decoder p.2 ≠ p.1}
    have hE : MeasurableSet E :=
      (measurableSet_eq_fun (code.measurable_decoder.comp measurable_snd) measurable_fst).compl
    rw [decodedFiniteLaw_error]
    change (J E).toReal = _
    rw [hJoint, Measure.map_apply (measurable_fst.prodMk hmObs) hE,
      Measure.prod_apply ((measurable_fst.prodMk hmObs) hE), lintegral_fintype]
    unfold avgError ξ
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), uniformFin,
      PMF.ofFintype_apply, mul_comm _ ((M : ℝ≥0∞)⁻¹), ← Finset.mul_sum]
    rfl
  have h := decoded_fano_joint hM J code.decoder code.measurable_decoder hUniform
  rw [hError] at h
  have hMI : mutualInformation ν msg yn = jointMutualInformation J := by
    unfold mutualInformation jointMutualInformation
    change InformationTheory.klDiv J ((ν.map msg).prod (ν.map yn)) =
      InformationTheory.klDiv J (J.fst.prod J.snd)
    dsimp only [J]
    rw [Measure.fst_map_prodMk₀ hMsg.aemeasurable hYn.aemeasurable,
      Measure.snd_map_prodMk₀ hMsg.aemeasurable hYn.aemeasurable]
  exact hMI.symm ▸ h

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
