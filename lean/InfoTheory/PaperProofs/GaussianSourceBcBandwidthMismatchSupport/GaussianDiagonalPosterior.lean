import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalChannel
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodCovariance

/-! The actual diagonal-channel posterior as a Gaussian likelihood ratio. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

/-- The diagonal-channel drift multiplies each input coordinate by the
square root of its SNR. -/
def diagonalGaussianDrift {d : ℕ} (γ u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => Real.sqrt (γ i) * u i

theorem diagonalGaussianDrift_measurable {d : ℕ} (γ : Fin d → ℝ) :
    Measurable (diagonalGaussianDrift γ) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply i).const_mul _

/-- Every coordinate of the concatenated diagonal-channel input is square-integrable. -/
theorem dualSnrDiagonalInput_coord_memLp {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (i : Fin (k + n)) :
    MemLp (fun ω => dualSnrDiagonalInput code ω i) 2 code.prob := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa only [dualSnrDiagonalInput, Fin.append_left] using
      memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int j
  · intro j
    have hZLaw : MeasurePreserving (code.Z 0) code.prob (awgnNoise n N1) :=
      ⟨code.Z_meas 0, by simpa [noisePair] using code.Z_law 0⟩
    have hZ (j : Fin n) : MemLp (fun ω => code.Z 0 ω j) 2 code.prob :=
      (memLp_two_iff_integrable_sq ((measurable_pi_apply j).comp (code.Z_meas 0)).aestronglyMeasurable).mpr
        (hZLaw.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise N1 j))
    have hX := memLp_coord_of_integrable_vecNormSq code.X_meas code.X_sq_int j
    have hAdd := (hX.add (hZ j)).const_smul (Real.sqrt (P + N1))⁻¹
    change MemLp (fun ω => (Real.sqrt (P + N1))⁻¹ * (code.X ω j + code.Z 0 ω j)) 2 code.prob at hAdd
    simpa only [dualSnrDiagonalInput, Fin.append_right, div_eq_mul_inv, mul_comm] using hAdd

/-- On the actual code sample, the diagonal conditional covariance is almost
surely the covariance computed from the normalized likelihood of `(S,G)`. -/
theorem dualSnrDiagonalCovariance_ae_eq_likelihood {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) :
    let ν := Measure.map (dualSnrDiagonalInput code) code.prob
    dualSnrDiagonalCovariance code γ =ᵐ[dualSnrMeasure code]
      gaussianLikelihoodCrossCovariance ν (diagonalGaussianDrift γ) 1 id id ∘
        dualSnrDiagonalObservation code γ := by
  intro ν
  let D := diagonalGaussianDrift γ
  let J := gaussianObservationJoint ν D 1
  let F (ω : DualSnrSample code) := (dualSnrDiagonalInput code ω.1, dualSnrDiagonalObservation code γ ω)
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hD := diagonalGaussianDrift_measurable γ
  have hShift : Measurable (fun p : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) => (p.1, D p.1 + p.2)) :=
    measurable_fst.prodMk ((hD.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  have hPack := (awgnNoise_append_preserving k n 1).measurable
  have hNoise : Measurable (fun ω : DualSnrSample code => Fin.append ω.2.1 ω.2.2) :=
    hPack.comp measurable_snd
  have hObs : Measurable (dualSnrDiagonalObservation code γ) :=
    (hD.comp (hInput.comp measurable_fst)).add hNoise
  have hF : MeasurePreserving F (dualSnrMeasure code) J :=
    ⟨(hInput.comp measurable_fst).prodMk hObs, dualSnrDiagonalObservation_jointLaw code γ⟩
  have hPrior (i : Fin (k + n)) : MemLp (fun u : Fin (k + n) → ℝ => u i) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code i)
  have hMoment : Integrable (fun u => sqn (D u)) ν := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun i _ => ((hPrior i).const_smul (Real.sqrt (γ i))).integrable_sq
  let H := MeasurableSpace.comap (Prod.snd : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) → _) inferInstance
  letI : MeasurableSpace ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ)) := Prod.instMeasurableSpace
  have hJ : MeasurePreserving Prod.fst J ν := gaussianObservationJoint_fst_preserving ν hD 1
  have hLp (i : Fin (k + n)) :
      MemLp (fun p : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) => p.1 i) 2 J :=
    (hPrior i).comp_measurePreserving hJ
  have hCov := conditionalCrossCovariance_comp hF (m := H) measurable_snd.comap_le
    (U := Prod.fst) (V := Prod.fst) hLp hLp
  have hLike := gaussianObservation_condCov_eq_likelihood ν hD hMoment zero_lt_one
    (U := id) (V := id) (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _) hPrior hPrior
  have hPull : H.comap F =
      MeasurableSpace.comap (dualSnrDiagonalObservation code γ) inferInstance := by
    unfold H
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hPull] at hCov
  exact hCov.trans (hF.quasiMeasurePreserving.ae_eq_comp hLike)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
