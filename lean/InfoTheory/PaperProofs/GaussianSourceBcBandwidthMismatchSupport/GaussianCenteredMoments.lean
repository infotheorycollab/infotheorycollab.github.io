import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCenteredChannel
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExponentialMoments

/-! The quadratic exponential moment for the centered vector in Appendix A. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn)

/-- The joint quadratic exponential moment also holds after subtracting
the deterministic mean of the normalized strong output. -/
theorem dualSnrCenteredInput_exp_joint_energy_integrable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ∃ a > 0, Integrable (fun ω : DualSnrSample code => exp
      (a * (vecNormSq (code.S ω.1) + vecNormSq (dualSnrCenteredStrongOutput code ω))))
      (dualSnrMeasure code) := by
  let G := dualSnrStrongOutput (code := code)
  let M := dualSnrStrongMean code
  obtain ⟨a, ha, hInt⟩ := dualSnrInput_exp_joint_energy_integrable code hP hN hρ
  refine ⟨a / 2, by positivity, ?_⟩
  have hG : Measurable G := measurable_snd.comp
    ((strongSnrObservation_measurable code 0).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))
  have hGcenter : Measurable (dualSnrCenteredStrongOutput code) := hG.sub measurable_const
  have hMeas := ((measurable_vecNormSq.comp (code.S_meas.comp measurable_fst)).add
    (measurable_vecNormSq.comp hGcenter)).const_mul (a / 2)
  refine (hInt.const_mul (exp (a * vecNormSq M))).mono'
    (Real.measurable_exp.comp hMeas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  change ‖exp (a / 2 * (vecNormSq (code.S ω.1) + vecNormSq (G ω - M)))‖ ≤
    exp (a * vecNormSq M) * exp (a * (vecNormSq (code.S ω.1) + vecNormSq (G ω)))
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
  apply exp_le_exp.mpr
  have hG' := mul_le_mul_of_nonneg_left (vecNormSq_sub_le (G ω) M) (show 0 ≤ a / 2 by positivity)
  have hS := mul_le_mul_of_nonneg_right (show a / 2 ≤ a by linarith) (vecNormSq_nonneg (code.S ω.1))
  linarith only [hG', hS]

/-- The prior law of the actual centered input vector `(S,G−EG)` admits
a positive quadratic exponential moment in the diagonal representation. -/
theorem dualSnrCenteredDiagonalLaw_exp_energy_integrable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    let F (ω : DualSnrSample code) :=
      Fin.append (code.S ω.1) (dualSnrCenteredStrongOutput code ω)
    let ν := (dualSnrMeasure code).map F
    ∃ a > 0, Integrable (fun x => exp (a * sqn x)) ν := by
  intro F ν
  have hG : Measurable (dualSnrStrongOutput (code := code)) := measurable_snd.comp
    ((strongSnrObservation_measurable code 0).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd)))
  have hF : Measurable F := (awgnNoise_append_preserving k n 1).measurable.comp
    ((code.S_meas.comp measurable_fst).prodMk (hG.sub measurable_const))
  obtain ⟨a, ha, hInt⟩ := dualSnrCenteredInput_exp_joint_energy_integrable code hP hN hρ
  refine ⟨a, ha, ?_⟩
  change Integrable (fun x => exp (a * sqn x)) ((dualSnrMeasure code).map F)
  have hMeas : Measurable (fun x : Fin (k + n) → ℝ => exp (a * sqn x)) :=
    Real.measurable_exp.comp ((measurable_sqn (n := k + n)).const_mul a)
  rw [integrable_map_measure hMeas.aestronglyMeasurable hF.aemeasurable]
  change Integrable (fun ω => exp (a * sqn (F ω))) (dualSnrMeasure code)
  have hEq (ω : DualSnrSample code) :
      sqn (F ω) = vecNormSq (code.S ω.1) + vecNormSq (dualSnrCenteredStrongOutput code ω) := by
    unfold sqn vecNormSq F
    rw [Fin.sum_univ_add]
    simp
  simpa only [hEq] using hInt

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
