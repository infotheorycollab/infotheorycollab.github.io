import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorPolynomialEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.FiniteGainSmoothness

/-! Smooth dependence of the averaged posterior polynomials on Gaussian amplitudes. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real MvPolynomial
open scoped Topology ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd continuous_gd sqn)

private theorem amplitudeGaussianDrift_energy_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ) (c : Fin d → ℝ) :
    Integrable (fun u => sqn (amplitudeGaussianDrift c u)) μ := by
  unfold sqn
  exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (c j)).integrable_sq

private theorem gaussianAmplitudeWeightedPolynomial_measurable {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (c : Fin d → ℝ) :
    Measurable (gaussianAmplitudeWeightedPolynomial μ p c) := by
  let D := amplitudeGaussianDrift c
  have hD := amplitudeGaussianDrift_measurable c
  have hD₂ := amplitudeGaussianDrift_energy_integrable hCoord c
  have hp := gaussianObservationEvidence_measurable μ hD 1
  have hZ (v : GaussianPosteriorVariable d) :
      Measurable (fun y => gaussianAmplitudePolynomialInput μ c y v) := by
    cases v with
    | amplitude i => exact measurable_const
    | observation i => exact measurable_pi_apply i
    | moment m =>
      change Measurable (fun y => ∫ u, gaussianInputMonomial m u ∂gaussianObservationPosterior μ D 1 y)
      rw [show (fun y => ∫ u, gaussianInputMonomial m u ∂gaussianObservationPosterior μ D 1 y) =
        fun y => (∫ u, gaussianInputMonomial m u * gd 1 (y - D u) ∂μ) /
          gaussianObservationEvidence μ D 1 y from
        funext (gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one _)]
      have hK : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => gd 1 (z.1 - D z.2)) :=
        (continuous_gd (n := d) 1).measurable.comp (measurable_fst.sub (hD.comp measurable_snd))
      have hMoment := ((gaussianInputMonomial_measurable m).comp measurable_snd).mul hK
      exact hMoment.stronglyMeasurable.integral_prod_right'.measurable.div hp
  refine hp.mul ?_
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact measurable_const
  | add p q hp hq =>
      simp only [eval_add]
      exact hp.add hq
  | mul_X p v hp =>
      simp only [eval_mul, eval_X]
      exact hp.mul (hZ v)

private theorem gaussianAmplitudeWeightedPolynomial_continuous {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (y : Fin d → ℝ) :
    Continuous (fun c => gaussianAmplitudeWeightedPolynomial μ p c y) := by
  let D (c : Fin d → ℝ) := amplitudeGaussianDrift c
  have hD (c : Fin d → ℝ) := amplitudeGaussianDrift_measurable c
  have hD₂ (c : Fin d → ℝ) := amplitudeGaussianDrift_energy_integrable hCoord c
  have hDc (u : Fin d → ℝ) : Continuous (fun c => D c u) :=
    continuous_pi fun i => (continuous_apply i).mul continuous_const
  have hp : Continuous (fun c => gaussianObservationEvidence μ (D c) 1 y) := by
    simpa only [gaussianObservationEvidence, one_mul] using
      continuous_gaussianObservation_weightedIntegral hD hDc zero_lt_one (integrable_const (1 : ℝ)) y
  have hZ (v : GaussianPosteriorVariable d) : Continuous (fun c => gaussianAmplitudePolynomialInput μ c y v) := by
    cases v with
    | amplitude i => exact continuous_apply i
    | observation i => exact continuous_const
    | moment m =>
      change Continuous (fun c => ∫ u, gaussianInputMonomial m u ∂gaussianObservationPosterior μ (D c) 1 y)
      rw [show (fun c => ∫ u, gaussianInputMonomial m u ∂gaussianObservationPosterior μ (D c) 1 y) =
        fun c => (∫ u, gaussianInputMonomial m u * gd 1 (y - D c u) ∂μ) /
          gaussianObservationEvidence μ (D c) 1 y from
        funext fun c => gaussianObservationPosterior_integral_eq_ratio μ (hD c) (hD₂ c) zero_lt_one _ y]
      exact continuous_gaussianObservation_normalizedMoment μ hD hDc hD₂ zero_lt_one
        (gaussianInputMonomial_integrable ha hExp m) y
  refine hp.mul ?_
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add p q hp hq =>
      simp only [eval_add]
      exact hp.add hq
  | mul_X p v hp =>
      simp only [eval_mul, eval_X]
      exact hp.mul (hZ v)

/-- The averaged likelihood-weighted posterior polynomial, including the
averaged squared posterior mean as a special case. -/
def gaussianAmplitudeAveragedPolynomial {d : ℕ} (μ : Measure (Fin d → ℝ))
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (c : Fin d → ℝ) :=
  ∫ y, gaussianAmplitudeWeightedPolynomial μ p c y

set_option maxHeartbeats 600000 in
/-- The entire family of integrated posterior polynomials is smooth in the
Gaussian amplitudes. Each partial derivative is another member of the same
family, justified by the locally uniform Gaussian envelope. -/
theorem contDiff_gaussianAmplitudeAveragedPolynomial {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) :
    ContDiff ℝ ∞ (gaussianAmplitudeAveragedPolynomial μ p) := by
  let F := gaussianAmplitudeAveragedPolynomial μ
  have hMeas (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (c : Fin d → ℝ) :=
    (gaussianAmplitudeWeightedPolynomial_measurable μ hCoord p c).aestronglyMeasurable (μ := volume)
  have hL (c : Fin d → ℝ) : 0 ≤ ‖c‖ + 1 := by positivity
  have hCoordNorm (c : Fin d → ℝ) (i : Fin d) : |c i| ≤ ‖c‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm c i
  have hC (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) : Continuous (F p) := by
    rw [continuous_iff_continuousAt]
    intro c
    let L := ‖c‖ + 1
    obtain ⟨B, hB, hBound⟩ := gaussianAmplitudeWeightedPolynomial_integrable_envelope μ
      hCoord ha (hL c) hExp p
    have hNear : ∀ᶠ c' in 𝓝 c, ‖c'‖ < L :=
      (continuous_norm.continuousAt : ContinuousAt (fun c' : Fin d → ℝ => ‖c'‖) c).tendsto.eventually
        (Iio_mem_nhds (by dsimp only [L]; linarith))
    exact tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall (hMeas p))
      (hNear.mono fun c' hc' => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact hBound c' (fun i => (hCoordNorm c' i).trans hc'.le) y) hB
      (ae_of_all _ fun y => (gaussianAmplitudeWeightedPolynomial_continuous μ hCoord ha hExp p y).continuousAt)
  have hD (p : MvPolynomial (GaussianPosteriorVariable d) ℝ) (i : Fin d) :
      ∃ q, ∀ c : Fin d → ℝ, HasDerivAt (fun r => F p (Function.update c i r)) (F q c) (c i) := by
    obtain ⟨q, hq⟩ := exists_hasDerivAt_gaussianAmplitudeWeightedPolynomial μ hCoord ha hExp i p
    refine ⟨q, fun c => ?_⟩
    let L := ‖c‖ + 1
    let U := Ioo (c i - 1) (c i + 1)
    let G (r : ℝ) := gaussianAmplitudeWeightedPolynomial μ p (Function.update c i r)
    let G' (r : ℝ) := gaussianAmplitudeWeightedPolynomial μ q (Function.update c i r)
    have hU : U ∈ 𝓝 (c i) := Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨B, hB, hBound⟩ := gaussianAmplitudeWeightedPolynomial_integrable_envelope μ
      hCoord ha (hL c) hExp q
    obtain ⟨Bp, hBp, hBoundp⟩ := gaussianAmplitudeWeightedPolynomial_integrable_envelope μ
      hCoord ha (hL c) hExp p
    have hBase : Integrable (G (c i)) := by
      refine hBp.mono' (hMeas p _) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      simpa only [G, Function.update_eq_self] using hBoundp c
        (fun j => (hCoordNorm c j).trans (le_add_of_nonneg_right zero_le_one)) y
    have hUpdate (r : ℝ) (hr : r ∈ U) (j : Fin d) : |Function.update c i r j| ≤ L := by
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        refine (show |r| ≤ |c i| + 1 by
          rw [abs_le]
          exact ⟨by linarith only [hr.1, neg_abs_le (c i)], by linarith only [hr.2, le_abs_self (c i)]⟩).trans
            (by dsimp only [L]; linarith only [hCoordNorm c i])
      · rw [Function.update_of_ne hj]
        exact (hCoordNorm c j).trans (le_add_of_nonneg_right zero_le_one)
    have hStep (r : ℝ) (y : Fin d → ℝ) : HasDerivAt (fun v => G v y) (G' r y) r := by
      simpa only [G, G', Function.update_self, Function.update_idem] using hq (Function.update c i r) y
    have hGp (r : ℝ) : AEStronglyMeasurable (G r) volume := hMeas p (Function.update c i r)
    have hGq : AEStronglyMeasurable (G' (c i)) volume := hMeas q (Function.update c i (c i))
    have hDom : ∀ᵐ y ∂volume, ∀ r ∈ U, ‖G' r y‖ ≤ B y :=
      ae_of_all _ fun y r hr => by
        rw [Real.norm_eq_abs]
        exact hBound (Function.update c i r) (hUpdate r hr) y
    have hDeriv : ∀ᵐ y ∂volume, ∀ r ∈ U, HasDerivAt (fun v => G v y) (G' r y) r :=
      ae_of_all _ fun y r _ => hStep r y
    have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') hU
      (Eventually.of_forall hGp) hBase hGq hDom hB hDeriv).2
    simpa only [F, G, G', gaussianAmplitudeAveragedPolynomial, Function.update_eq_self] using h
  exact contDiffOn_univ.mp (contDiffOn_infty_of_coordinate_derivative_family F isOpen_univ
    (fun p => (hC p).continuousOn) (fun p i => by
      obtain ⟨q, hq⟩ := hD p i
      exact ⟨q, fun c _ => hq c⟩) p)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
