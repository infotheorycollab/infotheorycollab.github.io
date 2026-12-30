import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Channel

/-! # Cited published inputs for Model A capacity

This module packages the existence of a capacity-achieving input distribution for the
mean-constrained optical intensity channel (Model A) as an explicit hypothesis predicate
rather than a Lean `axiom`.

**Published source:**
J. Fahs and I. Abou-Faycal, "On properties of the support of capacity-achieving distributions
for additive noise channel models with input cost constraints," *IEEE Trans. Inf. Theory*,
vol. 64, no. 2, pp. 1178–1198, Feb. 2018 (existence of a capacity-achieving distribution
under a first-moment constraint via Prokhorov tightness and weak upper semicontinuity of
mutual information); see also T. H. Chan, S. Hranilovic, and F. R. Kschischang, *IEEE Trans.
Inf. Theory*, vol. 51, no. 6, pp. 2073–2088, Jun. 2005.
-/

noncomputable section
namespace InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
open MeasureTheory ProbabilityTheory Set

/-- **Cited published theorem (Fahs–Abou-Faycal 2018):**
Existence of a capacity-achieving input distribution `P` for Model A at mean constraint `m`. -/
def ModelAOptimizerExists (m : ℝ) : Prop :=
  ∃ P : Measure ℝ, Feasible (Ici 0) m P ∧ info P = capMean m

/-- Non-vacuity witness: at `m = 0`, `Measure.dirac 0` is feasible and achieves `capMean 0`. -/
theorem modelAOptimizerExists_zero : ModelAOptimizerExists 0 := by
  have hfeas0 : Feasible (Ici 0) 0 (Measure.dirac 0) :=
    ⟨Measure.dirac.isProbabilityMeasure,
      (ae_dirac_iff measurableSet_Ici).mpr (by simp),
      integrable_dirac (by norm_num), by rw [integral_dirac]⟩
  refine ⟨Measure.dirac 0, hfeas0, ?_⟩
  refine le_antisymm (info_le_capacityOn hfeas0) (iSup₂_le fun Q hQ => ?_)
  have := hQ.prob
  have hae_nonneg : 0 ≤ᵐ[Q] fun x => x := hQ.mem
  have hint_zero : ∫ x, x ∂Q = 0 :=
    le_antisymm hQ.mean (integral_nonneg_of_ae hae_nonneg)
  have hae_zero : (fun x : ℝ => x) =ᵐ[Q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hQ.integrable).mp hint_zero
  have hQ_eq : Q = Measure.dirac 0 := by
    ext s hs
    rw [Measure.dirac_apply' 0 hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · rw [Set.indicator_of_mem h0, Pi.one_apply]
      have hsub : ∀ᵐ x ∂Q, x ∈ s := hae_zero.mono fun x hx => by
        simp only [Pi.zero_apply] at hx; rwa [hx]
      have hcompl : Q sᶜ = 0 := by rw [ae_iff] at hsub; exact hsub
      have hadd := measure_add_measure_compl (μ := Q) hs
      rw [hcompl, add_zero, measure_univ] at hadd
      exact hadd
    · rw [Set.indicator_of_notMem h0]
      have hsub : ∀ᵐ x ∂Q, x ∉ s := hae_zero.mono fun x hx => by
        simp only [Pi.zero_apply] at hx; rwa [hx]
      rw [ae_iff] at hsub
      simpa using hsub
  rw [hQ_eq]

end InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
