import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseShiftFiniteKL
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- Finite-signal shift bound with canonical density derived from KL. -/
theorem conditionalTranslate_finite_kl_ne_top {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (hs : ∀ i, Integrable (fun x => (x i)^2) σ)
    (hk : klDiv σ (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hm : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod σ) b)) :
    conditionalReferenceKL (conditionalTranslate (μ.prod σ) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤ := by
  have hQac : vectorGaussian (0 : Fin d → ℝ) 1 ≪ volume := by
    rw [vectorGaussian_eq_withDensity _ (by norm_num)]
    exact withDensity_absolutelyContinuous _ _
  have hac : σ ≪ volume := (klDiv_ne_top_iff.mp hk).1.trans hQac
  let g := fun x => (σ.rnDeriv volume x).toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv σ volume).ennreal_toReal
  have hg0 (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  have hσ := canonicalDensity_representation volume σ hac
  exact conditionalTranslate_finite_signal_kl_ne_top μ σ b hb g hg hg0 hσ hs hk hm
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_finite_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_finite_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
