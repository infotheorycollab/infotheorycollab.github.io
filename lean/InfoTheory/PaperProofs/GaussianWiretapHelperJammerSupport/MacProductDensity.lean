module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
import Lean.Util.CollectAxioms

/-! Finite products of likelihood densities, including integrals with fixed coordinates. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

variable {A I : Type*} [MeasurableSpace A] [Fintype I]

/-- A finite nonnegative density with finite Lebesgue integral has the
corresponding Bochner integral. -/
theorem integrable_exp_of_lintegral_ne_top {μ : Measure A} {f : A → ℝ}
    (hf : Measurable f) (hfin : (∫⁻ a, ENNReal.ofReal (Real.exp (f a)) ∂μ) ≠ ∞) :
    Integrable (fun a => Real.exp (f a)) μ :=
  ⟨hf.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => Real.exp_nonneg _)).mpr hfin.lt_top⟩

/-- Lift an exact identity between a tilted law and a probability measure to
finite independent coordinates, with the log density given by the sum. -/
theorem pi_exp_density
    (μ ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, SigmaFinite (μ i)]
    (f : I → A → ℝ) (hf : ∀ i, Measurable (f i))
    (hν : ∀ i, (μ i).withDensity (fun a => ENNReal.ofReal (Real.exp (f i a))) = ν i) :
    (Measure.pi μ).withDensity (fun a => ENNReal.ofReal (Real.exp (∑ i, f i (a i)))) =
      Measure.pi ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hInt (i : I) : Integrable (fun a => Real.exp (f i a)) ((μ i).restrict (s i)) := by
    apply Integrable.restrict
    apply integrable_exp_of_lintegral_ne_top (hf i)
    have he : ((μ i).withDensity (fun a => ENNReal.ofReal (Real.exp (f i a)))) Set.univ =
        ∫⁻ a, ENNReal.ofReal (Real.exp (f i a)) ∂μ i := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← he, hν]
    exact measure_ne_top _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp only [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hInt)
    (ae_of_all _ fun a => Finset.prod_nonneg fun i _ => Real.exp_nonneg (f i (a i))),
    integral_fintype_prod_eq_prod (fun i a => Real.exp (f i a)), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (fun a => Real.exp_nonneg (f i a)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hν i, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hInt i) (ae_of_all _ fun _ => Real.exp_nonneg _)

/-- Lift a normalized or marginal likelihood integration when the other
coordinates are fixed. -/
theorem pi_exp_lintegral
    (μ : I → Measure A) [∀ i, SigmaFinite (μ i)]
    (f : I → A → ℝ) (hf : ∀ i, Measurable (f i))
    (g : I → ℝ) (h : ∀ i, (∫⁻ a, ENNReal.ofReal (Real.exp (f i a)) ∂μ i) =
      ENNReal.ofReal (Real.exp (g i))) :
    (∫⁻ a, ENNReal.ofReal (Real.exp (∑ i, f i (a i))) ∂Measure.pi μ) =
      ENNReal.ofReal (Real.exp (∑ i, g i)) := by
  have hInt (i : I) : Integrable (fun a => Real.exp (f i a)) (μ i) :=
    integrable_exp_of_lintegral_ne_top (hf i) (by rw [h]; exact ENNReal.ofReal_ne_top)
  simp only [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hInt)
    (ae_of_all _ fun a => Finset.prod_nonneg fun i _ => Real.exp_nonneg (f i (a i))),
    integral_fintype_prod_eq_prod (fun i a => Real.exp (f i a)), ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (fun a => Real.exp_nonneg (f i a))),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg (g i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [ofReal_integral_eq_lintegral_ofReal (hInt i) (ae_of_all _ fun _ => Real.exp_nonneg _), h]

/-- Convert an expectation under a tilted law to a likelihood-weighted
expectation under the reference measure. -/
theorem exp_density_moment {μ : Measure A} {ℓ f : A → ℝ} (hℓ : Measurable ℓ)
    (h : Integrable f (μ.withDensity (fun a => ENNReal.ofReal (Real.exp (ℓ a))))) :
    Integrable (fun a => Real.exp (ℓ a) * f a) μ ∧
      (∫ a, Real.exp (ℓ a) * f a ∂μ) =
        ∫ a, f a ∂μ.withDensity (fun a => ENNReal.ofReal (Real.exp (ℓ a))) := by
  have hD : Measurable (fun a => ENNReal.ofReal (Real.exp (ℓ a))) := hℓ.exp.ennreal_ofReal
  have htop : ∀ᵐ a ∂μ, ENNReal.ofReal (Real.exp (ℓ a)) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hD htop).mp h
  · rw [integral_withDensity_eq_integral_toReal_smul hD htop]
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

open Lean in
run_cmd do
  for decl in [``integrable_exp_of_lintegral_ne_top, ``pi_exp_density, ``pi_exp_lintegral,
      ``exp_density_moment] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
