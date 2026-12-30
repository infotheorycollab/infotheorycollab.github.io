import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ShiftedSignalDensity
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ShiftedSignalLog
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal
/-- Finite signal Gaussian KL and second moments survive an independent
conditioning-dependent translation in conditional Gaussian-reference KL. -/
theorem conditionalTranslate_finite_signal_kl_ne_top {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hσ : σ = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hs : ∀ i, Integrable (fun x => (x i)^2) σ)
    (hk : klDiv σ (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hm : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod σ) b)) :
    conditionalReferenceKL (conditionalTranslate (μ.prod σ) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤ := by
  let T := conditionalTranslate (μ.prod σ) b
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2 + b z.1)) by fun_prop).aemeasurable).mpr inferInstance
  let η := μ.prod (volume : Measure (Fin d → ℝ))
  let Q := μ.prod (vectorGaussian (0 : Fin d → ℝ) 1)
  let f := fun z : Γ × (Fin d → ℝ) => g (z.2-b z.1)
  let q := fun z : Γ × (Fin d → ℝ) => vectorGaussianPDF (0 : Fin d → ℝ) 1 z.2
  have hf : Measurable f := by unfold f; fun_prop
  have hq : Measurable q := by unfold q vectorGaussianPDF; fun_prop
  have hf0 (z) : 0 ≤ f z := hg0 _
  have hq0 (z) : 0 < q z := by
    unfold q vectorGaussianPDF
    exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (by norm_num)
  have hT : T = η.withDensity (fun z => ENNReal.ofReal (f z)) := conditionalTranslate_signal_density μ σ b hb g hg hσ
  have hQ : Q = η.withDensity (fun z => ENNReal.ofReal (q z)) := by
    dsimp [Q,η,q]
    rw [vectorGaussian_eq_withDensity _ (by norm_num)]
    change μ.prod (volume.withDensity (ENNReal.ofReal ∘ vectorGaussianPDF (0 : Fin d → ℝ) 1)) = _
    exact prod_withDensity_right (ENNReal.measurable_ofReal.comp (by unfold vectorGaussianPDF; fun_prop))
  have hTη : T ≪ η := hT ▸ withDensity_absolutelyContinuous η _
  have hηQ : η ≪ Q := by
    rw [hQ]
    exact withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp hq).aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (hq0 z)).ne')
  have hTQ := hTη.trans hηQ
  have hlog : Integrable (fun z => Real.log (f z)) T :=
    shifted_signal_log_integrable μ σ b hb g hg (signal_log_density_integrable σ g hg hg0 hσ hs hk)
  have hcost : Integrable (fun z => -Real.log (q z)) T := by
    have hsnd : ∀ i, Integrable (fun x => (x i)^2) T.snd := by
      intro i
      exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin d → ℝ => (x i)^2) _ from
        (show Measurable (fun x : Fin d → ℝ => (x i)^2) by fun_prop).aestronglyMeasurable) measurable_snd.aemeasurable).2 (hm i)
    have hi := standard_vector_gaussian_cost_integrable T.snd hsnd
    exact (integrable_map_measure (show AEStronglyMeasurable (fun x : Fin d → ℝ => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 x)) _ from
      (show Measurable (fun x : Fin d → ℝ => -Real.log (vectorGaussianPDF (0 : Fin d → ℝ) 1 x)) by unfold vectorGaussianPDF; fun_prop).aestronglyMeasurable) measurable_snd.aemeasurable).1 hi
  have hr : llr T Q =ᵐ[T] fun z => Real.log (f z) - Real.log (q z) := by
    filter_upwards [hTη.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := η) hTQ),
      hTη.ae_le (hT ▸ Measure.rnDeriv_withDensity η (ENNReal.measurable_ofReal.comp hf)),
      hTη.ae_le (hQ ▸ Measure.rnDeriv_withDensity η (ENNReal.measurable_ofReal.comp hq)),
      Measure.rnDeriv_pos hTη] with z hz hfz hqz hpos
    change T.rnDeriv Q z * Q.rnDeriv η z = T.rnDeriv η z at hz
    rw [hfz,hqz] at hz
    have hfp : 0 < f z := by rw [hfz] at hpos; simp only [Function.comp_apply, ENNReal.ofReal_pos] at hpos; exact hpos
    have ht := congrArg ENNReal.toReal hz
    simp only [Function.comp_apply] at ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf0 z), ENNReal.toReal_ofReal (hq0 z).le] at ht
    rw [llr, (eq_div_iff (hq0 z).ne').2 ht, Real.log_div hfp.ne' (hq0 z).ne']
  have hi : Integrable (llr T Q) T := by
    apply Integrable.congr _ hr.symm
    convert hlog.add hcost using 1 <;> ext z <;> simp [sub_eq_add_neg]
  have hfin : klDiv T Q ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hTQ, hi⟩
  change conditionalReferenceKL T (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤
  change klDiv T (T.fst.prod (vectorGaussian (0 : Fin d → ℝ) 1)) ≠ ⊤
  rw [show T.fst = μ from by dsimp [T]; rw [conditionalTranslate_fst, Measure.fst_prod]; exact hb]
  exact hfin
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_finite_signal_kl_ne_top).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_finite_signal_kl_ne_top depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
