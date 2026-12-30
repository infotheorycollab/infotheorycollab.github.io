import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PsiBound
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

noncomputable def decay (c x : ℝ) := exp (-c*|x|)

theorem decay_range {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : decay c x ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (abs_nonneg _))⟩

theorem decay_anti {c x y : ℝ} (hc : 0 ≤ c) (h : |x| ≤ |y|) : decay c y ≤ decay c x :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc))

theorem normal_anti (v : ℝ≥0) {x y : ℝ} (h : |x| ≤ |y|) :
    gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [sq_abs] using neg_le_neg (pow_le_pow_left₀ (abs_nonneg _) h 2)

theorem shifted_decay {c : ℝ} (hc : 0 ≤ c) (a : ℝ) (v : ℝ≥0) :
    (∫ x, decay c (a-x) ∂gaussianReal 0 v) ≤ ∫ x, decay c x ∂gaussianReal 0 v := by
  by_cases hv : v = 0
  · subst v
    simpa [decay] using (decay_range hc a).2
  rw [integral_gaussianReal_eq_integral_smul hv,integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  let g := gaussianPDFReal 0 v
  let f := fun x => g x * decay c (a-x)
  let d := fun x => g x * decay c x
  have hi {u : ℝ → ℝ} (hu : Measurable u) : Integrable (fun x => g x * decay c (u x)) := by
    apply (integrable_gaussianPDFReal 0 v).mono'
    · have hm : Measurable g := by unfold g gaussianPDFReal; fun_prop
      apply Measurable.aestronglyMeasurable
      unfold decay
      fun_prop
    filter_upwards with x
    have h := decay_range hc (u x)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) h.1.le)]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) h.2
  have hf : Integrable f := hi (by fun_prop)
  have hd : Integrable d := hi measurable_id
  have ht (w : ℝ → ℝ) (hw : Integrable w) : Integrable (fun x => w (a-x)) :=
    (volume.measurePreserving_sub_left a).integrable_comp_of_integrable hw
  have he : (∫ x, f x+f (a-x)) ≤ ∫ x, d x+d (a-x) := by
    apply integral_mono (hf.add (ht f hf)) (hd.add (ht d hd))
    intro x
    simp only [Pi.add_apply,f,d,sub_sub_cancel]
    have h : 0 ≤ (g x-g (a-x)) * (decay c x-decay c (a-x)) := by
      rcases le_total |x| |a-x| with h|h
      · exact mul_nonneg (sub_nonneg.mpr (normal_anti v h)) (sub_nonneg.mpr (decay_anti hc h))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (normal_anti v h))
        (sub_nonpos.mpr (decay_anti hc h))
    linarith
  rw [integral_add hf (ht f hf),integral_add hd (ht d hd),integral_sub_left_eq_self,
    integral_sub_left_eq_self] at he
  change (∫ x, f x) ≤ ∫ x, d x
  linarith

run_cmd do
  for result in #[``decay_range, ``decay_anti, ``normal_anti, ``shifted_decay] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
