import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianMixture

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

lemma entropy_bracket {z : ℝ} (hz : 0 < z) :
    z-1 ≤ z*log z ∧ z*log z ≤ z^2-z := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hz)) hz.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hz.ne'] at h
  constructor
  · linarith
  · nlinarith [log_le_sub_one_of_pos hz]

theorem mixture_entropy_integrable (p : ProbDist ι) (x : ι → E) :
    Integrable (fun y => mixture p x y * log (mixture p x y)) (stdGaussian E) := by
  apply ((mixture_integrable_sq p x).add (integrable_const (1:ℝ))).mono'
  · have hm : Measurable (mixture p x) := by unfold mixture likelihood; fun_prop
    exact (hm.mul hm.log).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h1,h2⟩ := entropy_bracket (mixture_pos p x y)
    change -(mixture p x y ^ 2+1) ≤ _ ∧ _ ≤ mixture p x y ^ 2+1
    constructor <;> nlinarith [mixture_pos p x y]

noncomputable def divergence (p : ProbDist ι) (x : ι → E) :=
  ∫ y, mixture p x y * log (mixture p x y) ∂stdGaussian E

theorem divergence_bound (p : ProbDist ι) (x : ι → E) :
    0 ≤ divergence p x ∧ divergence p x ≤
      (∑ i, ∑ j, p.pmf i * p.pmf j * exp ⟪x i,x j⟫) - 1 := by
  have hm := mixture_integrable p x
  have he := mixture_entropy_integrable p x
  unfold divergence
  constructor
  · have h := integral_mono (hm.sub (integrable_const (1:ℝ))) he
      (fun y => (entropy_bracket (mixture_pos p x y)).1)
    simp only [Pi.sub_apply] at h
    rw [integral_sub hm (integrable_const _), mixture_total,integral_const,probReal_univ,
      one_smul,sub_self] at h
    exact h
  · have hs := mixture_integrable_sq p x
    have h := integral_mono he (hs.sub hm) (fun y => (entropy_bracket (mixture_pos p x y)).2)
    simp only [Pi.sub_apply] at h
    rw [integral_sub hs hm,mixture_second,mixture_total] at h
    exact h

run_cmd do
  for result in #[``entropy_bracket, ``mixture_entropy_integrable, ``divergence_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
