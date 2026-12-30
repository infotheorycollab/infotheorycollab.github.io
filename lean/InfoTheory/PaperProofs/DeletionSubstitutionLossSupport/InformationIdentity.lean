import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Hilbert

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem positive_mean {f : Ω → ℝ} (hp : ∀ a, 0 < f a) (hi : Integrable f μ) :
    0 < ∫ a, f a ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hi).mpr
  rw [show Function.support f = Set.univ by ext z; simp [Function.mem_support,(hp z).ne'],
    measure_univ]
  exact zero_lt_one

theorem gap_identity {f : Ω → ℝ} (hp : ∀ a, 0 < f a) (hi : MemLp f 2 μ) :
    (∫ a, phi (f a) ∂μ) - phi (∫ a, f a ∂μ) =
    ∫ a, f a * log (f a / ∫ z, f z ∂μ) ∂μ := by
  let m := ∫ z, f z ∂μ
  have h1 := hi.integrable (by norm_num)
  have hm : 0 < m := positive_mean hp h1
  have he (a : Ω) : f a * log (f a / m) =
      phi (f a) - (1 + (log m - 1) * f a) := by
    rw [log_div (hp a).ne' hm.ne']
    unfold phi term
    ring
  have h2 : Integrable (fun a => 1 + (log m - 1) * f a) μ :=
    (integrable_const _).add (h1.const_mul _)
  change _ = ∫ a, f a * log (f a / m) ∂μ
  simp_rw [he]
  rw [integral_sub (phi_integrable hp hi) h2,
    integral_add (integrable_const _) (h1.const_mul _),integral_const_mul,integral_const,
    probReal_univ,one_smul]
  unfold phi term m
  ring

/-- Explicit likelihood-ratio formula for the arbitrary-prior information
on each finite projection. The joint density relative to the product of
input law and noise law is L and the output density is the prior mean of L. -/
theorem population_identity {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    population μ x =
      ∫ y, ∫ a, likelihood (x a) y *
        log (likelihood (x a) y / ∫ z, likelihood (x z) y ∂μ) ∂μ ∂stdGaussian E := by
  let m := fun y => ∫ a, likelihood (x a) y ∂μ
  have hm : Measurable m := by
    have hh : StronglyMeasurable (fun y a => likelihood (x a) y).uncurry := by
      apply Measurable.stronglyMeasurable
      unfold Function.uncurry likelihood
      fun_prop
    exact hh.integral_prod_right'.measurable
  have hi : Integrable (fun y => phi (m y)) (stdGaussian E) := by
    apply (power_density hx h2).1.mono'
      ((hm.mul hm.log).sub (hm.sub measurable_const)).aestronglyMeasurable
    filter_upwards with y
    have hf := likelihood_mem (μ := μ) x hx y
    have hp (a : Ω) := lik_pos (x a) y
    have h0 : 0 < m y := positive_mean hp (hf.integrable (by norm_num))
    change ‖phi (m y)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (phi_bracket h0).1]
    exact sub_nonneg.mp (mean_phi hp hf).1
  unfold population
  rw [← (power_density hx h2).2,← integral_sub (power_density hx h2).1 hi]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun y =>
    gap_identity (fun a => lik_pos (x a) y) (likelihood_mem x hx y)))

run_cmd do
  for result in #[``positive_mean, ``gap_identity, ``population_identity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
