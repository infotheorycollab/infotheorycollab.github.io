import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairAffinity
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}

theorem population_affinity (hx : Measurable x) (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    exp (-population μ x) ≤ ∫ p : Ω × Ω, exp (-‖x p.1-x p.2‖^2/8) ∂μ.prod μ := by
  obtain ⟨hm,ht⟩ := density_total (μ := μ) hx
  obtain ⟨hq,he⟩ := affinity_exchange (μ := μ) hx
  obtain ⟨hi,hp⟩ := power_density hx h2
  have hd : Integrable (fun y => phi (mixDensity μ x y)) (stdGaussian E) := by
    apply hi.mono' (divergence_measurable hx).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (phi_bracket (density_positive hx y)).1]
    exact sub_nonneg.mp (mean_phi (fun a => lik_pos (x a) y) (likelihood_mem x hx y)).1
  let u := population μ x
  have h := integral_mono (((hm.const_mul (1+u)).sub (hi.sub hd)).const_mul (exp (-u)))
    hq (fun y => affinity_scalar (fun a => lik_pos (x a) y) (likelihood_mem x hx y) u)
  simp only [Pi.sub_apply] at h
  have hg : Integrable (fun y => powerDensity μ x y - phi (mixDensity μ x y)) (stdGaussian E) :=
    hi.sub hd
  rw [integral_const_mul,integral_sub (hm.const_mul _) hg,integral_const_mul,ht,
    integral_sub hi hd,hp,he] at h
  change exp (-u)*((1+u)*1-u) ≤ _ at h
  simpa using h

variable {ι F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem hilbert_affinity [Countable ι] (b : HilbertBasis ι ℝ F)
    {z : Ω → F} (hz : Measurable z) (h2 : Integrable (fun a => ‖z a‖^2) μ) :
    exp (-hilbertInfo μ b z) ≤ ∫ p : Ω × Ω, exp (-‖z p.1-z p.2‖^2/8) ∂μ.prod μ := by
  let g (s : Finset ι) (p : Ω × Ω) := exp (-‖cut b s (z p.1 - z p.2)‖^2/8)
  have h : Tendsto (fun s => ∫ p, g s p ∂μ.prod μ) atTop
      (𝓝 (∫ p : Ω × Ω, exp (-‖z p.1-z p.2‖^2/8) ∂μ.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards with s
      apply Measurable.aestronglyMeasurable
      have hc := cut_measurable b s
      unfold g
      fun_prop
    · filter_upwards with s
      filter_upwards with p
      unfold g
      rw [Real.norm_eq_abs,abs_exp,exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    filter_upwards with p
    simp_rw [g,cut_squared]
    exact ((Tendsto.neg (cut_parseval b (z p.1-z p.2))).div_const 8).rexp
  apply ge_of_tendsto h
  filter_upwards with s
  have hle : population μ (cut b s ∘ z) ≤ hilbertInfo μ b z :=
    le_ciSup (projected_bdd b hz h2) s
  refine le_trans (exp_le_exp.mpr (neg_le_neg hle)) ?_
  simpa only [g,cut_sub,Function.comp_apply] using
    population_affinity ((cut_measurable b s).comp hz) (cut_integrable b s hz h2)

run_cmd do
  for result in #[``population_affinity, ``hilbert_affinity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
