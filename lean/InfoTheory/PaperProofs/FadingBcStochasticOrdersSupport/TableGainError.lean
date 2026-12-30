import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MixtureInformation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.AveragedPolynomial
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent

/-! Average the uniform error estimate to bound the actual information
of a finite input through a coherent receiver. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {I : Type} [Fintype I]

theorem fadingTableLaw_integrable (p : I → ℝ) (x : I → ℂ) :
    Integrable (fun y => ‖y‖^2) (fadingTableLaw p x) := by
  unfold fadingTableLaw
  apply integrable_sum_measure _ (hasSum_fintype _).summable
  intro i
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem table_coherent_error (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    {ψ : ℝ → ℝ} (hψ : ∀ c ≥ 0, (∫ s, Real.exp (-s*c) ∂μ.map (fun g => ‖g‖^2)) = ψ c)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (x : I → ℂ) {N : ℕ} (hN : 0 < N) :
    |(fadingAuxiliaryInformation μ ((fadingTableLaw p x).map (fun y => (y,y)))).toReal -
      (finitePlanePolynomial p (planeParts ∘ x) ψ N - 1)| ≤ 4*Fintype.card I/Real.sqrt N := by
  let σ := μ.map (fun g => ‖g‖^2)
  let ν := fadingTableLaw p x
  haveI : IsProbabilityMeasure ν := fadingTableLaw_probability hp hp' x
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hv := fadingTableLaw_integrable p x
  have hr := complexGainInformation_regular_of_IMMSE hImmse ν hv
  have hm := hr.continuous.aestronglyMeasurable (μ := σ) measurableSet_Ici
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  have hg : Integrable (complexGainInformationReal ν) σ := by
    apply (gaussian_gain_log_integrable σ hi hs
      (show 0 ≤ ∫ y, ‖y‖^2 ∂ν from integral_nonneg fun _ => sq_nonneg _)).mono' hm
    filter_upwards [hs] with s hs'
    rw [Real.norm_of_nonneg (hr.bounds s hs').1]
    exact (hr.bounds s hs').2.1
  obtain ⟨ht,he⟩ := finitePlanePolynomial_average p (planeParts ∘ x) N σ hs hψ
  have hn : 0 ≤ ∫ s, complexGainInformationReal ν s ∂σ :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  rw [fadingInputInformation_eq_integral_of_IMMSE hImmse μ _ hi hv,
    ENNReal.toReal_ofReal hn,← he]
  let D := 4*(Fintype.card I:ℝ)/Real.sqrt N
  let g := fun s => finitePlanePolynomial p (planeParts ∘ x) (fun c => Real.exp (-s*c)) N
  have hb : ∀ᵐ s ∂σ, |complexGainInformationReal ν s - (g s - 1)| ≤ D :=
    hs.mono fun s hs' => finiteTable_gain_error hp hp' x hs' hN
  have ha := integral_mono_ae (hg.sub (ht.sub (integrable_const 1))).abs (integrable_const D) hb
  have h := (abs_integral_le_integral_abs (μ := σ)
    (f := fun s => complexGainInformationReal ν s - (g s - 1))).trans ha
  change |∫ s, complexGainInformationReal ν s -
    (fun s => g s - 1) s ∂σ| ≤ ∫ _s, D ∂σ at h
  have hg' : Integrable (fun s => g s - 1) σ := ht.sub (integrable_const _)
  rw [integral_sub hg hg',
    integral_sub (show Integrable g σ from ht) (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at h
  exact h

open Lean in
run_cmd do
  for decl in [``fadingTableLaw_integrable,``table_coherent_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
