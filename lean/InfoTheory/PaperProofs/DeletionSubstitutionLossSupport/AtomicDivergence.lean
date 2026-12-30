import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixtureTest
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real InfoTheory Filter Topology Shift
variable {A : Type} [MeasurableSpace A] {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {R : ℝ}
noncomputable section

def atomLaw (P : ProbDist ι) (a : ι → A) : ProbabilityMeasure A :=
  ⟨∑ i, ENNReal.ofReal (P.pmf i) • Measure.dirac (a i), by
    constructor
    simp only [Measure.finsetSum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.nonneg i),
      ProbDist.sum_one,ENNReal.ofReal_one]⟩

theorem atom_integral [MeasurableSingletonClass A] (P : ProbDist ι) (a : ι → A) (f : A → ℝ) :
    (∫ z, f z ∂(atomLaw P a : Measure A)) = ∑ i, P.pmf i * f (a i) := by
  simp only [atomLaw,ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (P.nonneg _),smul_eq_mul]

theorem atom_divergence [MeasurableSingletonClass A] (P : ProbDist ι) (a : ι → A) (x : A → E) :
    Profile.divergence (atomLaw P a : Measure A) x = Shift.divergence P (x ∘ a) := by
  have he (y) : mixDensity (atomLaw P a : Measure A) x y = mixture P (x ∘ a) y :=
    atom_integral P a (fun i => likelihood (x i) y)
  unfold Profile.divergence
  simp_rw [he]
  have hm := mixture_integrable P (x ∘ a)
  have hu : Integrable (fun y => mixture P (x ∘ a) y - 1) (stdGaussian E) :=
    hm.sub (integrable_const _)
  unfold Empirical.phi Observation.term
  rw [integral_sub (mixture_entropy_integrable P (x ∘ a)) hu,
    integral_sub hm (integrable_const _),mixture_total,integral_const,probReal_univ,
    one_smul,sub_self,sub_zero]
  rfl

theorem finite_divergence_diff (P : ProbDist ι) {x v : ι → E} (hx : ∀ i, ‖x i‖ ≤ R)
    (hv : ∀ i, ‖v i‖ ≤ R) :
    Shift.divergence P x - Shift.divergence P v ≤ R * ∑ i, P.pmf i * ‖x i-v i‖ := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h := divergence_diff (μ := (atomLaw P id : Measure ι))
    (measurable_of_finite x) hx (measurable_of_finite v) hv
  rw [atom_divergence,atom_divergence,atom_integral] at h
  exact h

end

run_cmd do
  for result in #[``atom_integral, ``atom_divergence, ``finite_divergence_diff] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
