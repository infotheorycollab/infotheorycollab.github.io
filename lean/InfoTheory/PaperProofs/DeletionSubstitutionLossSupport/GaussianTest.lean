import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Comparison
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Sign

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def gaussian (x : ι → E) : Test ι where
  Space := E
  measurableSpace := inferInstance
  base := stdGaussian E
  prob := inferInstance
  L i := likelihood (x i)
  pos i := lik_pos _
  meas i := by unfold likelihood; fun_prop
  total i := likelihood_total _
  pair i j := likelihood_prod_integrable _ _

theorem gaussian_term (a : E) :
    ∫ y, term (likelihood a y) ∂stdGaussian E = ‖a‖^2/2 := by
  unfold term
  rw [← shifted_integral,shifted_eq,integral_map (by fun_prop)
    (Measurable.log (f := likelihood a) (by unfold likelihood; fun_prop)).aestronglyMeasurable]
  have hi : Integrable (fun y => ⟪a,y⟫) (stdGaussian E) :=
    (toDual ℝ E a).integrable_comp IsGaussian.integrable_id
  have hz : ∫ y, ⟪a,y⟫ ∂stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (toDual ℝ E a)
  have he (y : E) : log (likelihood a (a+y)) = ⟪a,y⟫ + ‖a‖^2/2 := by
    rw [likelihood,log_exp,inner_add_right,real_inner_self_eq_norm_sq]
    ring
  simp_rw [he]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,hz,zero_add]

theorem gaussian_info (p : ProbDist ι) (x : ι → E) :
    info (gaussian x) p = information p x := by
  rw [information_eq,info]
  unfold density
  rw [integral_sub (label_term_integrable (gaussian x) p) (mass_term_integrable _ _)]
  rw [integral_finsetSum _ (fun i _ => (term_integrable (gaussian x) _
    ((gaussian x).pos i) ((gaussian x).meas i) ((gaussian x).pair i i)).const_mul _)]
  apply congrArg (fun r => r - divergence p x)
  apply Finset.sum_congr rfl
  intro i _
  change (∫ y, p.pmf i * term (likelihood (x i) y) ∂stdGaussian E) = _
  rw [integral_const_mul,gaussian_term]

run_cmd do
  for result in #[``gaussian_term, ``gaussian_info] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
