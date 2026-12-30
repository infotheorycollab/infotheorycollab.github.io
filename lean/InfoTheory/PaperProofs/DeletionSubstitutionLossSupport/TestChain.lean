import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Posterior

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

variable (A B : Test ι) (p : ProbDist ι)

theorem info_swap : info (product A B) p = info (product B A) p := by
  have he (z : A.Space × B.Space) :
      density (product A B) p z = density (product B A) p z.swap := by
    simp only [density,mass,product,Prod.fst_swap,Prod.snd_swap,mul_comm]
  unfold info
  exact (integral_congr_ae (Filter.Eventually.of_forall he)).trans
    (integral_prod_swap (μ := B.base) (ν := A.base) (density (product B A) p))

theorem integrate_second (y : A.Space) :
    ∫ z, density (product A B) p (y,z) ∂B.base =
      density A p y + mass A p y * info B (posterior A p y) := by
  simp_rw [posterior_density A B p y]
  have h (i : ι) : Integrable (fun z =>
      p.pmf i * A.L i y * (log (A.L i y) - log (mass A p y)) * B.L i z) B.base :=
    (row_integrable B i).const_mul _
  rw [integral_add (integrable_finsetSum _ (fun i _ => h i))
    ((density_integrable B _).const_mul _),integral_finsetSum _ (fun i _ => h i),
    integral_const_mul,density_ratio A]
  simp only [integral_const_mul,B.total,mul_one,info]

theorem posterior_integrable : Integrable
    (fun y => mass A p y * info B (posterior A p y)) A.base := by
  have h : Integrable (fun z : A.Space × B.Space => density (product A B) p z)
      (A.base.prod B.base) := density_integrable (product A B) p
  apply (h.integral_prod_left.sub (density_integrable A p)).congr
  filter_upwards with y
  simp only [Pi.sub_apply,integrate_second A B p,add_sub_cancel_left]

theorem info_chain :
    info (product A B) p = info A p + ∫ y, mass A p y * info B (posterior A p y) ∂A.base := by
  have h : Integrable (fun z : A.Space × B.Space => density (product A B) p z)
      (A.base.prod B.base) := density_integrable (product A B) p
  rw [show info (product A B) p = ∫ y, ∫ z, density (product A B) p (y,z) ∂B.base ∂A.base
      from integral_prod _ h]
  simp_rw [integrate_second A B p]
  rw [integral_add (density_integrable A p) (posterior_integrable A B p)]
  rfl

run_cmd do
  for result in #[``info_swap, ``integrate_second, ``posterior_integrable, ``info_chain] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
