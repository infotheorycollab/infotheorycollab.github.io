import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Observation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

variable (A B : Test ι) (p : ProbDist ι)

theorem term_integrable (f : A.Space → ℝ) (hp : ∀ y, 0 < f y) (hm : Measurable f)
    (h2 : Integrable (fun y => f y * f y) A.base) :
    Integrable (fun y => term (f y)) A.base := by
  apply (h2.add (integrable_const (1:ℝ))).mono' (hm.mul hm.log).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨h1,h2⟩ := Shift.entropy_bracket (hp y)
  change -(f y*f y+1) ≤ f y * log (f y) ∧ f y * log (f y) ≤ f y*f y+1
  constructor <;> nlinarith [hp y]

theorem mass_term_integrable : Integrable (fun y => term (mass A p y)) A.base := by
  apply term_integrable A _ (mass_pos A p)
  · unfold mass
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (A.meas i)
  · simp only [mass,Finset.sum_mul,Finset.mul_sum]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply ((A.pair i j).const_mul (p.pmf i * p.pmf j)).congr
    filter_upwards with y
    ring

theorem label_term_integrable :
    Integrable (fun y => ∑ i, p.pmf i * term (A.L i y)) A.base :=
  integrable_finsetSum _ fun i _ =>
    (term_integrable A _ (A.pos i) (A.meas i) (A.pair i i)).const_mul _

theorem density_integrable : Integrable (density A p) A.base :=
  (label_term_integrable A p).sub (mass_term_integrable A p)

theorem product_mass (y : A.Space) (z : B.Space) :
    mass (product A B) p (y,z) = mass A p y * mass B (posterior A p y) z := by
  change (∑ i, p.pmf i * (A.L i y * B.L i z)) =
    mass A p y * ∑ i, (p.pmf i * A.L i y / mass A p y) * B.L i z
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := mass_pos A p y
  field_simp

theorem density_ratio (y : A.Space) :
    density A p y = ∑ i, p.pmf i * A.L i y * (log (A.L i y) - log (mass A p y)) := by
  simp only [density,term,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← mul_assoc]
  rfl

theorem posterior_density (y : A.Space) (z : B.Space) :
    density (product A B) p (y,z) =
      (∑ i, (p.pmf i * A.L i y * (log (A.L i y) - log (mass A p y))) * B.L i z)
      + mass A p y * density B (posterior A p y) z := by
  rw [density_ratio (product A B) p (y,z),density_ratio B,product_mass A B p y z,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := mass_pos A p y
  rw [show (product A B).L i (y,z) = A.L i y * B.L i z from rfl,
    log_mul (A.pos i y).ne' (B.pos i z).ne',log_mul h.ne' (mass_pos B _ z).ne']
  simp only [posterior]
  field_simp
  <;> ring

run_cmd do
  for result in #[``term_integrable, ``mass_term_integrable, ``label_term_integrable, ``density_integrable, ``product_mass, ``density_ratio, ``posterior_density] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
