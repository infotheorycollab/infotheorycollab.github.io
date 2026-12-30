import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Divergence
import Mathlib.MeasureTheory.Integral.Prod

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

/-- An experiment with positive likelihoods and finite pairwise second moments
relative to a common probability reference. -/
structure Test (ι : Type) where
  Space : Type
  measurableSpace : MeasurableSpace Space
  base : Measure Space
  prob : IsProbabilityMeasure base
  L : ι → Space → ℝ
  pos : ∀ i y, 0 < L i y
  meas : ∀ i, Measurable (L i)
  total : ∀ i, ∫ y, L i y ∂base = 1
  pair : ∀ i j, Integrable (fun y => L i y * L j y) base

attribute [instance] Test.measurableSpace Test.prob

variable (A : Test ι) (p : ProbDist ι)

theorem row_integrable (i : ι) : Integrable (A.L i) A.base := by
  by_contra h
  exact one_ne_zero ((A.total i).symm.trans (integral_undef h))

noncomputable def product (A B : Test ι) : Test ι where
  Space := A.Space × B.Space
  measurableSpace := inferInstance
  base := A.base.prod B.base
  prob := inferInstance
  L i z := A.L i z.1 * B.L i z.2
  pos i z := mul_pos (A.pos i _) (B.pos i _)
  meas i := ((A.meas i).comp measurable_fst).mul ((B.meas i).comp measurable_snd)
  total i := by
    rw [integral_prod_mul,A.total,B.total,one_mul]
  pair i j := by
    apply ((A.pair i j).mul_prod (B.pair i j)).congr
    filter_upwards with z
    exact mul_mul_mul_comm _ _ _ _

noncomputable def mass (y : A.Space) := ∑ i, p.pmf i * A.L i y

theorem mass_pos (y : A.Space) : 0 < mass A p y := by
  have hp : ∃ i, 0 < p.pmf i := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [p.sum_one] at hh
    norm_num at hh
  obtain ⟨i,hi⟩ := hp
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p.nonneg i) (A.pos _ _).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (A.pos _ _)⟩

theorem mass_integrable : Integrable (mass A p) A.base := by
  unfold mass
  exact integrable_finsetSum _ fun i _ => (row_integrable A i).const_mul _

theorem mass_total : ∫ y, mass A p y ∂A.base = 1 := by
  unfold mass
  rw [integral_finsetSum _ fun i _ => (row_integrable A i).const_mul _]
  simp [integral_const_mul,A.total,p.sum_one]

noncomputable def posterior (y : A.Space) : ProbDist ι where
  pmf i := p.pmf i * A.L i y / mass A p y
  nonneg i := div_nonneg (mul_nonneg (p.nonneg i) (A.pos i y).le) (mass_pos A p y).le
  sum_one := by rw [← Finset.sum_div]; exact div_self (mass_pos A p y).ne'

noncomputable def term (t : ℝ) := t * log t
noncomputable def density (y : A.Space) :=
  (∑ i, p.pmf i * term (A.L i y)) - term (mass A p y)

noncomputable def info := ∫ y, density A p y ∂A.base

run_cmd do
  for result in #[``row_integrable, ``mass_pos, ``mass_integrable, ``mass_total] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
