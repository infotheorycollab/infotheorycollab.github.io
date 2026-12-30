import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tilt
import InfoTheory.Core.Entropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

noncomputable def mixture (p : ProbDist ι) (x : ι → E) (y : E) :=
  ∑ i, p.pmf i * likelihood (x i) y

theorem mixture_pos (p : ProbDist ι) (x : ι → E) (y : E) : 0 < mixture p x y := by
  have hp : ∃ i, 0 < p.pmf i := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [p.sum_one] at hh
    norm_num at hh
  obtain ⟨i,hi⟩ := hp
  exact Finset.sum_pos' (fun i _ => mul_nonneg (p.nonneg i) (lik_pos _ _).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (lik_pos _ _)⟩

theorem mixture_integrable (p : ProbDist ι) (x : ι → E) :
    Integrable (mixture p x) (stdGaussian E) := by
  unfold mixture
  exact integrable_finsetSum _ (fun i _ => (likelihood_integrable _).const_mul _)

theorem mixture_total (p : ProbDist ι) (x : ι → E) :
    ∫ y, mixture p x y ∂stdGaussian E = 1 := by
  unfold mixture
  rw [integral_finsetSum _ (fun i _ => (likelihood_integrable _).const_mul _)]
  simp [integral_const_mul,likelihood_total,p.sum_one]

theorem mixture_sq (p : ProbDist ι) (x : ι → E) (y : E) :
    mixture p x y ^ 2 = ∑ i, ∑ j, p.pmf i * p.pmf j *
      (likelihood (x i) y * likelihood (x j) y) := by
  simp only [mixture,sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem mixture_integrable_sq (p : ProbDist ι) (x : ι → E) :
    Integrable (fun y => mixture p x y ^ 2) (stdGaussian E) := by
  simp_rw [mixture_sq]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (likelihood_prod_integrable (x i) (x j)).const_mul _

theorem mixture_second (p : ProbDist ι) (x : ι → E) :
    ∫ y, mixture p x y ^ 2 ∂stdGaussian E =
      ∑ i, ∑ j, p.pmf i * p.pmf j * exp ⟪x i,x j⟫ := by
  simp_rw [mixture_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (likelihood_prod_integrable (x i) (x j)).const_mul _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (likelihood_prod_integrable (x i) (x j)).const_mul _)]
  simp [integral_const_mul,likelihood_second]

run_cmd do
  for result in #[``mixture_pos, ``mixture_integrable, ``mixture_total, ``mixture_sq, ``mixture_integrable_sq, ``mixture_second] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
