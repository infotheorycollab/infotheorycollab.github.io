import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Repeat

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def halfVariance (p : ProbDist ι) (x : ι → E) :=
  ∑ i, p.pmf i * (‖center p x i‖^2/2)

theorem pair_identity (p : ProbDist ι) (x : ι → E) :
    ∑ i, ∑ j, p.pmf i*p.pmf j*‖x i-x j‖^2 = 4 * halfVariance p x := by
  let y := center p x
  have hi (i : ι) : ∑ j, p.pmf j * ⟪y i,y j⟫ = 0 := by
    simpa only [mean,inner_sum,real_inner_smul_right,inner_zero_right] using
      congrArg (fun b => ⟪y i,b⟫) (show mean p y = 0 from center_mean p x)
  let S := ∑ j, p.pmf j * ‖y j‖^2
  have he (i : ι) :
      ∑ j, p.pmf i*p.pmf j*‖x i-x j‖^2 = p.pmf i*‖y i‖^2 + p.pmf i*S := by
    calc
      _ = ∑ j, (p.pmf j * (p.pmf i*‖y i‖^2) - (2*p.pmf i) * (p.pmf j*⟪y i,y j⟫) +
          p.pmf i*(p.pmf j*‖y j‖^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show x i-x j = y i-y j by simp [y,center],norm_sub_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
          ← Finset.mul_sum,hi,p.sum_one]
        unfold S
        ring
  simp_rw [he]
  have hv : halfVariance p x = S/2 := by
    unfold S halfVariance
    rw [Finset.sum_div]
    simp only [y,mul_div_assoc]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,p.sum_one,hv]
  change S + 1*S = _
  ring

theorem pair_bound (p : ProbDist ι) (e : ι → ℝ) (u : ℝ) :
    ∑ i, ∑ j, p.pmf i*p.pmf j*(u+e i+e j) =
    4 * cost p (fun i => u/4+e i/2) := by
  have h (i : ι) : ∑ j, p.pmf i*p.pmf j*(u+e i+e j) =
      p.pmf i*(u+e i) + p.pmf i*cost p e := by
    simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,p.sum_one,cost,
      mul_assoc]
    ring
  simp_rw [h]
  simp only [cost,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,p.sum_one,← mul_div_assoc,
    ← Finset.sum_div]
  ring

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem variance_compare (p : ProbDist ι) (x : ι → E) (z : ι → F)
    {e : ι → ℝ} {u : ℝ} (h : ∀ i j, ‖x i-x j‖^2 ≤ ‖z i-z j‖^2 + u + e i + e j) :
    halfVariance p x ≤ halfVariance p z + cost p (fun i => u/4+e i/2) := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  rw [mul_add, ← pair_identity,← pair_identity,← pair_bound,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [h i j]) (mul_nonneg (p.nonneg _) (p.nonneg _))

run_cmd do
  for result in #[``pair_identity, ``pair_bound, ``variance_compare] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
