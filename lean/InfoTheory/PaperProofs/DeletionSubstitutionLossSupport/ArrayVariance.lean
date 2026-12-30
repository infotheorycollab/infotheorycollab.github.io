import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OrientedWords
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
noncomputable section

def expectation (P : ProbDist α) (f : α → ℝ) := ∑ z, P.pmf z * f z

theorem centered_sq (P : ProbDist α) (f : α → ℝ) :
    expectation P (fun x => (f x-expectation P f)^2) =
      expectation P (fun x => f x ^2) - expectation P f ^2 := by
  let c := expectation P f
  have he (x) : P.pmf x * (f x - c)^2 =
      P.pmf x * f x ^ 2 - P.pmf x * f x * (2*c) + P.pmf x * c^2 := by ring
  change (∑ x, P.pmf x * (f x-c)^2) = (∑ x, P.pmf x * f x^2) - c^2
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ProbDist.sum_one,one_mul]
  unfold c expectation
  ring

theorem expectation_abs (P : ProbDist α) (f : α → ℝ) :
    expectation P (fun x => |f x|) ≤ √(expectation P (fun x => f x^2)) := by
  have h := centered_sq P (fun x => |f x|)
  simp only [sq_abs] at h
  apply le_sqrt_of_sq_le
  exact sub_nonneg.mp (h ▸ (show 0 ≤ expectation P (fun x =>
    (|f x|-expectation P (fun x => |f x|))^2) from
      Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)))

theorem centered_array (P : ι → ProbDist α) (f : ι → α → ℝ)
    (h : ∀ i, expectation (P i) (f i) = 0) :
    expectation (arrayLaw P) (fun x => (∑ i, f i (x i))^2) =
      ∑ i, expectation (P i) (fun a => f i a ^2) := by
  simp only [expectation,sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact array_single P i (fun a => f i a * f i a)
  intro j _ hj
  rw [array_pair P hj (f j) (f i)]
  exact mul_eq_zero_of_left (h j) _

theorem array_deviation (P : ι → ProbDist α) (f : ι → α → ℝ) {B : ℝ}
    (h : ∀ i a, f i a ∈ Set.Icc (0:ℝ) B) :
    expectation (arrayLaw P) (fun x => |(∑ i, f i (x i)) - ∑ i, expectation (P i) (f i)|) ≤
      √(B * ∑ i, expectation (P i) (f i)) := by
  let g (i) (a) := f i a - expectation (P i) (f i)
  have he (i) : expectation (P i) (g i) = 0 := by
    simp [expectation,g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ProbDist.sum_one]
  simp only [← Finset.sum_sub_distrib]
  apply le_trans (expectation_abs (arrayLaw P) (fun x => ∑ i, g i (x i)))
  apply sqrt_le_sqrt
  rw [centered_array P g he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold g
  rw [centered_sq]
  apply le_trans (sub_le_self _ (sq_nonneg _))
  unfold expectation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [mul_left_comm B,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i a).2 (h i a).1)
    ((P i).nonneg _)

end

run_cmd do
  for result in #[``centered_sq, ``expectation_abs, ``centered_array, ``array_deviation] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
