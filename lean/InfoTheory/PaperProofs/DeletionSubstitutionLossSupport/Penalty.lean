import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BridgeCoupling

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem count_variance {p : ℝ} (hp : p ∈ Interior) (n : ℕ) :
    ∑ u, (masks hp n).pmf u * ((count u:ℝ)-n*p)^2 = n*p*(1-p) := by
  induction n with
  | zero =>
    have h0 (u : Word 0) : count u = 0 := by simp [count,survivors]
    simp [h0]
  | succ n ih =>
    rw [mask_expectation]
    have h0 : count (bit false) = 0 := rfl
    have h1 : count (bit true) = 1 := rfl
    simp only [count_append,h0,h1,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
    calc
      _ = ∑ u, ((masks hp n).pmf u * ((count u:ℝ)-n*p)^2 + (masks hp n).pmf u * (p*(1-p))) := by
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,ih,← Finset.sum_mul,ProbDist.sum_one]; ring

theorem expected_scale {p : ℝ} (hp : p ∈ Interior) {n : ℕ} (hn : 1 < n) (w : ℝ) :
    ∑ u, (masks hp n).pmf u * timeScale n (count u) w = n*p*(1-p)/w^2 := by
  have hh : (1:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)-1 ≠ 0 := by linarith
  calc
    _ = ∑ u, (((masks hp n).pmf u * count u * (n-2*n*p) + (masks hp n).pmf u * (n*p)^2 -
        (masks hp n).pmf u * ((count u:ℝ)-n*p)^2) / ((n:ℝ)-1) / w^2) := by
      apply Finset.sum_congr rfl
      intro u _
      unfold timeScale
      ring
    _ = _ := by
      rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul,count_mean,ProbDist.sum_one,count_variance]
      congr 1
      rw [div_eq_iff he]
      ring

noncomputable def penalty (n k : ℕ) (q w : ℝ) :=
  1 + timeScale n k w + (((k:ℝ)-n*q)/w)^2

theorem expected_penalty {p : ℝ} (hp : p ∈ Interior) {n : ℕ} (hn : 1 < n) (w : ℝ) :
    ∑ u, (masks hp n).pmf u * penalty n (count u) p w = 1 + 2 * (n*p*(1-p)/w^2) := by
  simp only [penalty,mul_add,mul_one,div_pow,← mul_div_assoc,Finset.sum_add_distrib]
  rw [← Finset.sum_div,count_variance,expected_scale hp hn,ProbDist.sum_one]
  ring

theorem second_bound (A : ArrayData ι) (j : ℕ) (hn : 1 < A.n j) (hw : 0 < A.w j) :
    ∫ x, ‖x‖^2 ∂(countLaw A j : Measure (EuclideanSpace ℝ ι)) ≤
      (Fintype.card ι : ℝ) * timeScale (A.n j) (A.k j) (A.w j) := by
  rw [count_integral]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [mean_sum]
  have ht : 0 ≤ timeScale (A.n j) (A.k j) (A.w j) := by
    have ha : (1:ℝ) < A.n j := by exact_mod_cast hn
    exact div_nonneg (div_nonneg (mul_nonneg (A.bounds j).1 (sub_nonneg.mpr (A.bounds j).2))
      (sub_nonneg.mpr ha.le)) (sq_nonneg _)
  apply le_trans (b := ∑ _i : ι, timeScale (A.n j) (A.k j) (A.w j)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  have he (σ : Shuffle (A.n j)) :
      countVector A j σ i = score (contrast (A.s j) (Pi.single i 1) (A.w j)) (A.x j ∘ σ) := by
    rw [contrast_score _ _ _ (A.x j ∘ σ) ((Equiv.sum_comp σ (A.x j)).trans (A.weight j))]
    simp [countVector,Pi.single_apply]
  simp_rw [he]
  rw [mask_variance hn (contrast_sum (by omega) _ _ _) (A.binary j) (A.weight j)]
  change variance _ _ ≤ _
  rw [contrast_variance hn _ hw _ (A.nested j)]
  simp [Pi.single_apply]
  apply mul_le_of_le_one_right ht
  nlinarith [sq_nonneg (fraction (A.s j i) - 1/2)]

run_cmd do
  for result in #[``count_variance, ``expected_scale, ``expected_penalty, ``second_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
