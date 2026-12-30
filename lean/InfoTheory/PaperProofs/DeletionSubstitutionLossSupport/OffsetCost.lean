import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Overlap

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real

theorem shifted_cost (n j : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.range (n+1), mass n (i+j)*f (i+j) ≤
      ∑ i ∈ Finset.range (n+1), mass n i*f i := by
  have h := shift_sum (fun i => mass n i*f i) (n+1) j
  rw [← sub_nonneg, ← Finset.sum_sub_distrib,h]
  apply Finset.sum_nonneg
  intro i _
  have he : mass n (i+(n+1)) = 0 := by simp [mass,Nat.choose_eq_zero_of_lt (show n < i+(n+1) by omega)]
  rw [he,zero_mul,sub_zero]
  exact mul_nonneg (mass_nonneg _ _) (hf _)

/-- A partial matching suffices for the lower bound on information. The
    unmatched offsets have nonnegative cost and need no explicit coupling. -/
theorem offset_cost (n j : ℕ) (hj : 2*(j:ℝ) ≤ √((n:ℝ)+1))
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) {δ : ℝ} (hd : 0 ≤ δ)
    (hp : ∀ i, i+j ≤ n → δ ≤ f i + f (i+j)) :
    δ/4 ≤ ∑ i ∈ Finset.range (n+1), mass n i*f i := by
  have h : 1/2 ≤ 1 - j / √((n:ℝ)+1) := by
    have he : (j:ℝ) / √((n:ℝ)+1) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have he : 1/2 * δ ≤ ∑ i ∈ Finset.range (n+1),
      (mass n i*f i + mass n (i+j)*f (i+j)) := by
    apply le_trans (mul_le_mul_of_nonneg_right (h.trans (overlap n j)) hd)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i+j ≤ n
    · apply le_trans (mul_le_mul_of_nonneg_left (hp i hi)
        (le_min (mass_nonneg _ _) (mass_nonneg _ _)))
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf _))
    have hz : mass n (i+j) = 0 := by simp [mass,Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
    rw [hz,min_eq_right (mass_nonneg _ _),zero_mul,zero_mul,add_zero]
    exact mul_nonneg (mass_nonneg _ _) (hf _)
  rw [Finset.sum_add_distrib] at he
  linarith [shifted_cost n j f hf]

run_cmd do
  for result in #[``shifted_cost, ``offset_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
