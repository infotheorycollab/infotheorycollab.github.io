import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectPack

/-! Concentration of arbitrary finite information densities under product laws. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A : Type} [Fintype A]

theorem score_tail (P : ProbDist A) (f : A → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, avg (iidDist P n)
      (fun x => flag (n * (avg P f + ε) < ∑ i, f (x i))) ≤ δ := by
  let Z (a : A) := f a - avg P f
  let V := avg P (fun a => Z a ^ 2)
  have hEZ : ∑ a : A, P.pmf a * Z a = 0 := by
    simp [Z, mul_sub, sum_sub_distrib, ← sum_mul, P.sum_one, avg]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (V / (δ * ε ^ 2)))]
    with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : avg (iidDist P n) (fun x => (∑ i, Z (x i)) ^ 2) = n * V := by
    simp only [sq, sum_mul_sum]
    rw [avg_sum]
    trans ∑ _ : Fin n, V
    · apply sum_congr rfl
      intro i _
      rw [avg_sum, sum_eq_single i]
      · simpa [avg, V, sq] using iidDist_sum_coord P (fun a => Z a * Z a) i
      · intro j _ hji
        rw [avg, iidDist_sum_two_coords P Z Z hji.symm, hEZ, mul_zero]
      · simp
    · simp
  apply le_of_mul_le_mul_left _ (show 0 < (n * ε) ^ 2 by positivity)
  refine le_trans (b := avg (iidDist P n) (fun x => (∑ i, Z (x i)) ^ 2)) ?_ ?_
  · unfold avg
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ((iidDist P n).nonneg _)
    simp only [flag]
    split
    next hx =>
      rw [mul_one]
      have hh : n * ε ≤ ∑ i, Z (x i) := by
        simp only [Z, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold avg
        linarith
      exact pow_le_pow_left₀ (by positivity) hh _
    next => simp [sq_nonneg]
  · rw [hv]
    have hh : V ≤ (n : ℝ) * (δ * ε ^ 2) := (div_le_iff₀ (by positivity)).mp h
    nlinarith only [mul_le_mul_of_nonneg_left hh hn'.le]

end
end InfoTheory.PaperProofs.Dmbc.Direct
