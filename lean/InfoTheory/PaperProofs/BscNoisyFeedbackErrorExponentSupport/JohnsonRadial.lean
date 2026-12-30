import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonEigen

/-! Radiality and normalization of the slice projections. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Matrix Finset Family
variable {n w i j : ℕ}

theorem lift_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hn : 2*w ≤ n) (hi : i ≤ w) (F G : Mat n w →ₗ[ℝ] V)
    (h : ∀ j ≤ i, F (gram n w j) = G (gram n w j)) :
    F ((tower n w hn).P i) = G ((tower n w hn).P i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh := h i le_rfl
    rw [gram_decomp hn hi,Finset.sum_range_succ,map_add,map_add,map_smul,map_smul,
      map_sum,map_sum] at hh
    have he (j) (hj : j ∈ range i) :
        F (eigen n w i j • (tower n w hn).P j) = G (eigen n w i j • (tower n w hn).P j) := by
      have hj' := mem_range.mp hj
      rw [map_smul,map_smul,ih j hj' (hj'.le.trans hi) (fun k hk => h k (hk.trans hj'.le))]
    rw [Finset.sum_congr rfl he] at hh
    exact smul_right_injective _ (eigen_top hn hi).ne' (add_left_cancel hh)

theorem radial (hn : 2*w ≤ n) (hi : i ≤ w) {x y x' y' : Slice n w}
    (h : (x.val ∩ y.val).card = (x'.val ∩ y'.val).card) :
    (tower n w hn).P i x y = (tower n w hn).P i x' y' := by
  apply lift_linear hn hi (Matrix.entryLinearMap ℝ ℝ x y) (Matrix.entryLinearMap ℝ ℝ x' y')
  intro j _
  change gram n w j x y = gram n w j x' y'
  rw [gram_apply,gram_apply,h]

theorem diagonal (hn : 2*w ≤ n) (hi : i ≤ w) (x : Slice n w) :
    (n.choose w:ℝ)*(tower n w hn).P i x x = multiplicity n i := by
  have he (y : Slice n w) : (tower n w hn).P i y y = (tower n w hn).P i x x :=
    radial hn hi (by rw [inter_self,inter_self,card_word,card_word])
  have hh := (tower n w hn).size i hi
  simpa only [Matrix.trace,Matrix.diag_apply,he,sum_const,card_univ,card_level,nsmul_eq_mul] using hh

theorem degree_zero (hn : 2*w ≤ n) (x y : Slice n w) :
    (n.choose w:ℝ)*(tower n w hn).P 0 x y = 1 := by
  have hh := congrArg (fun A : Mat n w => A x y) (gram_decomp hn (Nat.zero_le w))
  simpa [gram_apply,eigen] using hh.symm

end
open Lean Elab Command in
run_cmd do
  for result in #[``lift_linear,``radial,``diagonal,``degree_zero] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
