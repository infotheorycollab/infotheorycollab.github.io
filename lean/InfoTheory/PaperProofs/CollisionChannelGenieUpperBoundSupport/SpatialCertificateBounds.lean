import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialCertificate0551

/-! Boundedness of the second Bernstein potential of the printed certificate. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

/-- The normalized coefficients of the second potential are at most three,
and its Bernstein weights are nonnegative and sum to one for x ≥ 0. -/
theorem certificate0551PsiTwo_le_three (x : ℝ) (hx : 0 ≤ x) :
    certificate0551PsiTwo x ≤ 3 := by
  let z := Real.exp (-(7 / 20 : ℝ) * x)
  have hz₀ : 0 ≤ z := (Real.exp_pos _).le
  have hz₁ : 0 ≤ 1 - z := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  let w (k : Fin 13) :=
    ((12 : ℕ).choose k : ℝ) * z ^ (k : ℕ) * (1 - z) ^ (12 - (k : ℕ))
  have hw (k : Fin 13) : 0 ≤ w k := by
    dsimp [w]
    positivity
  have hsum : ∑ k : Fin 13, w k = 1 := by
    dsimp only [w]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => ((12 : ℕ).choose k : ℝ) * z ^ k * (1 - z) ^ (12 - k))]
    have h := add_pow z (1 - z) 12
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl (fun _ _ => by ring)).trans h.symm
  have hcoeff (k : Fin 13) : certificate0551CoefficientsTwo k ≤ 3000000 := by
    fin_cases k <;> norm_num [certificate0551CoefficientsTwo]
  have hpoly : (∑ k, certificate0551CoefficientsTwo k * w k) ≤ 3000000 := by
    calc
      _ ≤ ∑ k, (3000000 : ℝ) * w k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcoeff k) (hw k)
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
  change (∑ k : Fin 13, certificate0551CoefficientsTwo k * ((12 : ℕ).choose k : ℝ) *
    z ^ (k : ℕ) * (1 - z) ^ (12 - (k : ℕ))) / 1000000 ≤ 3
  calc
    _ = (∑ k, certificate0551CoefficientsTwo k * w k) / 1000000 := by
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by dsimp [w]; ring
    _ ≤ (3000000 : ℝ) / 1000000 := div_le_div_of_nonneg_right hpoly (by norm_num)
    _ = 3 := by norm_num

open Lean Elab Command in
run_cmd do
  let n := ``certificate0551PsiTwo_le_three
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
