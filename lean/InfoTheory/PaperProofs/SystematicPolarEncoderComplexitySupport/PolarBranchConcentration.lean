import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.UniformWordDeviation
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTwoStage

/-! Exact fair-branch concentration at any margin about half the depth. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem branchCount_eq_sum {n : ℕ} (b : Bool) (w : Word n) :
    (List.ofFn w).count b = ∑ j, if w j = b then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨c,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective w
    change (List.ofFn (Fin.cons c u)).count b =
      ∑ j : Fin (n + 1), if (Fin.cons c u : Word (n + 1)) j = b then (1 : ℕ) else 0
    simp only [List.ofFn_cons, List.count_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ih]
    cases c <;> cases b <;> simp [Nat.add_comm]

/-- The fraction of fair polar words with either branch count far from half
    the depth is bounded by its exact finite variance of n/4. -/
theorem wordEventFraction_branch_deviation (b : Bool) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    wordEventFraction (fun w : Word n => d ≤ |((List.ofFn w).count b : ℝ) - (n : ℝ) / 2|) ≤
      (n : ℝ) / (4 * d ^ 2) := by
  classical
  let f (c : Bool) := (if c = b then (1 : ℝ) else 0) - 1 / 2
  have hMean : ∑ c, f c = 0 := by cases b <;> norm_num [f, Fintype.sum_bool]
  have hSquare : (∑ c, f c ^ 2) / (Fintype.card Bool : ℝ) = 1 / 4 := by
    cases b <;> norm_num [f, Fintype.sum_bool, Fintype.card_bool]
  have hSum (w : Word n) : (∑ j, f (w j)) = ((List.ofFn w).count b : ℝ) - (n : ℝ) / 2 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [branchCount_eq_sum, Nat.cast_sum]
    have hCast (j : Fin n) : ((if w j = b then (1 : ℕ) else 0 : ℕ) : ℝ) =
        (if w j = b then 1 else 0) := by split_ifs <;> norm_num
    simp only [hCast]
    ring
  have h := uniformWord_deviation_bound f hMean n d hd
  rw [hSquare] at h
  simp_rw [hSum, Fintype.card_bool] at h
  unfold wordEventFraction
  exact h.trans_eq (by field_simp [hd.ne'])

theorem wordEventFraction_branch_below (b : Bool) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    wordEventFraction (fun w : Word n => ((List.ofFn w).count b : ℝ) ≤ (n : ℝ) / 2 - d) ≤
      (n : ℝ) / (4 * d ^ 2) := by
  refine (wordEventFraction_mono (larger := fun w : Word n =>
    d ≤ |((List.ofFn w).count b : ℝ) - (n : ℝ) / 2|) ?_).trans
    (wordEventFraction_branch_deviation b n hd)
  intro w hw
  rw [abs_of_nonpos (by linarith only [hw,hd])]
  linarith only [hw]

theorem wordEventFraction_branch_above (b : Bool) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    wordEventFraction (fun w : Word n => (n : ℝ) / 2 + d ≤ ((List.ofFn w).count b : ℝ)) ≤
      (n : ℝ) / (4 * d ^ 2) := by
  refine (wordEventFraction_mono (larger := fun w : Word n =>
    d ≤ |((List.ofFn w).count b : ℝ) - (n : ℝ) / 2|) ?_).trans
    (wordEventFraction_branch_deviation b n hd)
  intro w hw
  rw [abs_of_nonneg (by linarith only [hw,hd])]
  linarith only [hw]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
