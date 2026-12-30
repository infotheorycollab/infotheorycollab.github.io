import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Tests

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Matrix

noncomputable def xyz (a b c : ℝ) : Source 3 := WithLp.toLp 2 ![a,b,c]
noncomputable def samples (i : ℕ) := match i with
  | 1 => xyz 1 0 0
  | 2 => xyz 0 1 0
  | 3 => xyz 0 0 1
  | 4 => xyz 2 0 0
  | _ => xyz 0 0 0

noncomputable def sample (n : ℕ) (i : Fin n) := samples i.val

theorem test_one : positionTest 1 (sample 2) ≠ 0 := by
  unfold positionTest
  rw [if_pos (by decide),det_fin_two (shifted (sample 2))]
  norm_num [liftDiff,shifted,det_unique,Matrix.of_apply,
    liftEntry,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,sample,samples,xyz]

theorem test_two : positionTest 2 (sample 3) ≠ 0 := by
  unfold positionTest
  rw [if_pos (by decide),det_fin_three (shifted (sample 3))]
  norm_num [liftDiff,shifted,det_fin_two,Matrix.of_apply,
    liftEntry,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,sample,samples,xyz]

set_option maxHeartbeats 1000000 in
theorem test_three : positionTest 3 (sample 4) ≠ 0 := by
  unfold positionTest
  rw [if_pos le_rfl,det_succ_row_zero (shifted (sample 4))]
  norm_num [liftDiff,shifted,det_fin_three,Matrix.of_apply,Matrix.submatrix_apply,
    liftEntry,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,sample,samples,xyz,Fin.succAbove]

set_option maxHeartbeats 1000000 in
theorem test_four : positionTest 4 (sample 5) ≠ 0 := by
  unfold positionTest
  rw [if_neg (by decide),mul_one,det_succ_row_zero]
  norm_num [liftDiff,det_fin_three,Matrix.of_apply,Matrix.submatrix_apply,
    liftEntry,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,sample,samples,xyz,Fin.succAbove]

noncomputable def exclusion (n : Fin 4) : Exclusion where
  arity := (n.val+1)+1
  test := positionTest (n.val+1)
  analytic := test_analytic _
  witness := by
    refine ⟨sample _,?_⟩
    fin_cases n
    · exact test_one
    · exact test_two
    · exact test_three
    · exact test_four

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
