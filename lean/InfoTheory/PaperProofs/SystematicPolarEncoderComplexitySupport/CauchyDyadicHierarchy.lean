import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.DyadicInteractionPartition
import Mathlib.Tactic.Ring

/-! The contiguous dyadic hierarchy used by the circular Cauchy circuit. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The top has eight boxes, and each subsequent level splits them in two. -/
def dyadicLevelBoxes (j : ℕ) : ℕ := 8 * 2 ^ j

/-- Each split halves the number of samples in each box. -/
def dyadicLevelWidth (B D j : ℕ) : ℕ := B * 2 ^ (D - j)

theorem dyadicLevelBoxes_succ (j : ℕ) : dyadicLevelBoxes (j + 1) = 2 * dyadicLevelBoxes j := by
  unfold dyadicLevelBoxes
  rw [pow_succ]
  ring

theorem dyadicLevelWidth_succ (B D j : ℕ) (hj : j < D) :
    dyadicLevelWidth B D j = dyadicLevelWidth B D (j + 1) * 2 := by
  unfold dyadicLevelWidth
  rw [show D - j = (D - (j + 1)) + 1 by omega, pow_succ, Nat.mul_assoc]

theorem dyadicLevel_size (B D j : ℕ) (hj : j ≤ D) :
    dyadicLevelBoxes j * dyadicLevelWidth B D j = dyadicLevelBoxes D * B := by
  simp only [dyadicLevelBoxes, dyadicLevelWidth]
  rw [show 2 ^ D = 2 ^ j * 2 ^ (D - j) by rw [← pow_add, Nat.add_sub_of_le hj]]
  ring

/-- The containing box is the quotient by its contiguous width. -/
def dyadicLevelBoxOf {B D j : ℕ} (hB : 0 < B) (hj : j ≤ D) (i : Fin (dyadicLevelBoxes D * B)) :
    Fin (dyadicLevelBoxes j) :=
  ⟨i.val / dyadicLevelWidth B D j, (Nat.div_lt_iff_lt_mul (Nat.mul_pos hB (by positivity))).mpr
    (by
      change i.val < dyadicLevelBoxes j * dyadicLevelWidth B D j
      rw [dyadicLevel_size B D j hj]
      exact i.isLt)⟩

theorem dyadicLevelBoxOf_parent {B D j : ℕ} (hB : 0 < B) (hj : j < D)
    (i : Fin (dyadicLevelBoxes D * B)) :
    dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) (dyadicLevelBoxOf hB hj i)) =
      dyadicLevelBoxOf hB (Nat.le_of_lt hj) i := by
  apply Fin.ext
  change (i.val / dyadicLevelWidth B D (j + 1)) / 2 = i.val / dyadicLevelWidth B D j
  rw [Nat.div_div_eq_div_mul, dyadicLevelWidth_succ B D j hj]

/-- Nearness at a finer level implies nearness at the actual parent level. -/
theorem dyadicLevelBox_near_parent {B D j : ℕ} (hB : 0 < B) (hj : j < D)
    (i k : Fin (dyadicLevelBoxes D * B))
    (hNear : cyclicBoxesNear (dyadicLevelBoxOf hB hj i) (dyadicLevelBoxOf hB hj k)) :
    cyclicBoxesNear (dyadicLevelBoxOf hB (Nat.le_of_lt hj) i) (dyadicLevelBoxOf hB (Nat.le_of_lt hj) k) := by
  have hCast : cyclicBoxesNear (Fin.cast (dyadicLevelBoxes_succ j) (dyadicLevelBoxOf hB hj i))
      (Fin.cast (dyadicLevelBoxes_succ j) (dyadicLevelBoxOf hB hj k)) := by
    rw [cyclicBoxesNear_iff] at hNear ⊢
    simpa only [Fin.val_cast, ← dyadicLevelBoxes_succ] using hNear
  have hNext := cyclicBoxesNear_parent hCast
  rwa [dyadicLevelBoxOf_parent hB hj i, dyadicLevelBoxOf_parent hB hj k] at hNext

/-- The actual quotient-indexed hierarchy assigns every far pair to one
    interaction level. Pairs that stay near through the leaf use direct sums. -/
theorem dyadicLevelBox_first_separation {B D : ℕ} (hB : 0 < B)
    (i k : Fin (dyadicLevelBoxes D * B)) :
    (by
      classical
      let near (j : ℕ) := if h : j ≤ D then
        cyclicBoxesNear (dyadicLevelBoxOf hB h i) (dyadicLevelBoxOf hB h k) else False
      exact near D ∨ ∃! j : ℕ, j ≤ D ∧ ¬near j ∧ (j = 0 ∨ near (j - 1))) := by
  classical
  dsimp only
  refine dyadic_pair_first_separation
    (fun j => if h : j ≤ D then
      cyclicBoxesNear (dyadicLevelBoxOf hB h i) (dyadicLevelBoxOf hB h k) else False) D ?_
  intro j hj
  simp only [dite_eq_left (show j + 1 ≤ D from hj), dite_eq_left (Nat.le_of_lt hj)]
  exact dyadicLevelBox_near_parent hB hj i k

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
