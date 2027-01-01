module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

open scoped BigOperators

/-- Coefficient of the drift at stage `j` in a later row `i` of an exponential
Runge–Kutta tableau, with the incoming step state held fixed. Stages and rows
are zero-based; the final row is the step output. -/
def localDriftCoeff (α β : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if j < i then
    β i j + ∑ l : Fin i, α i l * localDriftCoeff α β j l
  else 0
termination_by i
decreasing_by exact l.isLt

/-- The actual single-step row recurrence, taking the evaluated drift values
as inputs so that expansion does not reevaluate any oracle call. -/
def linearStage (φ : ℕ → ℝ) (α β : ℕ → ℕ → ℝ) (start : ℝ) (v : ℕ → ℝ)
    (i : ℕ) : ℝ :=
  φ i * start + ∑ l : Fin i, (α i l * linearStage φ α β start v l + β i l * v l)
termination_by i
decreasing_by exact l.isLt

theorem linearStage_driftPerturbation
    (φ : ℕ → ℝ) (α β : ℕ → ℕ → ℝ) (start : ℝ) (v : ℕ → ℝ)
    (j i : ℕ) (bump : ℝ) :
    linearStage φ α β start (fun l => v l + if l = j then bump else 0) i -
      linearStage φ α β start v i = localDriftCoeff α β j i * bump := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [linearStage, linearStage, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hsum : ∀ l : Fin i,
        α i l * linearStage φ α β start (fun k => v k + if k = j then bump else 0) l +
          β i l * (v l + if l.val = j then bump else 0) -
          (α i l * linearStage φ α β start v l + β i l * v l) =
          (α i l * localDriftCoeff α β j l) * bump +
            β i l * (if l.val = j then bump else 0) := by
      intro l
      linear_combination (α i l) * (ih l l.isLt)
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [localDriftCoeff]
    split_ifs with hj
    · have hsingle : (∑ l : Fin i, β i l * (if l.val = j then bump else 0)) =
          β i j * bump := by
        rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro l _ hl
          have hne : l.val ≠ j := fun h => hl (Fin.ext h)
          simp [hne]
        · simp
      rw [hsingle]
      ring
    · have h₀ (l : Fin i) : l.val ≤ j := by omega
      simp_rw [show ∀ l : Fin i, localDriftCoeff α β j l = 0 from fun l => by
        rw [localDriftCoeff, ite_eq_right (Nat.not_lt.mpr (h₀ l))]]
      have hn (l : Fin i) : l.val ≠ j := by omega
      simp [hn]

theorem localDriftCoeff_zero (α β : ℕ → ℕ → ℝ) {j i : ℕ} (h : i ≤ j) :
    localDriftCoeff α β j i = 0 := by
  rw [localDriftCoeff, ite_eq_right (Nat.not_lt.mpr h)]

private theorem sum_geometric_range (a : ℝ) (n : ℕ) :
    a + ∑ k ∈ Finset.range n, a * (a * (1 + a) ^ k) = a * (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

/-- The exact path-count factor, with no constant depending on the stage count. -/
theorem localDriftCoeff_abs_le {α β : ℕ → ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    {j i : ℕ} (h : j < i)
    (hα : ∀ row col, row ≤ i → col < row → |α row col| ≤ a)
    (hβ : ∀ row, j < row → row ≤ i → |β row j| ≤ a) :
    |localDriftCoeff α β j i| ≤ a * (1 + a) ^ (i - j - 1) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [localDriftCoeff, ite_eq_left h]
    let q := i - j - 1
    have hsplit : i = j + 1 + q := by dsimp [q]; omega
    rw [Fin.sum_univ_eq_sum_range (fun l => α i l * localDriftCoeff α β j l)]
    change |_| ≤ a * (1 + a) ^ q
    calc
      |_| ≤ |β i j| + ∑ l ∈ Finset.range i, |α i l * localDriftCoeff α β j l| := by
        exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ = |β i j| + ∑ k ∈ Finset.range q,
          |α i (j + 1 + k) * localDriftCoeff α β j (j + 1 + k)| := by
        have hzero' : (∑ l ∈ Finset.range (j + 1), |α i l * localDriftCoeff α β j l|) = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          rw [localDriftCoeff_zero α β (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hl),
            mul_zero, abs_zero]
        have hadd := Finset.sum_range_add
          (f := fun l => |α i l * localDriftCoeff α β j l|) (j + 1) q
        rw [hzero', zero_add] at hadd
        simpa only [← hsplit] using congrArg (fun y => |β i j| + y) hadd
      _ ≤ a + ∑ k ∈ Finset.range q, a * (a * (1 + a) ^ k) := by
        apply add_le_add (hβ i h le_rfl)
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hji : j < j + 1 + k := by omega
        have hki : j + 1 + k < i := by omega
        rw [abs_mul]
        apply mul_le_mul (hα i _ le_rfl hki) _ (abs_nonneg _) ha
        have hkcoeff := ih _ hki hji
          (fun row col hrow hcol => hα row col (hrow.trans hki.le) hcol)
          (fun row hjrow hrow => hβ row hjrow (hrow.trans hki.le))
        simpa [show j + 1 + k - j - 1 = k by omega] using hkcoeff
      _ = a * (1 + a) ^ q := sum_geometric_range a q

/-- Earlier drift coefficients propagate with the successive zero-drift
boundary scalings, whose ratios telescope. -/
theorem stepScale_telescope (κ : ℕ → ℝ) (hκ : ∀ i, κ i ≠ 0) (first count : ℕ) :
    (∏ i : Fin count, κ (first + i + 1) / κ (first + i)) =
      κ (first + count) / κ first := by
  induction count with
  | zero => simp [hκ]
  | succ count ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_succ, ih]
    field_simp [hκ]

/-- Propagation of a completed within-step coefficient through a single scalar
state uses the ratio of the destination and source zero-drift scalings. -/
theorem propagatedDriftCoeff_abs_le {α β : ℕ → ℕ → ℝ} {a source target : ℝ}
    (ha : 1 ≤ a) (hsourceInv : |source|⁻¹ ≤ a)
    (htarget : |target| ≤ a) {j i sMax : ℕ} (h : j < i) (hi : i ≤ sMax)
    (hα : ∀ row col, row ≤ i → col < row → |α row col| ≤ a)
    (hβ : ∀ row, j < row → row ≤ i → |β row j| ≤ a) :
    |(target / source) * localDriftCoeff α β j i| ≤ a ^ 3 * (1 + a) ^ (sMax - 1) := by
  have ha0 : 0 ≤ a := by linarith
  have hr : |target / source| ≤ a ^ 2 := by
    rw [abs_div, div_eq_mul_inv, pow_two]
    exact mul_le_mul htarget hsourceInv (inv_nonneg.mpr (abs_nonneg _)) ha0
  have hq : a * (1 + a) ^ (i - j - 1) ≤ a * (1 + a) ^ (sMax - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) ha0
  rw [abs_mul]
  calc
    _ ≤ a ^ 2 * (a * (1 + a) ^ (sMax - 1)) :=
      mul_le_mul hr ((localDriftCoeff_abs_le ha0 h hα hβ).trans hq)
        (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
