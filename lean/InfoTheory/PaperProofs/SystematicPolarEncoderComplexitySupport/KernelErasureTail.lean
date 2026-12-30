import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact finite erasure tails for the Reed–Solomon/MDS kernel. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The probability of at least k erasures among n independent coordinates. -/
noncomputable def kernelErasureTail (z : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => z * kernelErasureTail z n k + (1 - z) * kernelErasureTail z n (k + 1)

theorem kernelErasureTail_zero_of_lt (z : ℝ) {n k : ℕ} (h : n < k) :
    kernelErasureTail z n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [kernelErasureTail, ih (show n < k by omega), ih (show n < k + 1 by omega),
        mul_zero, add_zero]

theorem kernelErasureTail_unit (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    kernelErasureTail z n k ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing k with
  | zero => cases k <;> norm_num [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero => simp [kernelErasureTail]
    | succ k =>
      have hu := ih k
      have hv := ih (k + 1)
      simp only [Set.mem_Icc, kernelErasureTail]
      exact ⟨add_nonneg (mul_nonneg hz.1 hu.1) (mul_nonneg (sub_nonneg.mpr hz.2) hv.1),
        (add_le_add (mul_le_mul_of_nonneg_left hu.2 hz.1)
          (mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hz.2))).trans_eq (by ring)⟩

theorem kernelErasureTail_succIndex_le (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    kernelErasureTail z n (k + 1) ≤ kernelErasureTail z n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero =>
      rw [kernelErasureTail]
      exact (kernelErasureTail_unit z hz (n+1) 1).2
    | succ k =>
      simp only [kernelErasureTail]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih k) hz.1)
        (mul_le_mul_of_nonneg_left (ih (k + 1)) (sub_nonneg.mpr hz.2))

theorem kernelErasureTail_mono {z w : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hzw : z ≤ w) (n k : ℕ) :
    kernelErasureTail z n k ≤ kernelErasureTail w n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero => simp [kernelErasureTail]
    | succ k =>
      simp only [kernelErasureTail]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih k) hz.1)
        (mul_le_mul_of_nonneg_left (ih (k + 1)) (sub_nonneg.mpr hz.2))).trans ?_
      have h := kernelErasureTail_succIndex_le w hw n k
      nlinarith only [mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr h)]

/-- The lower bound is witnessed by the first k erased coordinates. -/
theorem kernelErasureTail_pow_le (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) {n k : ℕ} (hk : k ≤ n) :
    z ^ k ≤ kernelErasureTail z n k := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero => simp [kernelErasureTail]
    | succ k =>
      simp only [kernelErasureTail, pow_succ']
      have h := ih (show k ≤ n by omega)
      exact (mul_le_mul_of_nonneg_left h hz.1).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hz.2) (kernelErasureTail_unit z hz n (k+1)).1))

/-- The finite union bound for the k erased coordinates, with the exact
    binomial factor used by the paper. -/
theorem kernelErasureTail_le_choose_pow (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    kernelErasureTail z n k ≤ (n.choose k : ℝ) * z ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero => simp [kernelErasureTail]
    | succ k =>
      simp only [kernelErasureTail, Nat.choose_succ_succ, Nat.cast_add]
      calc
        _ ≤ z * ((n.choose k : ℝ) * z ^ k) +
          (1 - z) * ((n.choose (k + 1) : ℝ) * z ^ (k + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih k) hz.1)
            (mul_le_mul_of_nonneg_left (ih (k + 1)) (sub_nonneg.mpr hz.2))
        _ ≤ z * ((n.choose k : ℝ) * z ^ k) + 1 * ((n.choose (k+1) : ℝ) * z ^ (k+1)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self 1 hz.1)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1 _))) _
        _ = _ := by rw [pow_succ]; ring

/-- Erasures and receptions exchange the tail and its reflected complement. -/
theorem kernelErasureTail_reflect (z : ℝ) {n k : ℕ} (h : k ≤ n + 1) :
    1 - kernelErasureTail z n k = kernelErasureTail (1-z) n (n + 1 - k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [kernelErasureTail]
    | succ k =>
      have hk : k = 0 := by omega
      subst k
      simp [kernelErasureTail]
  | succ n ih =>
    cases k with
    | zero =>
      rw [kernelErasureTail, Nat.sub_zero,
        kernelErasureTail_zero_of_lt (1-z) (Nat.lt_succ_self (n+1)), sub_self]
    | succ k =>
      by_cases hk : k ≤ n
      · have h1 := ih (show k ≤ n + 1 by omega)
        have h2 := ih (show k + 1 ≤ n + 1 by omega)
        rw [show n + 1 - k = (n-k)+1 by omega] at h1
        rw [show n + 1 - (k + 1) = n-k by omega] at h2
        rw [show n + 1 + 1 - (k+1) = (n-k)+1 by omega]
        simp only [kernelErasureTail]
        rw [← h1, ← h2]
        ring
      · have he : n+1+1-(k+1) = 0 := by omega
        rw [he, kernelErasureTail_zero_of_lt z (show n+1 < k+1 by omega)]
        simp [kernelErasureTail]

/-- The extremal lower branch erases only if all coordinates are erased. -/
theorem kernelErasureTail_all (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    kernelErasureTail z n n = z ^ n := by
  refine le_antisymm ?_ (kernelErasureTail_pow_le z hz le_rfl)
  simpa only [Nat.choose_self, Nat.cast_one, one_mul] using kernelErasureTail_le_choose_pow z hz n n

/-- The extremal upper branch erases if at least one coordinate is erased. -/
theorem kernelErasureTail_any (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    kernelErasureTail z n 1 = 1 - (1 - z) ^ n := by
  have h := kernelErasureTail_reflect z (k := 1) (n := n) (by omega)
  rw [Nat.add_sub_cancel, kernelErasureTail_all (1-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩] at h
  linarith only [h]

/-- Across the n erasure branches, the mean one-step erasure probability
    is exactly the original channel's erasure probability. -/
theorem kernelErasureTail_sum (z : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, kernelErasureTail z n (k + 1)) = (n : ℝ) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (∑ k ∈ Finset.range (n+1), kernelErasureTail z n k) = 1 + n * z := by
      rw [Finset.sum_range_succ', kernelErasureTail, ih]
      ring
    have h1 : (∑ k ∈ Finset.range (n+1), kernelErasureTail z n (k+1)) = n * z := by
      rw [Finset.sum_range_succ, ih, kernelErasureTail_zero_of_lt z (by omega), add_zero]
    simp only [kernelErasureTail, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, Nat.cast_succ]
    ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
