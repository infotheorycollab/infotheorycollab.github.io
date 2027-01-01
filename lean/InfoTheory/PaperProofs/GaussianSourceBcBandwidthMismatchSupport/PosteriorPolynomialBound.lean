import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic

/-! A finite-variable polynomial growth bound for Gaussian posterior moments. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open MvPolynomial

/-- Evaluating a polynomial whose relevant variables are bounded by B
costs at most a fixed constant times a fixed power of B. The finite set
of relevant variables is supplied by the polynomial itself. -/
theorem exists_gaussianPosteriorPolynomial_abs_le {ι : Type*} (p : MvPolynomial ι ℝ) :
    ∃ t : Finset ι, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ (z : ι → ℝ) (B : ℝ),
      1 ≤ B → (∀ i ∈ t, |z i| ≤ B) → |eval z p| ≤ C * B ^ m := by
  classical
  refine MvPolynomial.induction_on (motive := fun p =>
    ∃ t : Finset ι, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ (z : ι → ℝ) (B : ℝ),
      1 ≤ B → (∀ i ∈ t, |z i| ≤ B) → |eval z p| ≤ C * B ^ m) p ?_ ?_ ?_
  · intro c
    exact ⟨∅, |c|, abs_nonneg _, 0, fun z B _ _ => by simp⟩
  · intro p q hp hq
    obtain ⟨s, C, hC, m, hp⟩ := hp
    obtain ⟨t, E, hE, n, hq⟩ := hq
    refine ⟨s ∪ t, C + E, add_nonneg hC hE, max m n, fun z B hB hz => ?_⟩
    have hp' := hp z B hB (fun i hi => hz i (Finset.mem_union_left _ hi))
    have hq' := hq z B hB (fun i hi => hz i (Finset.mem_union_right _ hi))
    rw [eval_add]
    calc
      _ ≤ |eval z p| + |eval z q| := abs_add_le _ _
      _ ≤ C * B ^ m + E * B ^ n := add_le_add hp' hq'
      _ ≤ (C + E) * B ^ max m n := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left m n)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right m n)) hE)
  · intro p i hp
    obtain ⟨t, C, hC, m, hp⟩ := hp
    refine ⟨insert i t, C, hC, m + 1, fun z B hB hz => ?_⟩
    have hp' := hp z B hB (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hi := hz i (Finset.mem_insert_self i t)
    rw [eval_mul, eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul hp' hi (abs_nonneg _) (mul_nonneg hC (pow_nonneg (zero_le_one.trans hB) _))

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
