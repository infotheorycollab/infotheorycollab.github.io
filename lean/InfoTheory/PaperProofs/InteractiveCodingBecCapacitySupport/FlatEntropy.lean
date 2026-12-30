import InfoTheory.Bridge.CoverThomas

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem negPLogP_formula {p : ℝ} (hp : 0 ≤ p) : negPLogP p = p * (-log2 p) := by
  rcases hp.eq_or_lt with rfl | h
  · simp [negPLogP]
  · simp [negPLogP, not_le.mpr h, log2, mul_neg, neg_mul]

/-- Conditional entropy in bits for a law with a common positive conditional
atom mass. -/
theorem condEntropy_flat {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) (c : ℝ) (hc : 0 < c)
    (hflat : ∀ a b, P.pmf (a,b) = 0 ∨ P.pmf (a,b) = c * P.snd.pmf b) :
    condEntropy P = -log2 c := by
  have hterm (z : A × B) :
      negPLogP (P.pmf z) = P.pmf z * (-log2 c) + P.pmf z * (-log2 (P.snd.pmf z.2)) := by
    rw [negPLogP_formula (P.nonneg z)]
    rcases hflat z.1 z.2 with h0 | hf
    · have hz : P.pmf z = 0 := h0
      simp [hz]
    · by_cases h : P.snd.pmf z.2 = 0
      · have h0 : P.pmf z = 0 := by simpa [h] using hf
        simp [h0]
      · have hp := lt_of_le_of_ne (P.snd.nonneg z.2) (Ne.symm h)
        have hf' : P.pmf z = c * P.snd.pmf z.2 := hf
        rw [show log2 (P.pmf z) = log2 c + log2 (P.snd.pmf z.2) by
          rw [hf', Bridge.log2_mul_pos hc hp]]
        ring
  have hsecond :
      (∑ z : A × B, P.pmf z * (-log2 (P.snd.pmf z.2))) = shannonEntropy P.snd := by
    rw [Fintype.sum_prod_type_right]
    unfold shannonEntropy
    exact Finset.sum_congr rfl fun b _ => by
      change (∑ a : A, P.pmf (a,b) * (-log2 (P.snd.pmf b))) = _
      rw [← Finset.sum_mul, ← show P.snd.pmf b = ∑ a : A, P.pmf (a,b) from rfl,
        negPLogP_formula (P.snd.nonneg b)]
  have hfirst : (∑ z, P.pmf z * (-log2 c)) = -log2 c := by
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  unfold condEntropy
  change (∑ z, negPLogP (P.pmf z)) - shannonEntropy P.snd = _
  rw [show (∑ z, negPLogP (P.pmf z)) =
      (∑ z, P.pmf z * (-log2 c)) + (∑ z, P.pmf z * (-log2 (P.snd.pmf z.2))) by
      simp only [hterm, Finset.sum_add_distrib]]
  rw [hfirst, hsecond, add_sub_cancel_right]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
