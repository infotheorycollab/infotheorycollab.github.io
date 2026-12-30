import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalLogEnclosures

/-! # Rational bounds for finite entropy sums -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Lower bound on the entropy summand, with an exact zero branch. -/
def entropyTermLower (bits : ℕ) (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else -q * log2Upper bits q

/-- Upper bound on the entropy summand, with an exact zero branch. -/
def entropyTermUpper (bits : ℕ) (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else -q * log2Lower bits q

theorem entropyTermEnclosure_bounds (bits : ℕ) (q : ℚ) :
    (entropyTermLower bits q : ℝ) ≤ InfoTheory.negPLogP (q : ℝ) ∧
      InfoTheory.negPLogP (q : ℝ) ≤ (entropyTermUpper bits q : ℝ) := by
  by_cases hq : q ≤ 0
  · have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    simp [entropyTermLower, entropyTermUpper, InfoTheory.negPLogP, hq, hqr]
  · have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_not_ge hq)
    have h := log2Enclosure_bounds bits (lt_of_not_ge hq)
    simp only [entropyTermLower, entropyTermUpper, hq, if_false, InfoTheory.negPLogP, hqr.not_ge,
      InfoTheory.log2, Rat.cast_mul, Rat.cast_neg]
    exact ⟨mul_le_mul_of_nonpos_left h.2 (neg_nonpos.mpr hqr.le),
      mul_le_mul_of_nonpos_left h.1 (neg_nonpos.mpr hqr.le)⟩

theorem entropyTermEnclosure_width (bits : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    entropyTermUpper bits q - entropyTermLower bits q ≤ q * (1 / 2 : ℚ) ^ bits := by
  by_cases hq' : q ≤ 0
  · have hzero := le_antisymm hq' hq
    simp [hzero, entropyTermLower, entropyTermUpper]
  · simp only [entropyTermLower, entropyTermUpper, hq', if_false]
    have heq : -q * log2Lower bits q - -q * log2Upper bits q =
        q * (log2Upper bits q - log2Lower bits q) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (log2Enclosure_width bits (lt_of_not_ge hq')) hq

/-- Lower entropy endpoint for a finite family of rational masses. -/
def finiteEntropyLower {ι : Type*} [Fintype ι] (bits : ℕ) (q : ι → ℚ) : ℚ :=
  ∑ i, entropyTermLower bits (q i)

/-- Upper entropy endpoint for a finite family of rational masses. -/
def finiteEntropyUpper {ι : Type*} [Fintype ι] (bits : ℕ) (q : ι → ℚ) : ℚ :=
  ∑ i, entropyTermUpper bits (q i)

theorem finiteEntropyEnclosure_bounds {ι : Type*} [Fintype ι] (bits : ℕ) (q : ι → ℚ) :
    (finiteEntropyLower bits q : ℝ) ≤ ∑ i, InfoTheory.negPLogP (q i : ℝ) ∧
      (∑ i, InfoTheory.negPLogP (q i : ℝ)) ≤ (finiteEntropyUpper bits q : ℝ) := by
  unfold finiteEntropyLower finiteEntropyUpper
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => (entropyTermEnclosure_bounds bits (q i)).1,
    Finset.sum_le_sum fun i _ => (entropyTermEnclosure_bounds bits (q i)).2⟩

theorem finiteEntropyEnclosure_width {ι : Type*} [Fintype ι] (bits : ℕ) {q : ι → ℚ}
    (hq : ∀ i, 0 ≤ q i) :
    finiteEntropyUpper bits q - finiteEntropyLower bits q ≤ (∑ i, q i) * (1 / 2 : ℚ) ^ bits := by
  unfold finiteEntropyLower finiteEntropyUpper
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => entropyTermEnclosure_width bits (hq i)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
