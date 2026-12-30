import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite summation of the two prefix purification depths in the sharp laws. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem sum_depth_indicator {m d : ℕ} (hd : d ≤ m) (a : ℝ) :
    (∑ j ∈ Finset.range m, if j < d then a else 0) = (d : ℝ) * a := by
  calc
    _ = ∑ j ∈ Finset.range d, if j < d then a else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hd)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h))
    _ = ∑ _j ∈ Finset.range d, a :=
      Finset.sum_congr rfl fun _ hj => ite_eq_left (Finset.mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]

/-- Below the early and late necessary purification depths, the occupation
    bound sums to the two capacity-weighted depth terms. -/
theorem mixedPrefix_depth_window_lower {m early late : ℕ} (he : early ≤ late) (hl : late ≤ m)
    (ε : ℕ → ℝ) (I δ : ℝ) (hnonneg : ∀ j, 0 ≤ ε j)
    (hEarly : ∀ j < early, 1 - δ ≤ ε j)
    (hLate : ∀ j, early ≤ j → j < late → I - δ ≤ ε j) :
    (early : ℝ) * (1 - I) + (late : ℝ) * I - (late : ℝ) * δ ≤ ∑ j ∈ Finset.range m, ε j := by
  classical
  let g (j : ℕ) := (if j < early then 1 - I else 0) + (if j < late then I else 0) -
    (if j < late then δ else 0)
  have hPointwise (j : ℕ) : g j ≤ ε j := by
    by_cases h₀ : j < early
    · have h₁ := h₀.trans_le he
      simp only [g, h₀, h₁, ite_true]
      linarith only [hEarly j h₀]
    · by_cases h₁ : j < late
      · simp only [g, h₀, h₁, ite_true, ite_false, zero_add]
        exact hLate j (Nat.le_of_not_gt h₀) h₁
      · simpa [g, h₀, h₁] using hnonneg j
  calc
    _ = ∑ j ∈ Finset.range m, g j := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_depth_indicator (he.trans hl),
        sum_depth_indicator hl]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => hPointwise _

/-- A pair of sufficient purification depths and a final tail estimate
    give the upper sum, with the warmup error paid only through the tail depth. -/
theorem mixedPrefix_depth_window_upper {m early late tail : ℕ}
    (he : early ≤ late) (hl : late ≤ tail) (ht : tail ≤ m)
    (ε : ℕ → ℝ) (I δ τ : ℝ) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hEarly : ∀ j < early, ε j ≤ 1)
    (hMid : ∀ j, early ≤ j → j < late → ε j ≤ I + δ)
    (hLate : ∀ j, late ≤ j → j < tail → ε j ≤ δ)
    (hTail : ∀ j, tail ≤ j → j < m → ε j ≤ τ) :
    (∑ j ∈ Finset.range m, ε j) ≤
      (early : ℝ) * (1 - I) + (late : ℝ) * I + (tail : ℝ) * δ + (m : ℝ) * τ := by
  classical
  let g (j : ℕ) := (if j < early then 1 - I else 0) + (if j < late then I else 0) +
    (if j < tail then δ else 0) + τ
  have hPointwise (j : ℕ) (hj : j < m) : ε j ≤ g j := by
    by_cases h₀ : j < early
    · have h₁ := h₀.trans_le he
      have h₂ := h₁.trans_le hl
      simp only [g, h₀, h₁, h₂, ite_true]
      linarith only [hEarly j h₀, hδ, hτ]
    · by_cases h₁ : j < late
      · have h₂ := h₁.trans_le hl
        simp only [g, h₀, h₁, h₂, ite_true, ite_false, zero_add]
        linarith only [hMid j (Nat.le_of_not_gt h₀) h₁, hτ]
      · by_cases h₂ : j < tail
        · simp only [g, h₀, h₁, h₂, ite_true, ite_false, zero_add]
          linarith only [hLate j (Nat.le_of_not_gt h₁) h₂, hτ]
        · simpa [g, h₀, h₁, h₂] using hTail j (Nat.le_of_not_gt h₂) hj
  calc
    _ ≤ ∑ j ∈ Finset.range m, g j := Finset.sum_le_sum fun j hj => hPointwise j (Finset.mem_range.mp hj)
    _ = _ := by
      simp only [g, Finset.sum_add_distrib, sum_depth_indicator (he.trans (hl.trans ht)),
        sum_depth_indicator (hl.trans ht), sum_depth_indicator ht, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
