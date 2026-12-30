import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeCount

/-!
# Theorem 2(c): the certified polynomials and bounds of Table II

For `(k, R_k) = (5, {4,6}), (6, {1,5,8,12}), (7, ∅), (8, ∅)` the coefficients of `P_k` are
evaluated by the kernel (`decide +kernel` on the proved counting recursion), the positive root
`ρ_k` of `X^{r_k} = P_k(X)` is bracketed in `(L, L + 10^{-15})` by exact rational arithmetic,
and `L < Θ(C̄_{2k+1})`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

open InfoTheory InfoTheory.Known

/-- Bracketing a positive root of `X^{r_k} = P_k(X)` by sign checks. -/
theorem table_bracket {k : ℕ} (hk : 3 ≤ k) (R : ℕ → Bool) {ρ lo hi : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ r k = ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * ρ ^ j)
    (hlo : lo ^ r k < ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * lo ^ j)
    (hhi0 : 0 < hi) (hhi : ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * hi ^ j < hi ^ r k) :
    lo < ρ ∧ ρ < hi := by
  have h' : ρ ^ r k = ∑ i : Fin (family k R).length, ρ ^ stars (family k R)[i.1] := by
    rw [real_family_sum hk]; exact h
  refine ⟨Patterns.lt_root_of_pow_lt _ (r k) (family_stars_lt hk) hρ h' ?_,
    Patterns.root_lt_of_lt_pow _ (r k) (family_stars_lt hk) hhi0 h' ?_⟩
  · rw [real_family_sum hk]; exact hlo
  · rw [real_family_sum hk]; exact hhi

/-! ## `k = 3, 4` with no reflections (quoted in Section V) -/

/-- The empty reflection set. -/
def R0 : ℕ → Bool := fun _ => false

theorem r_3 : r 3 = 4 := by decide
theorem d4_3 : d 3 4 = 1 := by decide

/-- `P_3(X) = 13 + 2X`. -/
theorem coeff_3 : coeff 3 R0 0 = 13 ∧ coeff 3 R0 1 = 2 := by
  rw [coeff_eq_count, coeff_eq_count]; decide +kernel

theorem r_4 : r 4 = 6 := by decide
theorem d4_4 : d 4 4 = 1 := by decide

/-- `P_4(X) = 49 + 8X`. -/
theorem coeff_4 : coeff 4 R0 0 = 49 ∧ coeff 4 R0 1 = 8 := by
  rw [coeff_eq_count, coeff_eq_count]; decide +kernel

/-! ## `q = 11` (`k = 5`) -/

/-- The reflection set `R_5 = {4, 6}`. -/
def R5 : ℕ → Bool := fun i => i == 4 || i == 6

theorem r_5 : r 5 = 10 := by decide
theorem d4_5 : d 5 4 = 2 := by decide

theorem coeff_5_0 : coeff 5 R5 0 = 353 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_5_1 : coeff 5 R5 1 = 64 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_5_2 : coeff 5 R5 2 = 136 := by
  rw [coeff_eq_count]; decide +kernel

/-- **Theorem 2(c).** `P_5(X) = 353 + 64 * X + 136 * X ^ 2`. -/
theorem poly_5 (x : ℝ) :
    ∑ j ∈ Finset.range (d 5 4 + 1), (coeff 5 R5 j : ℝ) * x ^ j = 353 + 64 * x + 136 * x ^ 2 := by
  rw [d4_5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_5_0, coeff_5_1, coeff_5_2]
  push_cast; ring

/-- **Theorem 2(c).** The positive root of `X^10 = P_5(X)` lies in
`(2.000221507373933, 2.000221507373933 + 10^(-15))`. -/
theorem root_bracket_5 {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 10 = 353 + 64 * ρ + 136 * ρ ^ 2) :
    (2000221507373933 : ℝ) / 10 ^ 15 < ρ ∧ ρ < (2000221507373933 + 1) / 10 ^ 15 := by
  have h' : ρ ^ r 5 = ∑ j ∈ Finset.range (d 5 4 + 1), (coeff 5 R5 j : ℝ) * ρ ^ j := by
    rw [poly_5, r_5]; exact h
  refine table_bracket (by norm_num) R5 hρ h' ?_ (by norm_num) ?_
  · rw [poly_5, r_5]; norm_num
  · rw [poly_5, r_5]; norm_num

/-- **Theorem 2(c).** `Θ(C̄_11) > 2.000221507373933`. -/
theorem capacity_gt_11 : (2000221507373933 : ℝ) / 10 ^ 15 < shannonCapacity (cycleGraph 11)ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := subtree_root_existsUnique (k := 5) (by norm_num) R5
  have hb := (root_bracket_5 hρ (by rw [poly_5, r_5] at h; exact h)).1
  exact hb.trans_le (subtree_root_le_capacity (k := 5) (by norm_num) R5 hρ h)

/-! ## `q = 13` (`k = 6`) -/

/-- The reflection set `R_6 = {1, 5, 8, 12}`. -/
def R6 : ℕ → Bool := fun i => i == 1 || i == 5 || i == 8 || i == 12

theorem r_6 : r 6 = 14 := by decide
theorem d4_6 : d 6 4 = 3 := by decide

theorem coeff_6_0 : coeff 6 R6 0 = 3601 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_6_1 : coeff 6 R6 1 = 1400 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_6_2 : coeff 6 R6 2 = 0 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_6_3 : coeff 6 R6 3 = 1248 := by
  rw [coeff_eq_count]; decide +kernel

/-- **Theorem 2(c).** `P_6(X) = 3601 + 1400 * X + 1248 * X ^ 3`. -/
theorem poly_6 (x : ℝ) :
    ∑ j ∈ Finset.range (d 6 4 + 1), (coeff 6 R6 j : ℝ) * x ^ j = 3601 + 1400 * x + 1248 * x ^ 3 := by
  rw [d4_6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_6_0, coeff_6_1, coeff_6_2, coeff_6_3]
  push_cast; ring

/-- **Theorem 2(c).** The positive root of `X^14 = P_6(X)` lies in
`(2.000010171313901, 2.000010171313901 + 10^(-15))`. -/
theorem root_bracket_6 {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 14 = 3601 + 1400 * ρ + 1248 * ρ ^ 3) :
    (2000010171313901 : ℝ) / 10 ^ 15 < ρ ∧ ρ < (2000010171313901 + 1) / 10 ^ 15 := by
  have h' : ρ ^ r 6 = ∑ j ∈ Finset.range (d 6 4 + 1), (coeff 6 R6 j : ℝ) * ρ ^ j := by
    rw [poly_6, r_6]; exact h
  refine table_bracket (by norm_num) R6 hρ h' ?_ (by norm_num) ?_
  · rw [poly_6, r_6]; norm_num
  · rw [poly_6, r_6]; norm_num

/-- **Theorem 2(c).** `Θ(C̄_13) > 2.000010171313901`. -/
theorem capacity_gt_13 : (2000010171313901 : ℝ) / 10 ^ 15 < shannonCapacity (cycleGraph 13)ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := subtree_root_existsUnique (k := 6) (by norm_num) R6
  have hb := (root_bracket_6 hρ (by rw [poly_6, r_6] at h; exact h)).1
  exact hb.trans_le (subtree_root_le_capacity (k := 6) (by norm_num) R6 hρ h)

/-! ## `q = 15` (`k = 7`) -/

/-- The reflection set `R_7 = ∅`. -/
def R7 : ℕ → Bool := fun _ => false

theorem r_7 : r 7 = 20 := by decide
theorem d4_7 : d 7 4 = 4 := by decide

theorem coeff_7_0 : coeff 7 R7 0 = 205401 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_7_1 : coeff 7 R7 1 = 55300 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_7_2 : coeff 7 R7 2 = 22120 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_7_3 : coeff 7 R7 3 = 0 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_7_4 : coeff 7 R7 4 = 40256 := by
  rw [coeff_eq_count]; decide +kernel

/-- **Theorem 2(c).** `P_7(X) = 205401 + 55300 * X + 22120 * X ^ 2 + 40256 * X ^ 4`. -/
theorem poly_7 (x : ℝ) :
    ∑ j ∈ Finset.range (d 7 4 + 1), (coeff 7 R7 j : ℝ) * x ^ j = 205401 + 55300 * x + 22120 * x ^ 2 + 40256 * x ^ 4 := by
  rw [d4_7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_7_0, coeff_7_1, coeff_7_2, coeff_7_3, coeff_7_4]
  push_cast; ring

/-- **Theorem 2(c).** The positive root of `X^20 = P_7(X)` lies in
`(2.000000110450941, 2.000000110450941 + 10^(-15))`. -/
theorem root_bracket_7 {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 20 = 205401 + 55300 * ρ + 22120 * ρ ^ 2 + 40256 * ρ ^ 4) :
    (2000000110450941 : ℝ) / 10 ^ 15 < ρ ∧ ρ < (2000000110450941 + 1) / 10 ^ 15 := by
  have h' : ρ ^ r 7 = ∑ j ∈ Finset.range (d 7 4 + 1), (coeff 7 R7 j : ℝ) * ρ ^ j := by
    rw [poly_7, r_7]; exact h
  refine table_bracket (by norm_num) R7 hρ h' ?_ (by norm_num) ?_
  · rw [poly_7, r_7]; norm_num
  · rw [poly_7, r_7]; norm_num

/-- **Theorem 2(c).** `Θ(C̄_15) > 2.000000110450941`. -/
theorem capacity_gt_15 : (2000000110450941 : ℝ) / 10 ^ 15 < shannonCapacity (cycleGraph 15)ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := subtree_root_existsUnique (k := 7) (by norm_num) R7
  have hb := (root_bracket_7 hρ (by rw [poly_7, r_7] at h; exact h)).1
  exact hb.trans_le (subtree_root_le_capacity (k := 7) (by norm_num) R7 hρ h)

/-! ## `q = 17` (`k = 8`) -/

/-- The reflection set `R_8 = ∅`. -/
def R8 : ℕ → Bool := fun _ => false

theorem r_8 : r 8 = 26 := by decide
theorem d4_8 : d 8 4 = 5 := by decide

theorem coeff_8_0 : coeff 8 R8 0 = 8361401 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_8_1 : coeff 8 R8 1 = 2991140 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_8_2 : coeff 8 R8 2 = 0 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_8_3 : coeff 8 R8 3 = 413760 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_8_4 : coeff 8 R8 4 = 0 := by
  rw [coeff_eq_count]; decide +kernel

theorem coeff_8_5 : coeff 8 R8 5 = 1545472 := by
  rw [coeff_eq_count]; decide +kernel

/-- **Theorem 2(c).** `P_8(X) = 8361401 + 2991140 * X + 413760 * X ^ 3 + 1545472 * X ^ 5`. -/
theorem poly_8 (x : ℝ) :
    ∑ j ∈ Finset.range (d 8 4 + 1), (coeff 8 R8 j : ℝ) * x ^ j = 8361401 + 2991140 * x + 413760 * x ^ 3 + 1545472 * x ^ 5 := by
  rw [d4_8]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_8_0, coeff_8_1, coeff_8_2, coeff_8_3, coeff_8_4, coeff_8_5]
  push_cast; ring

/-- **Theorem 2(c).** The positive root of `X^26 = P_8(X)` lies in
`(2.000000001349853, 2.000000001349853 + 10^(-15))`. -/
theorem root_bracket_8 {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ^ 26 = 8361401 + 2991140 * ρ + 413760 * ρ ^ 3 + 1545472 * ρ ^ 5) :
    (2000000001349853 : ℝ) / 10 ^ 15 < ρ ∧ ρ < (2000000001349853 + 1) / 10 ^ 15 := by
  have h' : ρ ^ r 8 = ∑ j ∈ Finset.range (d 8 4 + 1), (coeff 8 R8 j : ℝ) * ρ ^ j := by
    rw [poly_8, r_8]; exact h
  refine table_bracket (by norm_num) R8 hρ h' ?_ (by norm_num) ?_
  · rw [poly_8, r_8]; norm_num
  · rw [poly_8, r_8]; norm_num

/-- **Theorem 2(c).** `Θ(C̄_17) > 2.000000001349853`. -/
theorem capacity_gt_17 : (2000000001349853 : ℝ) / 10 ^ 15 < shannonCapacity (cycleGraph 17)ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := subtree_root_existsUnique (k := 8) (by norm_num) R8
  have hb := (root_bracket_8 hρ (by rw [poly_8, r_8] at h; exact h)).1
  exact hb.trans_le (subtree_root_le_capacity (k := 8) (by norm_num) R8 hρ h)

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
