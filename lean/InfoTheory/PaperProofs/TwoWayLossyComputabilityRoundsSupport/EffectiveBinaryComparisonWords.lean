import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryAdditionWords

/-! # One-pass comparison of least-significant-bit-first words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryComparison

open BinaryAddition (wordValue wordValue_encodeNat)

/-- A difference in the current column takes precedence over all lower bits. -/
def compareColumn (prior : Ordering) (left right : Bool) : Ordering :=
  if left = right then prior else if left then .gt else .lt

/-- Compare low to high, treating missing high bits as zero, while counting digit pairs. -/
def compareWords (prior : Ordering) (left right : List Bool) : Ordering × ℕ :=
  match left, right with
  | [], [] => (prior, 0)
  | x :: xs, [] =>
    let tail := compareWords (compareColumn prior x false) xs []
    (tail.1, tail.2 + 1)
  | [], y :: ys =>
    let tail := compareWords (compareColumn prior false y) [] ys
    (tail.1, tail.2 + 1)
  | x :: xs, y :: ys =>
    let tail := compareWords (compareColumn prior x y) xs ys
    (tail.1, tail.2 + 1)
termination_by left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

/-- Use the stored comparison exactly when the remaining values are equal. -/
def compareValues (prior : Ordering) (left right : ℕ) : Ordering :=
  if left < right then .lt else if right < left then .gt else prior

private theorem compareValues_column (prior : Ordering) (x y : Bool) (a b : ℕ) :
    compareValues (compareColumn prior x y) a b =
      compareValues prior (x.toNat + 2 * a) (y.toNat + 2 * b) := by
  have hx : x.toNat ≤ 1 := by cases x <;> decide
  have hy : y.toNat ≤ 1 := by cases y <;> decide
  by_cases hlt : a < b
  · have h : x.toNat + 2 * a < y.toNat + 2 * b := by omega
    simp only [compareValues, hlt, h, ite_true]
  by_cases hgt : b < a
  · have h : y.toNat + 2 * b < x.toNat + 2 * a := by omega
    simp only [compareValues, hlt, ite_false, hgt, ite_true, not_lt_of_gt h, h]
  have heq : b = a := by omega
  subst b
  cases x <;> cases y <;> simp [compareValues, compareColumn, Bool.toNat]
  all_goals split <;> omega

theorem compareWords_spec (prior : Ordering) (left right : List Bool) :
    (compareWords prior left right).1 = compareValues prior (wordValue left) (wordValue right) ∧
      (compareWords prior left right).2 = max left.length right.length := by
  induction left generalizing prior right with
  | nil =>
    induction right generalizing prior with
    | nil => simp [compareWords, compareValues, wordValue]
    | cons y ys ih =>
      obtain ⟨hv, ht⟩ := ih (compareColumn prior false y)
      constructor
      · simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, compareWords, wordValue, hv] using
          compareValues_column prior false y 0 (wordValue ys)
      · simp only [compareWords, ht, List.length_cons, List.length_nil, Nat.zero_max]
  | cons x xs ih =>
    cases right with
    | nil =>
      obtain ⟨hv, ht⟩ := ih (compareColumn prior x false) []
      constructor
      · simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, compareWords, wordValue, hv] using
          compareValues_column prior x false (wordValue xs) 0
      · simp only [compareWords, ht, List.length_cons, List.length_nil, Nat.max_zero]
    | cons y ys =>
      obtain ⟨hv, ht⟩ := ih (compareColumn prior x y) ys
      constructor
      · simpa only [compareWords, wordValue, hv] using compareValues_column prior x y (wordValue xs) (wordValue ys)
      · simp only [compareWords, ht, List.length_cons, Nat.succ_max_succ]

theorem compareWords_encoded (a b : ℕ) :
    (compareWords .eq (Computability.encodeNat a) (Computability.encodeNat b)).1 =
        compareValues .eq a b ∧
      (compareWords .eq (Computability.encodeNat a) (Computability.encodeNat b)).2 =
        max (Computability.encodeNat a).length (Computability.encodeNat b).length := by
  simpa only [wordValue_encodeNat] using compareWords_spec .eq (Computability.encodeNat a) (Computability.encodeNat b)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryComparison
