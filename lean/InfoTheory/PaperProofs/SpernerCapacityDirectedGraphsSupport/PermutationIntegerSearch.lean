import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationIntegerStage

/-! The two parameter searches can be run without real or rational arithmetic. -/

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Enumerate the same bounded length candidates using integer comparisons. -/
def integerStageLength (a b d cap : ℕ) : ℕ :=
  ((Finset.range (cap + 1)).filter (fun j => b ^ (4 * j) ≤ d * a ^ (4 * j))).sup id

/-- Enumerate threshold candidates, checking the subtraction before taking its power. -/
def integerStageThreshold (a b d k cap : ℕ) : ℕ :=
  let u := d * a ^ k
  let v := b ^ k
  let choices := (Finset.range (cap + 1)).filter (fun t =>
    u ≤ t * v ∧ (4 * u) ^ 8 ≤ (t * v - u) ^ 8 * d)
  if h : choices.Nonempty then choices.min' h else cap

theorem integerStageLength_eq (a b d cap : ℕ) (hb : 0 < b) :
    integerStageLength a b d cap = rationalStageLength ((a : ℚ) / b) d cap := by
  unfold integerStageLength rationalStageLength
  rw [Finset.filter_congr fun j _ => (rationalStageLength_test_integer a b d j hb).symm]

theorem integerStageThreshold_eq (a b d k cap : ℕ) (hb : 0 < b) :
    integerStageThreshold a b d k cap = rationalStageThreshold ((a : ℚ) / b) d k cap := by
  unfold integerStageThreshold rationalStageThreshold
  dsimp only
  rw [Finset.filter_congr fun t _ => (rationalStageThreshold_test_integer a b d k t hb).symm]

/-- A common upper bound for all operands of a threshold comparison. The
largest terms have only a constant number of factors of the stage powers. -/
theorem integerStageThreshold_operands_size_le {n a b d k t : ℕ}
    (ha : a ≤ 2 * n) (hb : b ≤ 2 * n) (hd : d ≤ 2 * n) (hk : k ≤ 144 * n) (ht : t ≤ n) :
    let u := d * a ^ k
    let v := b ^ k
    let B := (n + 1) * (1152 * n + 25) + 1
    u.size ≤ B ∧ (t * v).size ≤ B ∧ ((4 * u) ^ 8).size ≤ B ∧ (((t * v - u) ^ 8) * d).size ≤ B := by
  intro u v B
  have hBase : 2 * n ≤ 2 ^ (n + 1) := by
    rw [pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_le_mul_right 2 n.lt_two_pow_self.le
  have hA : a ≤ 2 ^ (n + 1) := ha.trans hBase
  have hB : b ≤ 2 ^ (n + 1) := hb.trans hBase
  have hD : d ≤ 2 ^ (n + 1) := hd.trans hBase
  have hT : t ≤ 2 ^ (n + 1) := ht.trans ((by omega : n ≤ 2 * n).trans hBase)
  let e := (n + 1) * (k + 1)
  have hU : u ≤ 2 ^ e := by
    calc
      _ ≤ 2 ^ (n + 1) * (2 ^ (n + 1)) ^ k := Nat.mul_le_mul hD (Nat.pow_le_pow_left hA _)
      _ = _ := by rw [mul_comm (2 ^ (n + 1)), ← pow_succ, ← pow_mul]
  have hV : t * v ≤ 2 ^ e := by
    calc
      _ ≤ 2 ^ (n + 1) * (2 ^ (n + 1)) ^ k := Nat.mul_le_mul hT (Nat.pow_le_pow_left hB _)
      _ = _ := by rw [mul_comm (2 ^ (n + 1)), ← pow_succ, ← pow_mul]
  have hLeft : (4 * u) ^ 8 ≤ 2 ^ (8 * (2 + e)) := by
    calc
      _ ≤ (2 ^ 2 * 2 ^ e) ^ 8 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hU) _
      _ = _ := by rw [← pow_add, ← pow_mul, Nat.mul_comm (2 + e)]
  have hRight : (t * v - u) ^ 8 * d ≤ 2 ^ (8 * e + (n + 1)) := by
    calc
      _ ≤ (2 ^ e) ^ 8 * 2 ^ (n + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _ |>.trans hV) _) hD
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm e]
  have he : e ≤ (n + 1) * (144 * n + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hk 1)
  have hSize (x j : ℕ) (hx : x ≤ 2 ^ j) (hj : j ≤ (n + 1) * (1152 * n + 25)) :
      x.size ≤ B := by
    exact (Nat.size_le_size (hx.trans (Nat.pow_le_pow_right (by decide) hj))).trans_eq Nat.size_pow
  exact ⟨hSize u e hU (by nlinarith only [he]), hSize (t * v) e hV (by nlinarith only [he]),
    hSize _ _ hLeft (by nlinarith only [he]), hSize _ _ hRight (by nlinarith only [he])⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
