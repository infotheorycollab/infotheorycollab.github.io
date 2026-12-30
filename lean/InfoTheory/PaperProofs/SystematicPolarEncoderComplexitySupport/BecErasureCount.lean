import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit

/-! At a Rate-1 node the BEC erasure count is preserved by full recursion. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

abbrev ErasureMask (m : ℕ) := Word m → Bool

private def asNat (b : Bool) : ℕ := if b then 1 else 0

def becMinusMask {m : ℕ} (mask : ErasureMask (m + 1)) : ErasureMask m :=
  fun u => mask (Fin.cons false u) || mask (Fin.cons true u)

def becPlusMask {m : ℕ} (mask : ErasureMask (m + 1)) : ErasureMask m :=
  fun u => mask (Fin.cons false u) && mask (Fin.cons true u)

/-- The number of erased coordinates, with true denoting an erasure. -/
def erasureCount {m : ℕ} (mask : ErasureMask m) : ℕ :=
  ∑ i, asNat (mask i)

/-- The full decoder's leaf-erasure mask on a path with all preceding decisions correct. -/
def becLeafMask : (m : ℕ) → ErasureMask m → ErasureMask m
  | 0, mask => mask
  | m + 1, mask =>
      fun w =>
        let v := (headWords m).symm w
        if v.1 then becLeafMask m (becPlusMask mask) v.2 else becLeafMask m (becMinusMask mask) v.2

@[simp] theorem becLeafMask_cons_false {m : ℕ} (mask : ErasureMask (m + 1)) (u : Word m) :
    becLeafMask (m + 1) mask (Fin.cons false u) = becLeafMask m (becMinusMask mask) u := by
  change becLeafMask (m + 1) mask (headWords m (false, u)) = _
  simp [becLeafMask]

@[simp] theorem becLeafMask_cons_true {m : ℕ} (mask : ErasureMask (m + 1)) (u : Word m) :
    becLeafMask (m + 1) mask (Fin.cons true u) = becLeafMask m (becPlusMask mask) u := by
  change becLeafMask (m + 1) mask (headWords m (true, u)) = _
  simp [becLeafMask]

private theorem erasureCount_at_head {m : ℕ} (mask : ErasureMask (m + 1)) :
    erasureCount mask =
      erasureCount (fun u => mask (Fin.cons false u)) + erasureCount (fun u => mask (Fin.cons true u)) := by
  unfold erasureCount
  rw [← (headWords m).sum_comp, Fintype.sum_prod_type]
  simp [headWords, add_comm]

private theorem erasureCount_at_or_and {m : ℕ} (l r : ErasureMask m) :
    erasureCount (fun u => l u || r u) + erasureCount (fun u => l u && r u) =
      erasureCount l + erasureCount r := by
  unfold erasureCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change asNat (l i || r i) + asNat (l i && r i) = asNat (l i) + asNat (r i)
  cases l i <;> cases r i <;> decide

theorem becLeafMask_erasureCount (m : ℕ) (mask : ErasureMask m) :
    erasureCount (becLeafMask m mask) = erasureCount mask := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [erasureCount_at_head (becLeafMask (m + 1) mask), erasureCount_at_head mask]
    rw [funext (becLeafMask_cons_false mask), funext (becLeafMask_cons_true mask), ih, ih]
    exact erasureCount_at_or_and _ _

/-- Count the zero constraints from all maximal Rate-1 nodes along correct decoding.
Rate-0 nodes impose none, and the children of a mixed node use disjoint information bits. -/
def becSscConstraintCount : {m : ℕ} → PrunedCircuit m → ErasureMask m → ℕ
  | _, .zero _, _ => 0
  | _, .wires _, mask => erasureCount mask
  | _, .mixed left right, mask =>
      becSscConstraintCount left (becMinusMask mask) + becSscConstraintCount right (becPlusMask mask)

/-- For the same channel erasures, full SC has the same number of zero constraints,
one for each erased unfrozen leaf. -/
theorem bec_ssc_eq_sc_constraintCount (m : ℕ) (p : Word m → Prop) (mask : ErasureMask m) :
    letI := Classical.decPred p
    becSscConstraintCount (PrunedCircuit.compile m p) mask =
      erasureCount (fun w => decide (p w) && becLeafMask m mask w) := by
  classical
  induction m with
  | zero =>
    rw [PrunedCircuit.compile]
    split_ifs with h
    · have hall (w : Word 0) : p w :=
        Subsingleton.elim (fun i => Fin.elim0 i) w ▸ h
      simp [becSscConstraintCount, hall, becLeafMask]
    · have hall (w : Word 0) : ¬p w :=
        Subsingleton.elim (fun i => Fin.elim0 i) w ▸ h
      simp [becSscConstraintCount, erasureCount, asNat, hall]
  | succ m ih =>
    rw [PrunedCircuit.compile]
    split_ifs with hall hnone
    · simpa [becSscConstraintCount, hall] using (becLeafMask_erasureCount (m + 1) mask).symm
    · simp [becSscConstraintCount, erasureCount, asNat, hnone]
    · rw [becSscConstraintCount, ih, ih, erasureCount_at_head
        (fun w => decide (p w) && becLeafMask (m + 1) mask w)]
      simp only [becLeafMask_cons_false, becLeafMask_cons_true]
      congr 1

/-- A zero constraint at each erased coordinate of an independent uniform word
has probability two to the negative erasure count. -/
theorem bec_uniform_zero_constraints {m : ℕ} (mask : ErasureMask m) :
    (∑ x : ErasureMask m, ∏ i, if mask i && x i then (0 : ℚ) else 1 / 2) =
      (1 / 2 : ℚ) ^ erasureCount mask := by
  classical
  rw [← Fintype.prod_sum (fun (i : Word m) (b : Bool) =>
    if mask i && b then (0 : ℚ) else 1 / 2)]
  unfold erasureCount
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases mask i <;> simp [asNat]

/-- The equality of the uniform success probabilities inside a Rate-1 node,
with the SSC codeword coordinates transported through the invertible local transform. -/
theorem bec_rateOne_success_eq (m : ℕ) (mask : ErasureMask m) (encoder : ErasureMask m ≃ ErasureMask m) :
    (∑ x : ErasureMask m, ∏ i, if mask i && encoder x i then (0 : ℚ) else 1 / 2) =
      ∑ x : ErasureMask m, ∏ i, if becLeafMask m mask i && x i then (0 : ℚ) else 1 / 2 := by
  rw [encoder.sum_comp (fun x : ErasureMask m => ∏ i, if mask i && x i then (0 : ℚ) else 1 / 2)]
  rw [bec_uniform_zero_constraints, bec_uniform_zero_constraints, becLeafMask_erasureCount]

/-- For each channel pattern, the product of the uniform Rate-1 success probabilities
is the probability of meeting the full SC constraints on the same information set. -/
theorem bec_sc_constraint_probability (m : ℕ) (p : Word m → Prop) (mask : ErasureMask m) :
    letI := Classical.decPred p
    (∑ x : ErasureMask m, ∏ i, if (decide (p i) && becLeafMask m mask i) && x i then (0 : ℚ) else 1 / 2) =
      (1 / 2 : ℚ) ^ becSscConstraintCount (PrunedCircuit.compile m p) mask := by
  classical
  rw [bec_ssc_eq_sc_constraintCount]
  exact bec_uniform_zero_constraints _

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
