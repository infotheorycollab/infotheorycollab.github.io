import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinWork

/-! # Widths in the scalar Bernstein arithmetic -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace

def naturalFactorial : ℕ → ArithmeticHeightTrace ℕ
  | 0 => natural 1
  | j + 1 => binary (fun n => (n : ℚ)) (· * ·) (natural (j + 1)) (naturalFactorial j)

def naturalDifference (n j : ℕ) : ArithmeticHeightTrace ℕ :=
  binary (fun k => (k : ℚ)) (· - ·) (natural n) (natural j)

def naturalDescendingFactorial (n : ℕ) : ℕ → ArithmeticHeightTrace ℕ
  | 0 => natural 1
  | j + 1 => binary (fun k => (k : ℚ)) (· * ·)
      (naturalDifference n j) (naturalDescendingFactorial n j)

def naturalBinomial (n j : ℕ) : ArithmeticHeightTrace ℕ :=
  binary (fun k => (k : ℚ)) (· / ·) (naturalDescendingFactorial n j) (naturalFactorial j)

@[simp] theorem naturalFactorial_result (j : ℕ) : (naturalFactorial j).result = j.factorial := by
  induction j with
  | zero => rfl
  | succ j ih => simp [naturalFactorial, natural, exact, binary, ih, Nat.factorial_succ]

@[simp] theorem naturalDifference_result (n j : ℕ) : (naturalDifference n j).result = n - j :=
  rfl

@[simp] theorem naturalDescendingFactorial_result (n j : ℕ) :
    (naturalDescendingFactorial n j).result = n.descFactorial j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [naturalDescendingFactorial, binary, ih, Nat.descFactorial_succ]

@[simp] theorem naturalBinomial_result (n j : ℕ) : (naturalBinomial n j).result = n.choose j := by
  simp [naturalBinomial, binary, Nat.choose_eq_descFactorial_div_factorial]

/-- All factorial and multiplicative binomial intermediates fit at this height. -/
def scalarIntegerWidth (n : ℕ) : ℕ := (n + 1) * (n + 1)

private theorem nat_le_scalar_pow {j n : ℕ} (h : j ≤ n) : j ≤ 2 ^ scalarIntegerWidth n := by
  have hwidth : n ≤ scalarIntegerWidth n :=
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  exact (Nat.lt_two_pow_self (n := j)).le.trans (Nat.pow_le_pow_right (by decide) (h.trans hwidth))

private theorem pow_le_scalar_pow {a j n : ℕ} (ha : a ≤ n) (hj : j ≤ n) :
    a ^ j ≤ 2 ^ scalarIntegerWidth n := by
  have hbase : a ≤ 2 ^ (n + 1) :=
    (Nat.lt_two_pow_self (n := a)).le.trans (Nat.pow_le_pow_right (by decide) (ha.trans (Nat.le_succ n)))
  calc
    a ^ j ≤ (2 ^ (n + 1)) ^ j := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((n + 1) * j) := (pow_mul ..).symm
    _ ≤ 2 ^ scalarIntegerWidth n :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hj.trans (Nat.le_succ n)))

private theorem factorial_bounded {j n : ℕ} (h : j ≤ n) :
    (naturalFactorial j).bounded (scalarIntegerWidth n) := by
  induction j with
  | zero => exact natural_bounded (Nat.one_le_two_pow (n := scalarIntegerWidth n))
  | succ j ih =>
    apply binary_bounded (natural_bounded (nat_le_scalar_pow h)) (ih ((Nat.le_succ j).trans h))
    apply BernsteinRatHeight.natCast
    change (naturalFactorial (j + 1)).result ≤ _
    rw [naturalFactorial_result]
    exact (Nat.factorial_le_pow _).trans (pow_le_scalar_pow h h)

private theorem naturalDifference_bounded {n j : ℕ} (h : j ≤ n) :
    (naturalDifference n j).bounded (scalarIntegerWidth n) :=
  binary_bounded (natural_bounded (nat_le_scalar_pow (le_refl n)))
    (natural_bounded (nat_le_scalar_pow h))
    (BernsteinRatHeight.natCast (nat_le_scalar_pow (Nat.sub_le n j)))

private theorem descendingFactorial_bounded {j n : ℕ} (h : j ≤ n) :
    (naturalDescendingFactorial n j).bounded (scalarIntegerWidth n) := by
  induction j with
  | zero => exact natural_bounded (Nat.one_le_two_pow (n := scalarIntegerWidth n))
  | succ j ih =>
    have hj : j ≤ n := (Nat.le_succ j).trans h
    apply binary_bounded (naturalDifference_bounded hj) (ih hj)
    apply BernsteinRatHeight.natCast
    change (naturalDescendingFactorial n (j + 1)).result ≤ _
    rw [naturalDescendingFactorial_result]
    exact (n.descFactorial_le_pow _).trans (pow_le_scalar_pow (le_refl n) h)

theorem naturalBinomial_bounded {n j : ℕ} (h : j ≤ n) :
    (naturalBinomial n j).bounded (scalarIntegerWidth n) := by
  apply binary_bounded (descendingFactorial_bounded h) (factorial_bounded h)
  apply BernsteinRatHeight.natCast
  rw [naturalDescendingFactorial_result, naturalFactorial_result]
  exact (Nat.div_le_self _ _).trans
    ((n.descFactorial_le_pow _).trans (pow_le_scalar_pow (le_refl n) h))

def power (x : ArithmeticHeightTrace ℚ) : ℕ → ArithmeticHeightTrace ℚ
  | 0 => unary id (fun _ => 1) x
  | j + 1 => mul (power x j) x

@[simp] theorem power_result (x : ArithmeticHeightTrace ℚ) (j : ℕ) :
    (power x j).result = x.result ^ j := by
  induction j with
  | zero => simp [power, unary]
  | succ j ih => simp [power, mul, binary, ih, pow_succ]

theorem power_mem (x : ArithmeticHeightTrace ℚ) (j : ℕ) :
    (power x j).result ∈ (power x j).registers := by
  cases j
  · exact Set.mem_insert _ _
  · exact mul_mem _ _

theorem power_bounded {x : ArithmeticHeightTrace ℚ} {B : ℕ}
    (hx : x.bounded B) (hm : x.result ∈ x.registers) (j : ℕ) :
    (power x j).bounded ((j + 1) * B) := by
  induction j with
  | zero =>
    simpa [power] using unary_bounded (f := fun _ : ℚ => (1 : ℚ)) (encode := id) hx
      (BernsteinRatHeight.one.mono (Nat.zero_le B))
  | succ j ih =>
    rw [Nat.succ_mul]
    exact mul_bounded ih hx (power_mem x j) hm

def naturalCast (x : ArithmeticHeightTrace ℕ) : ArithmeticHeightTrace ℚ :=
  unary id (fun n : ℕ => (n : ℚ)) x

theorem naturalCast_mem (x : ArithmeticHeightTrace ℕ) :
    (naturalCast x).result ∈ (naturalCast x).registers := Set.mem_insert _ _

private theorem binomialCast_bounded {n j : ℕ} (h : j ≤ n) :
    (naturalCast (naturalBinomial n j)).bounded (scalarIntegerWidth n) := by
  exact unary_bounded (naturalBinomial_bounded h)
    (naturalBinomial_bounded h _ (Set.mem_insert _ _))

def scalarWeight (n j : ℕ) (x : ℚ) : ArithmeticHeightTrace ℚ :=
  let exponent := naturalDifference n j
  let base := sub (rational 1) (rational x)
  let work := mul (mul (naturalCast (naturalBinomial n j)) (power (rational x) j))
    (power base exponent.result)
  ⟨work.result, work.registers ∪ exponent.registers⟩

@[simp] theorem scalarWeight_result (n j : ℕ) (x : ℚ) :
    (scalarWeight n j x).result = (ArithmeticWork.scalarWeight n j x).result := by
  simp [scalarWeight, sub, mul, binary, naturalCast, unary, rational, exact, bernsteinScalarWeight]

theorem scalarWeight_mem (n j : ℕ) (x : ℚ) :
    (scalarWeight n j x).result ∈ (scalarWeight n j x).registers :=
  Or.inl (mul_mem _ _)

/-- The factorials, both powers, and all scalar basis products share this width. -/
def scalarTraceWidth (n B : ℕ) : ℕ := scalarIntegerWidth n + 2 * ((n + 1) * (B + 1))

theorem scalarWeight_bounded {n j : ℕ} (hj : j ≤ n) {x : ℚ} {B : ℕ}
    (hx : BernsteinRatHeight x B) : (scalarWeight n j x).bounded (scalarTraceWidth n B) := by
  let p := power (rational x) j
  let b := sub (rational 1) (rational x)
  let q := power b (n - j)
  let D := (n + 1) * (B + 1)
  have hp : p.bounded D :=
    (power_bounded (rational_bounded hx) (rational_mem x) j).mono
      (Nat.mul_le_mul (Nat.succ_le_succ hj) (Nat.le_succ B))
  have hb : b.bounded (B + 1) := by
    simpa [b] using sub_bounded (rational_bounded BernsteinRatHeight.one) (rational_bounded hx)
      (rational_mem 1) (rational_mem x)
  have hq : q.bounded D :=
    (power_bounded hb (sub_mem _ _) (n - j)).mono (Nat.mul_le_mul_right _ (by omega))
  have hw := mul_bounded
    (mul_bounded (binomialCast_bounded hj) hp (naturalCast_mem _) (power_mem _ _))
    hq (mul_mem _ _) (power_mem _ _)
  have hwork : (mul (mul (naturalCast (naturalBinomial n j)) p) q).bounded
      (scalarTraceWidth n B) := hw.mono (by
    change scalarIntegerWidth n + D + D ≤ scalarIntegerWidth n + 2 * D
    omega)
  intro a ha
  change a ∈ (mul (mul (naturalCast (naturalBinomial n j)) p) q).registers ∪
    (naturalDifference n j).registers at ha
  exact ha.elim (hwork a) (fun h => (naturalDifference_bounded hj a h).mono (Nat.le_add_right _ _))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace
