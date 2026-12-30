import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalAtanhBitSize

/-! # Exact signed midpoint search for dyadic rounding -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding

/-- The midpoint candidate remains an integer, even for negative intervals. -/
def midpoint (n : ℕ) (lower : ℤ) : ℤ := lower + (2 : ℤ) ^ n

def advance (q : ℚ) (n : ℕ) (lower : ℤ) : ℤ :=
  if (midpoint n lower : ℚ) ≤ q then midpoint n lower else lower

def search (q : ℚ) : ℕ → ℤ → ℤ
  | 0, lower => lower
  | n + 1, lower => search q n (advance q n lower)

/-- A half-open cell with integer lower endpoint and binary width. -/
def Bracket (q : ℚ) (n : ℕ) (lower : ℤ) : Prop :=
  (lower : ℚ) ≤ q ∧ q < (lower : ℚ) + 2 ^ n

/-- The complete cell lies in the fixed magnitude interval. -/
def Bounded (M : ℕ) (n : ℕ) (lower : ℤ) : Prop :=
  -(2 : ℚ) ^ M ≤ (lower : ℚ) ∧ (lower : ℚ) + 2 ^ n ≤ (2 : ℚ) ^ M

@[simp] theorem midpoint_cast (n : ℕ) (a : ℤ) :
    (midpoint n a : ℚ) = (a : ℚ) + (2 : ℚ) ^ n := by
  simp [midpoint]

theorem advance_bracket {q : ℚ} {n : ℕ} {a : ℤ} (h : Bracket q (n + 1) a) :
    Bracket q n (advance q n a) := by
  obtain ⟨hlo, hhi⟩ := h
  rw [pow_succ] at hhi
  unfold advance Bracket
  by_cases hmid : (midpoint n a : ℚ) ≤ q
  · rw [ite_eq_left hmid]
    refine ⟨hmid, ?_⟩
    rw [midpoint_cast]
    linarith
  · rw [ite_eq_right hmid]
    exact ⟨hlo, by simpa only [midpoint_cast] using lt_of_not_ge hmid⟩

theorem advance_bounded {q : ℚ} {M n : ℕ} {a : ℤ} (h : Bounded M (n + 1) a) :
    Bounded M n (advance q n a) := by
  obtain ⟨hlo, hhi⟩ := h
  rw [pow_succ] at hhi
  have hp : (0 : ℚ) ≤ 2 ^ n := by positivity
  unfold advance Bounded
  by_cases hmid : (midpoint n a : ℚ) ≤ q
  · rw [ite_eq_left hmid, midpoint_cast]
    constructor <;> linarith
  · rw [ite_eq_right hmid]
    exact ⟨hlo, by linarith⟩

theorem floor_eq_search {q : ℚ} {n : ℕ} {a : ℤ} (h : Bracket q n a) :
    search q n a = ⌊q⌋ := by
  induction n generalizing a with
  | zero =>
    change a = ⌊q⌋
    exact (Int.floor_eq_iff.mpr (by simpa [Bracket] using h)).symm
  | succ n ih => exact ih (advance_bracket h)

theorem abs_le_from_height {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    |q| ≤ (2 : ℚ) ^ B := by
  have hnum : |(q.num : ℚ)| ≤ (2 : ℚ) ^ B := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h.1
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  rw [← q.num_div_den, abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ q.den)]
  exact (div_le_self (abs_nonneg _) hden).trans hnum

theorem int_height {a : ℤ} {B : ℕ} (h : |(a : ℚ)| ≤ (2 : ℚ) ^ B) :
    BernsteinRatHeight (a : ℚ) B := by
  have ha : |a| ≤ ((2 ^ B : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.abs_eq_natAbs] at ha
  exact ⟨by simpa using Int.ofNat_le.mp ha, by simpa using Nat.one_le_two_pow (n := B)⟩

theorem lower_height {B n : ℕ} {a : ℤ} (h : Bounded B n a) :
    BernsteinRatHeight (a : ℚ) B := by
  apply int_height
  refine abs_le.mpr ⟨h.1, ?_⟩
  have hp : (0 : ℚ) ≤ 2 ^ n := by positivity
  linarith [h.2]

theorem midpoint_height {B n : ℕ} {a : ℤ} (h : Bounded B (n + 1) a) :
    BernsteinRatHeight (midpoint n a : ℚ) B := by
  apply int_height
  rw [midpoint_cast]
  have hp : (0 : ℚ) ≤ 2 ^ n := by positivity
  have hu := h.2
  rw [pow_succ] at hu
  exact abs_le.mpr ⟨by linarith [h.1], by linarith⟩

def start (M : ℕ) : ℤ := -(2 : ℤ) ^ M

@[simp] theorem start_cast (M : ℕ) : (start M : ℚ) = -(2 : ℚ) ^ M := by simp [start]

theorem start_bounded (M : ℕ) : Bounded M (M + 1) (start M) := by
  simp only [Bounded, start_cast, pow_succ, le_refl, true_and]
  linarith

theorem start_bracket {M : ℕ} {q : ℚ} (h : |q| < (2 : ℚ) ^ M) : Bracket q (M + 1) (start M) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  simp only [Bracket, start_cast, pow_succ]
  exact ⟨hlo.le, by linarith⟩

theorem scaled_height {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) (precision : ℕ) :
    BernsteinRatHeight ((2 : ℚ) ^ precision * q) (B + precision) := by
  have hScale : BernsteinRatHeight ((2 : ℚ) ^ precision) precision := by
    simpa [zpow_natCast] using binaryPower_height (precision : ℤ)
  simpa only [Nat.add_comm] using hScale.mul h

theorem scaled_strict_bound {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) (precision : ℕ) :
    |(2 : ℚ) ^ precision * q| < (2 : ℚ) ^ (B + precision + 1) := by
  have hg := abs_le_from_height (scaled_height h precision)
  rw [pow_succ]
  have hp : (0 : ℚ) < 2 ^ (B + precision) := by positivity
  linarith

/-- The two exact dyadic quantities used in the logarithm endpoints. -/
def lower (precision : ℕ) (q : ℚ) : ℚ :=
  (⌊(2 : ℚ) ^ precision * q⌋ : ℤ) / (2 : ℚ) ^ precision

def upper (precision : ℕ) (q : ℚ) : ℚ :=
  (⌈(2 : ℚ) ^ precision * q⌉ : ℤ) / (2 : ℚ) ^ precision

theorem lower_eq_search {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) (precision : ℕ) :
    lower precision q = (search ((2 : ℚ) ^ precision * q) (B + precision + 2)
      (start (B + precision + 1)) : ℚ) / (2 : ℚ) ^ precision := by
  unfold lower
  rw [floor_eq_search (start_bracket (scaled_strict_bound h precision))]

theorem upper_eq_neg_lower (precision : ℕ) (q : ℚ) : upper precision q = -lower precision (-q) := by
  simp [upper, lower, mul_neg, Int.floor_neg, neg_div]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.DyadicRounding
