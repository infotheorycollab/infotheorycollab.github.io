import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # Bit bounds for rational coefficients -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- The signed numerator and positive denominator fit within the same power-of-two bound. -/
def BernsteinRatHeight (q : ℚ) (bits : ℕ) : Prop :=
  q.num.natAbs ≤ 2 ^ bits ∧ q.den ≤ 2 ^ bits

/-- A signed numerator and denominator with room for unary length prefixes. -/
def bernsteinRatBitLength (q : ℚ) : ℕ :=
  3 + 2 * (Nat.clog 2 (q.num.natAbs + 1) + Nat.clog 2 (q.den + 1))

namespace BernsteinRatHeight

theorem bitLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    bernsteinRatBitLength q ≤ 4 * B + 7 := by
  obtain ⟨hqnum, hqden⟩ := h
  have hpow : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hnum : Nat.clog 2 (q.num.natAbs + 1) ≤ B + 1 :=
    Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  have hden : Nat.clog 2 (q.den + 1) ≤ B + 1 :=
    Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  unfold bernsteinRatBitLength
  omega

theorem mono {q : ℚ} {B B' : ℕ} (h : BernsteinRatHeight q B) (hB : B ≤ B') :
    BernsteinRatHeight q B' :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) hB), h.2.trans (Nat.pow_le_pow_right (by decide) hB)⟩

theorem natCast {n B : ℕ} (h : n ≤ 2 ^ B) : BernsteinRatHeight (n : ℚ) B := by
  exact ⟨by simpa using h, by simpa using (Nat.one_le_two_pow (n := B))⟩

theorem zero : BernsteinRatHeight 0 0 := by unfold BernsteinRatHeight; decide

theorem one : BernsteinRatHeight 1 0 := by unfold BernsteinRatHeight; decide

theorem neg {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) : BernsteinRatHeight (-q) B := by
  simpa [BernsteinRatHeight, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den] using h

private theorem normalized_fraction_height {n : ℤ} {d B : ℕ} (hd : 0 < d)
    (hn : n.natAbs ≤ 2 ^ B) (hdB : d ≤ 2 ^ B) :
    BernsteinRatHeight ((n : ℚ) / (d : ℚ)) B := by
  let q : ℚ := (n : ℚ) / (d : ℚ)
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨c, hc1, hc2⟩ :=
    Rat.exists_eq_mul_div_num_and_eq_mul_div_den n hd'
  change n = c * q.num at hc1
  change (d : ℤ) = c * q.den at hc2
  have hc : c ≠ 0 := by
    intro he
    rw [he, zero_mul] at hc2
    exact hd' hc2
  have hcpos : 1 ≤ c.natAbs := by
    have hh : c.natAbs ≠ 0 := fun hz => hc (Int.natAbs_eq_zero.mp hz)
    omega
  have hnum : n.natAbs = c.natAbs * q.num.natAbs := by rw [hc1, Int.natAbs_mul]
  have hden : d = c.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hc2
  exact ⟨(by rw [hnum] at hn; exact (Nat.le_mul_of_pos_left _ hcpos).trans hn),
    by rw [hden] at hdB; exact (Nat.le_mul_of_pos_left _ hcpos).trans hdB⟩

theorem mul {x y : ℚ} {B C : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y C) :
    BernsteinRatHeight (x * y) (B + C) := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  have hEq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    push_cast
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
  rw [hEq]
  refine normalized_fraction_height (Nat.mul_pos x.den_pos y.den_pos) ?_ ?_
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hx₁ hy₁
  · rw [pow_add]
    exact Nat.mul_le_mul hx₂ hy₂

theorem add {x y : ℚ} {B C : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y C) :
    BernsteinRatHeight (x + y) (B + C + 1) := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  rw [Rat.add_num_den, Rat.divInt_eq_div, ← Nat.cast_mul, ← Int.cast_natCast]
  refine normalized_fraction_height (Nat.mul_pos x.den_pos y.den_pos) ?_ ?_
  · have hn := Int.natAbs_add_le (x.num * (y.den : ℤ)) ((x.den : ℤ) * y.num)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
    rw [pow_succ, pow_add, Nat.mul_two]
    exact hn.trans (Nat.add_le_add (Nat.mul_le_mul hx₁ hy₂) (Nat.mul_le_mul hx₂ hy₁))
  · rw [pow_succ, pow_add, Nat.mul_two]
    exact (Nat.mul_le_mul hx₂ hy₂).trans (by omega)

theorem sub {x y : ℚ} {B C : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y C) :
    BernsteinRatHeight (x - y) (B + C + 1) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem inv {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) : BernsteinRatHeight q⁻¹ B := by
  by_cases hq : q = 0
  · simp only [hq, inv_zero]
    exact zero.mono (Nat.zero_le _)
  · rw [BernsteinRatHeight, Rat.den_inv_of_ne_zero hq]
    constructor
    · rw [Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast]
      have hs : q.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split <;> decide
      exact (Nat.mul_le_mul_right q.den hs).trans (by simpa using h.2)
    · exact h.1

theorem div {x y : ℚ} {B C : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y C) :
    BernsteinRatHeight (x / y) (B + C) := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv

theorem pow {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) (n : ℕ) :
    BernsteinRatHeight (q ^ n) (n * B) := by
  induction n with
  | zero => simpa using one
  | succ n hn =>
    rw [pow_succ, Nat.succ_mul]
    exact hn.mul h

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) {B : ℕ}
    (h : ∀ i ∈ s, BernsteinRatHeight (f i) B) :
    BernsteinRatHeight (∏ i ∈ s, f i) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {B : ℕ}
    (h : ∀ i ∈ s, BernsteinRatHeight (f i) B) :
    BernsteinRatHeight (∑ i ∈ s, f i) (s.card * (B + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, Nat.one_mul]
    have hb := (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact hb.mono (by omega)

end BernsteinRatHeight

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
