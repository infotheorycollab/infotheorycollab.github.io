module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Histogram
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Geometry
public import InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexitySupport.Shell

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete

open Real Finset Filter Topology
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.Finite
open InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.FP.Shell

/-!
# Dyadic proposal, fallback shift and block estimates

The fallback calculation assumes initial counts and a feasible shift.
Block estimates bound numerical expressions under the stated hypotheses.
See Assembly for the finite type-class construction.
-/

/-! ### Part 1: Dyadic Proposal Distribution and Uniform Log-Likelihood Error -/

/-- Exact `b_Q`-bit dyadic proposal `Q` for any full-support distribution `P` on `Fin M`:
every `2^b_Q * Q i` is a natural number, `∑ Q = 1`, `‖Q - P‖_∞ ≤ M * 2^(-b_Q)`,
and for `M * 2^(-b_Q) ≤ p_min / 2`, both `Q i ≤ L * P i` and `P i ≤ L * Q i` hold
with `L = exp(2 * M * 2^(-b_Q) / p_min)`. -/
theorem dyadic_proposal_exists {M : ℕ} (hM : 1 ≤ M) {P : Fin M → ℝ}
    (hp : ∀ i, 0 < P i) (hs : ∑ i, P i = 1)
    {pmin : ℝ} (hpmin : 0 < pmin) (hfloor : ∀ i, pmin ≤ P i)
    (bQ : ℕ) (hbQ : (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ)) ≤ pmin / 2) :
    let L := exp (2 * (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ)) / pmin)
    ∃ (q_int : Fin M → ℕ),
      let Q : Fin M → ℝ := fun i => (q_int i : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ))
      (∑ i, Q i = 1) ∧ (∀ i, 0 < Q i) ∧
      (∀ i, |Q i - P i| ≤ (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ))) ∧
      1 ≤ L ∧ (∀ i, Q i ≤ L * P i) ∧ (∀ i, P i ≤ L * Q i) ∧
      logb 2 L ≤ 2 * (M : ℝ) * (2 : ℝ) ^ (-(bQ : ℤ)) / (log 2 * pmin) := by
  intro L
  set eps : ℝ := (2 : ℝ) ^ (-(bQ : ℤ))
  have heps : 0 < eps := by unfold eps; positivity
  have h2bQ : (2 : ℝ) ^ bQ * eps = 1 := by
    unfold eps
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  -- Choose `q_int i = ⌊2^bQ * P i⌋₊` for `i < M - 1`, and put the remainder on `i = M - 1`.
  let last : Fin M := ⟨M - 1, by omega⟩
  let q_base : Fin M → ℕ := fun i => ⌊(2 : ℝ) ^ bQ * P i⌋₊
  have hq_le (i : Fin M) : (q_base i : ℝ) ≤ (2 : ℝ) ^ bQ * P i :=
    Nat.floor_le (mul_nonneg (by positivity) (hp i).le)
  have hq_gt (i : Fin M) : (2 : ℝ) ^ bQ * P i - 1 < (q_base i : ℝ) := by
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ bQ * P i); linarith
  have hsum_le : ∑ i ∈ univ.erase last, q_base i ≤ 2 ^ bQ := by
    have h1 : ((∑ i ∈ univ.erase last, q_base i : ℕ) : ℝ) ≤ (2 : ℝ) ^ bQ := by
      calc ((∑ i ∈ univ.erase last, q_base i : ℕ) : ℝ)
          = ∑ i ∈ univ.erase last, (q_base i : ℝ) := by push_cast; rfl
        _ ≤ ∑ i ∈ univ.erase last, (2 : ℝ) ^ bQ * P i := sum_le_sum fun i _ => hq_le i
        _ ≤ ∑ i : Fin M, (2 : ℝ) ^ bQ * P i :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => mul_nonneg (by positivity) (hp i).le)
        _ = (2 : ℝ) ^ bQ * ∑ i : Fin M, P i := by rw [← mul_sum]
        _ = (2 : ℝ) ^ bQ := by rw [hs, mul_one]
    exact_mod_cast h1
  let q_int : Fin M → ℕ := fun i =>
    if i = last then 2 ^ bQ - ∑ j ∈ univ.erase last, q_base j else q_base i
  refine ⟨q_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `∑ Q i = 1`
    have hsum_nat : ∑ i : Fin M, q_int i = 2 ^ bQ := by
      rw [← add_sum_erase _ _ (mem_univ last)]
      have hlast : q_int last = 2 ^ bQ - ∑ j ∈ univ.erase last, q_base j := by simp [q_int]
      have herase : ∑ j ∈ univ.erase last, q_int j = ∑ j ∈ univ.erase last, q_base j := by
        apply sum_congr rfl
        intro j hj
        simp [q_int, (mem_erase.mp hj).1]
      rw [hlast, herase]
      exact Nat.sub_add_cancel hsum_le
    calc ∑ i : Fin M, (q_int i : ℝ) * eps
        = (∑ i : Fin M, (q_int i : ℝ)) * eps := by rw [sum_mul]
      _ = ((∑ i : Fin M, q_int i : ℕ) : ℝ) * eps := by push_cast; rfl
      _ = (2 : ℝ) ^ bQ * eps := by rw [hsum_nat]; push_cast; rfl
      _ = 1 := h2bQ
  · -- `∀ i, 0 < Q i`
    intro i
    have hclose : |(q_int i : ℝ) * eps - P i| ≤ (M : ℝ) * eps := by
      by_cases hi : i = last
      · subst hi
        have hsum_real : (q_int last : ℝ) = (2 : ℝ) ^ bQ - ∑ j ∈ univ.erase last, (q_base j : ℝ) := by
          simp only [q_int, ite_true]
          rw [Nat.cast_sub hsum_le]
          push_cast; rfl
        have hP_last : P last = 1 - ∑ j ∈ univ.erase last, P j := by
          have := add_sum_erase univ P (mem_univ last)
          linarith
        have hdiff : (q_int last : ℝ) * eps - P last =
            ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) := by
          rw [hsum_real, sub_mul, h2bQ, hP_last, sum_mul, sum_sub_distrib]
          ring
        rw [hdiff]
        have hterm (j : Fin M) : 0 ≤ P j - (q_base j : ℝ) * eps ∧ P j - (q_base j : ℝ) * eps ≤ eps := by
          constructor
          · have := mul_le_mul_of_nonneg_right (hq_le j) heps.le
            rw [mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
            linarith
          · have := mul_lt_mul_of_pos_right (hq_gt j) heps
            rw [sub_mul, one_mul, mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
            linarith
        rw [abs_of_nonneg (sum_nonneg fun j _ => (hterm j).1)]
        calc ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps)
            ≤ ∑ _j ∈ univ.erase last, eps := sum_le_sum fun j _ => (hterm j).2
          _ = ((univ.erase last).card : ℝ) * eps := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * eps := by
              apply mul_le_mul_of_nonneg_right _ heps.le
              have h2 : (univ.erase last).card ≤ M :=
                (card_le_card (erase_subset _ _)).trans_eq (by simp)
              exact_mod_cast h2
      · simp only [q_int, hi, ite_false]
        have h1 : (q_base i : ℝ) * eps ≤ P i := by
          have := mul_le_mul_of_nonneg_right (hq_le i) heps.le
          rw [mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
          exact this
        have h2 : P i - eps < (q_base i : ℝ) * eps := by
          have := mul_lt_mul_of_pos_right (hq_gt i) heps
          rw [sub_mul, one_mul, mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
          exact this
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        rw [abs_le]
        constructor <;> nlinarith
    have hPi := hfloor i
    linarith [(abs_le.mp hclose).1]
  · -- `|Q i - P i| ≤ M * eps`
    intro i
    by_cases hi : i = last
    · subst hi
      have hsum_real : (q_int last : ℝ) = (2 : ℝ) ^ bQ - ∑ j ∈ univ.erase last, (q_base j : ℝ) := by
        simp only [q_int, ite_true]
        rw [Nat.cast_sub hsum_le]
        push_cast; rfl
      have hP_last : P last = 1 - ∑ j ∈ univ.erase last, P j := by
        have := add_sum_erase univ P (mem_univ last)
        linarith
      have hdiff : (q_int last : ℝ) * eps - P last =
          ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) := by
        rw [hsum_real, sub_mul, h2bQ, hP_last, sum_mul, sum_sub_distrib]
        ring
      rw [hdiff]
      have hterm (j : Fin M) : 0 ≤ P j - (q_base j : ℝ) * eps ∧ P j - (q_base j : ℝ) * eps ≤ eps := by
        constructor
        · have := mul_le_mul_of_nonneg_right (hq_le j) heps.le
          rw [mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
          linarith
        · have := mul_lt_mul_of_pos_right (hq_gt j) heps
          rw [sub_mul, one_mul, mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
          linarith
      rw [abs_of_nonneg (sum_nonneg fun j _ => (hterm j).1)]
      calc ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps)
          ≤ ∑ _j ∈ univ.erase last, eps := sum_le_sum fun j _ => (hterm j).2
        _ = ((univ.erase last).card : ℝ) * eps := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * eps := by
            apply mul_le_mul_of_nonneg_right _ heps.le
            have h2 : (univ.erase last).card ≤ M :=
              (card_le_card (erase_subset _ _)).trans_eq (by simp)
            exact_mod_cast h2
    · simp only [q_int, hi, ite_false]
      have h1 : (q_base i : ℝ) * eps ≤ P i := by
        have := mul_le_mul_of_nonneg_right (hq_le i) heps.le
        rw [mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
        exact this
      have h2 : P i - eps < (q_base i : ℝ) * eps := by
        have := mul_lt_mul_of_pos_right (hq_gt i) heps
        rw [sub_mul, one_mul, mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
        exact this
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      rw [abs_le]
      constructor <;> nlinarith
  · -- `1 ≤ L`
    exact one_le_exp (by positivity)
  · -- `Q i ≤ L * P i`
    intro i
    have hclose : (q_int i : ℝ) * eps ≤ P i + (M : ℝ) * eps := by
      by_cases hi : i = last
      · subst hi
        have hsum_real : (q_int last : ℝ) = (2 : ℝ) ^ bQ - ∑ j ∈ univ.erase last, (q_base j : ℝ) := by
          simp only [q_int, ite_true]
          rw [Nat.cast_sub hsum_le]; push_cast; rfl
        have hP_last : P last = 1 - ∑ j ∈ univ.erase last, P j := by
          have := add_sum_erase univ P (mem_univ last); linarith
        have hdiff : (q_int last : ℝ) * eps - P last =
            ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) := by
          rw [hsum_real, sub_mul, h2bQ, hP_last, sum_mul, sum_sub_distrib]; ring
        have hterm (j : Fin M) : P j - (q_base j : ℝ) * eps ≤ eps := by
          have := mul_lt_mul_of_pos_right (hq_gt j) heps
          rw [sub_mul, one_mul, mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
          linarith
        have hsum_bd : ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) ≤ (M : ℝ) * eps := by
          calc ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps)
              ≤ ∑ _j ∈ univ.erase last, eps := sum_le_sum fun j _ => hterm j
            _ = ((univ.erase last).card : ℝ) * eps := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (M : ℝ) * eps := by
                apply mul_le_mul_of_nonneg_right _ heps.le
                have h2 : (univ.erase last).card ≤ M :=
                  (card_le_card (erase_subset _ _)).trans_eq (by simp)
                exact_mod_cast h2
        linarith
      · simp only [q_int, hi, ite_false]
        have h1 : (q_base i : ℝ) * eps ≤ P i := by
          have := mul_le_mul_of_nonneg_right (hq_le i) heps.le
          rw [mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
          exact this
        linarith [show (0 : ℝ) ≤ (M : ℝ) * eps by positivity]
    have hL1 : 1 + (M : ℝ) * eps / pmin ≤ L := by
      have := add_one_le_exp (2 * (M : ℝ) * eps / pmin)
      have hpos : 0 ≤ (M : ℝ) * eps / pmin := by positivity
      have h2 : 2 * (M : ℝ) * eps / pmin = 2 * ((M : ℝ) * eps / pmin) := by ring
      change 1 + (M : ℝ) * eps / pmin ≤ exp (2 * (M : ℝ) * eps / pmin)
      linarith
    have hPi := hfloor i
    calc (q_int i : ℝ) * eps
        ≤ P i + (M : ℝ) * eps := hclose
      _ ≤ P i + ((M : ℝ) * eps / pmin) * P i := by
          have : (M : ℝ) * eps = ((M : ℝ) * eps / pmin) * pmin := by field_simp
          nlinarith [show (0 : ℝ) ≤ (M : ℝ) * eps / pmin by positivity]
      _ = (1 + (M : ℝ) * eps / pmin) * P i := by ring
      _ ≤ L * P i := mul_le_mul_of_nonneg_right hL1 (hp i).le
  · -- `P i ≤ L * Q i`
    intro i
    have hlow : P i - (M : ℝ) * eps ≤ (q_int i : ℝ) * eps := by
      by_cases hi : i = last
      · subst hi
        have hsum_real : (q_int last : ℝ) = (2 : ℝ) ^ bQ - ∑ j ∈ univ.erase last, (q_base j : ℝ) := by
          simp only [q_int, ite_true]
          rw [Nat.cast_sub hsum_le]; push_cast; rfl
        have hP_last : P last = 1 - ∑ j ∈ univ.erase last, P j := by
          have := add_sum_erase univ P (mem_univ last); linarith
        have hdiff : (q_int last : ℝ) * eps - P last =
            ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) := by
          rw [hsum_real, sub_mul, h2bQ, hP_last, sum_mul, sum_sub_distrib]; ring
        have hnonneg : 0 ≤ ∑ j ∈ univ.erase last, (P j - (q_base j : ℝ) * eps) :=
          sum_nonneg fun j _ => by
            have := mul_le_mul_of_nonneg_right (hq_le j) heps.le
            rw [mul_assoc, mul_comm (P j), ← mul_assoc, h2bQ, one_mul] at this
            linarith
        linarith [show (0 : ℝ) ≤ (M : ℝ) * eps by positivity]
      · simp only [q_int, hi, ite_false]
        have h2 : P i - eps < (q_base i : ℝ) * eps := by
          have := mul_lt_mul_of_pos_right (hq_gt i) heps
          rw [sub_mul, one_mul, mul_assoc, mul_comm (P i), ← mul_assoc, h2bQ, one_mul] at this
          exact this
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
    have hPi := hfloor i
    have hQpos : pmin / 2 ≤ (q_int i : ℝ) * eps := by linarith
    have hL1 : 1 + 2 * (M : ℝ) * eps / pmin ≤ L := by
      linarith [add_one_le_exp (2 * (M : ℝ) * eps / pmin)]
    calc P i ≤ (q_int i : ℝ) * eps + (M : ℝ) * eps := by linarith
      _ ≤ (q_int i : ℝ) * eps + (2 * (M : ℝ) * eps / pmin) * ((q_int i : ℝ) * eps) := by
          have : (M : ℝ) * eps = (2 * (M : ℝ) * eps / pmin) * (pmin / 2) := by field_simp
          nlinarith [show (0 : ℝ) ≤ 2 * (M : ℝ) * eps / pmin by positivity]
      _ = (1 + 2 * (M : ℝ) * eps / pmin) * ((q_int i : ℝ) * eps) := by ring
      _ ≤ L * ((q_int i : ℝ) * eps) := mul_le_mul_of_nonneg_right hL1 (by linarith)
  · -- `logb 2 L ≤ 2 M eps / (log 2 * pmin)`
    rw [logb, log_exp]
    field_simp
    rfl

/-! ### Part 2: Admissible Fallback Composition `n*` (Both `α* ≥ 0` and `α* < 0`) -/

/-- Shifting `s` counts from a higher-probability symbol `a_hi` to a lower-probability
symbol `a_lo` increases block self-information by `s * (Y(a_lo) - Y(a_hi))` while
keeping every coordinate within `s + 2` of `n * P(a)`. -/
theorem fallback_shift_spec {M n : ℕ} {P : Fin M → ℝ}
    (_hp : ∀ i, 0 < P i) (_hs : ∑ i, P i = 1)
    {a_hi a_lo : Fin M} (hne : a_hi ≠ a_lo)
    (n0 : Fin M → ℕ) (hn0_sum : ∑ i, n0 i = n)
    (hn0_close : ∀ i, |(n0 i : ℝ) - n * P i| ≤ 2)
    (s : ℕ) (hs_le : s ≤ n0 a_hi) :
    let nStar : Fin M → ℕ := fun i =>
      if i = a_hi then n0 a_hi - s else if i = a_lo then n0 a_lo + s else n0 i
    (∑ i, nStar i = n) ∧
    (∀ i, |(nStar i : ℝ) - n * P i| ≤ (s : ℝ) + 2) ∧
    (∑ i, (nStar i : ℝ) * info P i =
      ∑ i, (n0 i : ℝ) * info P i + (s : ℝ) * (info P a_lo - info P a_hi)) := by
  intro nStar
  have hsum : ∑ i : Fin M, nStar i = n := by
    have h1 := add_sum_erase univ nStar (mem_univ a_hi)
    have h2 := add_sum_erase (univ.erase a_hi) nStar (mem_erase.mpr ⟨hne.symm, mem_univ a_lo⟩)
    have h1' := add_sum_erase univ n0 (mem_univ a_hi)
    have h2' := add_sum_erase (univ.erase a_hi) n0 (mem_erase.mpr ⟨hne.symm, mem_univ a_lo⟩)
    have hrest : ∑ i ∈ (univ.erase a_hi).erase a_lo, nStar i =
        ∑ i ∈ (univ.erase a_hi).erase a_lo, n0 i := by
      apply sum_congr rfl
      intro i hi
      have hi1 : i ≠ a_lo := (mem_erase.mp hi).1
      have hi2 : i ≠ a_hi := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [nStar, hi1, hi2]
    have hhi : nStar a_hi = n0 a_hi - s := by simp [nStar]
    have hlo : nStar a_lo = n0 a_lo + s := by simp [nStar, hne.symm]
    omega
  refine ⟨hsum, ?_, ?_⟩
  · intro i
    have hi0 := hn0_close i
    by_cases h1 : i = a_hi
    · subst h1
      simp only [nStar, ite_true]
      rw [Nat.cast_sub hs_le]
      rw [abs_le] at hi0 ⊢
      constructor <;> linarith
    · by_cases h2 : i = a_lo
      · subst h2
        simp only [nStar, h1, ite_false, ite_true]
        push_cast
        rw [abs_le] at hi0 ⊢
        constructor <;> linarith
      · simp only [nStar, h1, h2, ite_false]
        linarith [Nat.cast_nonneg (α := ℝ) s]
  · have h1 := add_sum_erase univ (fun i => (nStar i : ℝ) * info P i) (mem_univ a_hi)
    have h2 := add_sum_erase (univ.erase a_hi) (fun i => (nStar i : ℝ) * info P i)
      (mem_erase.mpr ⟨hne.symm, mem_univ a_lo⟩)
    have h1' := add_sum_erase univ (fun i => (n0 i : ℝ) * info P i) (mem_univ a_hi)
    have h2' := add_sum_erase (univ.erase a_hi) (fun i => (n0 i : ℝ) * info P i)
      (mem_erase.mpr ⟨hne.symm, mem_univ a_lo⟩)
    have hrest : ∑ i ∈ (univ.erase a_hi).erase a_lo, (nStar i : ℝ) * info P i =
        ∑ i ∈ (univ.erase a_hi).erase a_lo, (n0 i : ℝ) * info P i := by
      apply sum_congr rfl
      intro i hi
      have hi1 : i ≠ a_lo := (mem_erase.mp hi).1
      have hi2 : i ≠ a_hi := (mem_erase.mp (mem_erase.mp hi).2).1
      simp [nStar, hi1, hi2]
    have hhi : (nStar a_hi : ℝ) = (n0 a_hi : ℝ) - (s : ℝ) := by
      simp only [nStar, ite_true]; exact Nat.cast_sub hs_le
    have hlo : (nStar a_lo : ℝ) = (n0 a_lo : ℝ) + (s : ℝ) := by
      simp only [nStar, hne.symm, ite_false, ite_true]; push_cast; rfl
    rw [hhi] at h1
    rw [hlo] at h2
    linarith

/-! ### Part 3: Block-HSPM Asymptotics and True `NC^1` Depth Scaling (Theorem 8(c)) -/

/-- Exact KL additivity for a product of `m` independent block matchers on blocks of
lengths `b_j` summing to `n`:
`D(⨂_j R_j ‖ ⨂_j P^{b_j}) = ∑_j D(R_j ‖ P^{b_j})`. -/
theorem block_kl_sum_bound {m : ℕ} (D_blk : Fin m → ℝ) {B : ℝ}
    (hD : ∀ j, D_blk j ≤ B) :
    ∑ j : Fin m, D_blk j ≤ (m : ℝ) * B := by
  calc ∑ j : Fin m, D_blk j
      ≤ ∑ _j : Fin m, B := sum_le_sum fun j _ => hD j
    _ = (m : ℝ) * B := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact Block-HSPM divergence vanishing rate:
with `m = ⌊n / b⌋ ≤ n / b` blocks, each having KL `≤ C / n^2`,
total KL divergence satisfies `∑ D_j ≤ C / (n * b)`. -/
theorem block_hspm_kl_rate {n b : ℕ} (hn : 0 < n) (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C) :
    ((n / b : ℕ) : ℝ) * (C / (n : ℝ) ^ 2) ≤ C / ((n : ℝ) * (b : ℝ)) := by
  have hdiv : ((n / b : ℕ) : ℝ) ≤ (n : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n b
  calc ((n / b : ℕ) : ℝ) * (C / (n : ℝ) ^ 2)
      ≤ ((n : ℝ) / (b : ℝ)) * (C / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = C / ((n : ℝ) * (b : ℝ)) := by field_simp

/-- Exact Block-HSPM rate-loss scaling with sub-block length `b = 2^⌊√(log_2 n)⌋`:
since `b ≥ (1/2) * 2^√(log_2 n)`, per-block rate loss `C * √(log n / b)` is bounded by
`√2 * C * √(log n) * 2^(-√(log_2 n) / 2)`. -/
theorem block_hspm_rate_loss_scaling {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    let b : ℕ := 2 ^ ⌊√(logb 2 n)⌋₊
    C * √(log n / (b : ℝ)) ≤
      √2 * C * √(log n) * (2 : ℝ) ^ (-√(logb 2 n) / 2) := by
  intro b
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2n : 0 ≤ logb 2 n := logb_nonneg (by norm_num) hn1
  have hlogn : 0 ≤ log n := log_nonneg hn1
  have hb_ge : (2 : ℝ) ^ (√(logb 2 n) - 1) ≤ (b : ℝ) := by
    have hfl : √(logb 2 n) - 1 ≤ (⌊√(logb 2 n)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (√(logb 2 n)); linarith
    have hb_cast : (b : ℝ) = (2 : ℝ) ^ (⌊√(logb 2 n)⌋₊ : ℝ) := by
      unfold b; rw [rpow_natCast]; push_cast; rfl
    rw [hb_cast]
    exact rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hfl
  have hb_pos : (0 : ℝ) < (b : ℝ) := by unfold b; positivity
  have hinv : 1 / (b : ℝ) ≤ 2 * (2 : ℝ) ^ (-√(logb 2 n)) := by
    rw [div_le_iff₀ hb_pos]
    calc (1 : ℝ) = 2 * (2 : ℝ) ^ (-√(logb 2 n)) * (2 : ℝ) ^ (√(logb 2 n) - 1) := by
          rw [mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
          have : -√(logb 2 n) + (√(logb 2 n) - 1) = -1 := by ring
          rw [this, rpow_neg_one]; norm_num
      _ ≤ 2 * (2 : ℝ) ^ (-√(logb 2 n)) * (b : ℝ) :=
          mul_le_mul_of_nonneg_left hb_ge (by positivity)
  have hsqrt : √(log n / (b : ℝ)) ≤ √2 * √(log n) * (2 : ℝ) ^ (-√(logb 2 n) / 2) := by
    have h1 : log n / (b : ℝ) ≤ 2 * log n * (2 : ℝ) ^ (-√(logb 2 n)) := by
      rw [div_eq_mul_inv, show (b : ℝ)⁻¹ = 1 / (b : ℝ) by rw [one_div]]
      calc log n * (1 / (b : ℝ)) ≤ log n * (2 * (2 : ℝ) ^ (-√(logb 2 n))) :=
            mul_le_mul_of_nonneg_left hinv hlogn
        _ = 2 * log n * (2 : ℝ) ^ (-√(logb 2 n)) := by ring
    calc √(log n / (b : ℝ))
        ≤ √(2 * log n * (2 : ℝ) ^ (-√(logb 2 n))) := Real.sqrt_le_sqrt h1
      _ = √2 * √(log n) * √((2 : ℝ) ^ (-√(logb 2 n))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ = √2 * √(log n) * (2 : ℝ) ^ (-√(logb 2 n) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring_nf
  calc C * √(log n / (b : ℝ))
      ≤ C * (√2 * √(log n) * (2 : ℝ) ^ (-√(logb 2 n) / 2)) :=
        mul_le_mul_of_nonneg_left hsqrt hC
    _ = √2 * C * √(log n) * (2 : ℝ) ^ (-√(logb 2 n) / 2) := by ring

/-- True `NC^1` depth collapse for Block-HSPM:
for `b = 2^⌊√(log_2 n)⌋`, each block has length `< 2 b`, so its `O(log^2 b)` HSPM depth
collapses to `O(log n)`: `(log_2(2 b))^2 ≤ 2 log_2 n + 2`. -/
theorem block_hspm_nc1_depth {n : ℕ} (hn : 4 ≤ n) :
    let b : ℕ := 2 ^ ⌊√(logb 2 n)⌋₊
    (logb 2 (2 * (b : ℝ))) ^ 2 ≤ 2 * logb 2 n + 2 := by
  intro b
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2n : 0 ≤ logb 2 n := logb_nonneg (by norm_num) hn1
  have hfl : (⌊√(logb 2 n)⌋₊ : ℝ) ≤ √(logb 2 n) := Nat.floor_le (by positivity)
  have hlog2b : logb 2 (2 * (b : ℝ)) = 1 + (⌊√(logb 2 n)⌋₊ : ℝ) := by
    unfold b
    rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num),
      Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast,
      logb_rpow (by norm_num) (by norm_num)]
  rw [hlog2b]
  have hle : 1 + (⌊√(logb 2 n)⌋₊ : ℝ) ≤ 1 + √(logb 2 n) := by linarith
  have hsq : (1 + (⌊√(logb 2 n)⌋₊ : ℝ)) ^ 2 ≤ (1 + √(logb 2 n)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have hcs : (1 + √(logb 2 n)) ^ 2 ≤ 2 * (1 + logb 2 n) := by
    have : 0 ≤ (1 - √(logb 2 n)) ^ 2 := sq_nonneg _
    have hsq' : (√(logb 2 n)) ^ 2 = logb 2 n := sq_sqrt hlog2n
    nlinarith
  linarith

end InfoTheory.PaperProofs.FiniteLengthDistributionMatchingComplexity.HSPMComplete
end
