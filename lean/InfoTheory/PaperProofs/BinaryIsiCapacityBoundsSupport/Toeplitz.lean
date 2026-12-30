import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Exact row sums for the triangular Toeplitz weights in the binary ISI converse. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- The positive-part weight at lag `k`. -/
noncomputable def isi_bandWeight (p : ℝ) (k : ℕ) : ℝ :=
  max (1 - 2 * p * (k : ℝ)) 0

/-- The two-sided sum of the band weights, including the main diagonal. -/
noncomputable def isi_bandSum (p : ℝ) (L : ℕ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range L, isi_bandWeight p (k + 1)

/-- The two-sided sum of the squared band weights. -/
noncomputable def isi_bandSquareSum (p : ℝ) (L : ℕ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range L, isi_bandWeight p (k + 1) ^ 2

private theorem isi_bandScale {p θ : ℝ} {L : ℕ} (hp : 0 < p)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    1 = 2 * p * ((L : ℝ) + θ) :=
  ((div_eq_iff (by positivity)).mp hdecomp).trans (mul_comm _ _)

theorem isi_bandWeight_zero (p : ℝ) : isi_bandWeight p 0 = 1 := by
  simp [isi_bandWeight]

theorem isi_bandWeight_eq_zero_of_lt {p θ : ℝ} {L k : ℕ} (hp : 0 < p) (hθ : θ < 1)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) (hk : L < k) :
    isi_bandWeight p k = 0 := by
  have hcast : (L : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show L + 1 ≤ k from hk)
  unfold isi_bandWeight
  apply max_eq_right
  rw [isi_bandScale hp hdecomp, ← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hcast, hθ])

private theorem isi_bandMoment (L d : ℕ) {p θ : ℝ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    (∑ k ∈ Finset.range L, isi_bandWeight p (k + 1) ^ d) =
      (2 * p) ^ d * ∑ k ∈ Finset.range L, ((k : ℝ) + θ) ^ d := by
  have hscale := isi_bandScale hp hdecomp
  calc
    _ = ∑ k ∈ Finset.range L, (2 * p * (((L - 1 - k : ℕ) : ℝ) + θ)) ^ d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hcast : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show k + 1 ≤ L from hk')
      have hnonneg : 0 ≤ 1 - 2 * p * ((k : ℝ) + 1) := by
        calc
          0 ≤ 2 * p * (((L : ℝ) + θ) - ((k : ℝ) + 1)) :=
            mul_nonneg (by positivity) (by linarith only [hcast, hθ])
          _ = 2 * p * ((L : ℝ) + θ) - 2 * p * ((k : ℝ) + 1) := by ring
          _ = _ := by rw [← hscale]
      rw [isi_bandWeight, Nat.cast_add, Nat.cast_one, max_eq_left hnonneg,
        Nat.cast_sub (by omega : k ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      congr 1
      calc
        _ = 2 * p * ((L : ℝ) + θ) - 2 * p * ((k : ℝ) + 1) := by rw [← hscale]
        _ = _ := by ring
    _ = ∑ k ∈ Finset.range L, (2 * p * ((k : ℝ) + θ)) ^ d :=
      Finset.sum_range_reflect (fun k : ℕ => (2 * p * ((k : ℝ) + θ)) ^ d) L
    _ = _ := by simp only [mul_pow, Finset.mul_sum]

private theorem isi_sum_shift (L : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.range L, ((k : ℝ) + θ)) =
      (L : ℝ) * ((L : ℝ) - 1) / 2 + (L : ℝ) * θ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem isi_sum_shift_sq (L : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.range L, ((k : ℝ) + θ) ^ 2) =
      (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 +
        θ * (L : ℝ) * ((L : ℝ) - 1) + (L : ℝ) * θ ^ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The polynomial expression for the absolute row-sum bound. -/
theorem isi_bandSum_eq {p θ : ℝ} {L : ℕ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    isi_bandSum p L = 2 * p * (((L : ℝ) + θ) ^ 2 + θ * (1 - θ)) := by
  have hm := isi_bandMoment L 1 hp hθ hdecomp
  simp only [pow_one] at hm
  rw [isi_bandSum, hm, isi_sum_shift]
  linear_combination isi_bandScale hp hdecomp

/-- The reciprocal expression for the same row-sum bound. -/
theorem isi_bandSum_eq_reciprocal {p θ : ℝ} {L : ℕ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    isi_bandSum p L = 1 / (2 * p) + 2 * p * θ * (1 - θ) := by
  rw [isi_bandSum_eq hp hθ hdecomp, ← hdecomp, mul_add]
  field_simp [hp.ne'] <;> ring

theorem isi_bandSum_le {p θ : ℝ} {L : ℕ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    isi_bandSum p L ≤ 1 / (2 * p) + p / 2 := by
  rw [isi_bandSum_eq_reciprocal hp hθ hdecomp]
  have hb : θ * (1 - θ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (θ - 1 / 2)]
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * p by positivity)
  nlinarith only [hm]

/-- The polynomial expression for the squared weights, including the main diagonal. -/
theorem isi_bandSquareSum_eq {p θ : ℝ} {L : ℕ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    isi_bandSquareSum p L =
      4 * p ^ 2 * (2 / 3 * ((L : ℝ) + θ) ^ 3 + 1 / 3 * (L : ℝ) +
        θ ^ 2 * (1 - 2 / 3 * θ)) := by
  rw [isi_bandSquareSum, isi_bandMoment L 2 hp hθ hdecomp, isi_sum_shift_sq]
  linear_combination (1 + 2 * p * ((L : ℝ) + θ)) * (isi_bandScale hp hdecomp)

theorem isi_inv_lt_bandSquareSum {p θ : ℝ} {L : ℕ} (hp : 0 < p) (hθ : 0 ≤ θ)
    (hθ' : θ < 1) (hdecomp : 1 / (2 * p) = (L : ℝ) + θ) :
    1 / (3 * p) < isi_bandSquareSum p L := by
  have hfactor : 0 < 1 - 2 / 3 * θ := by linarith only [hθ']
  have hrem : 0 < 1 / 3 * (L : ℝ) + θ ^ 2 * (1 - 2 / 3 * θ) := by
    by_cases hL : L = 0
    · subst L
      have heq : 1 / (2 * p) = θ := by simpa using hdecomp
      have hθpos : 0 < θ := by rw [← heq]; positivity
      simpa using mul_pos (pow_pos hθpos 2) hfactor
    · have hLpos : 0 < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hL)
      positivity
  have hrecip : 4 * p ^ 2 * (2 / 3 * ((L : ℝ) + θ) ^ 3) = 1 / (3 * p) := by
    rw [← hdecomp]
    field_simp [hp.ne'] <;> ring
  rw [isi_bandSquareSum_eq hp hθ hdecomp, ← hrecip]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  linarith only [hrem]

open Lean Elab Command in
run_cmd do
  for n in [``isi_bandWeight_zero, ``isi_bandWeight_eq_zero_of_lt, ``isi_bandSum_eq,
      ``isi_bandSum_eq_reciprocal, ``isi_bandSum_le, ``isi_bandSquareSum_eq,
      ``isi_inv_lt_bandSquareSum] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
