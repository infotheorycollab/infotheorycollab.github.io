import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TorusDistanceCounts

/-! Exact aggregate wrapped-axis and diagonal distances. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private theorem sum_tail_int (m : ℤ) (k : ℕ) :
    (∑ n ∈ Finset.Icc 1 k, (m + 1 - 2 * (n : ℤ))) = (k : ℤ) * (m - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    ring

private theorem sum_tail_sq_int (m : ℤ) (k : ℕ) :
    3 * (∑ n ∈ Finset.Icc 1 k, (m + 1 - 2 * (n : ℤ)) ^ 2) =
      (k : ℤ) * (3 * (m - k) ^ 2 + ((k : ℤ) ^ 2 - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linear_combination ih

private theorem tail_cast {m n : ℕ} (hn : n ≤ m / 2) :
    ((m + 1 - 2 * n : ℕ) : ℤ) = (m : ℤ) + 1 - 2 * (n : ℤ) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]
  simp

theorem wrappedAxisLength_sum_exact (m : ℕ) [NeZero m] :
    4 * (∑ x : ZMod m, wrappedAxisLength x) = m ^ 2 - m % 2 := by
  have hcast :
      ((∑ x : ZMod m, wrappedAxisLength x : ℕ) : ℤ) =
        (m / 2 : ℕ) * ((m : ℤ) - ((m / 2 : ℕ) : ℤ)) := by
    rw [wrappedAxisLength_sum_eq_tail, Nat.cast_sum]
    calc
      _ = ∑ n ∈ Finset.Icc 1 (m / 2), ((m : ℤ) + 1 - 2 * (n : ℤ)) :=
        Finset.sum_congr rfl fun n hn => tail_cast (Finset.mem_Icc.mp hn).2
      _ = _ := sum_tail_int m (m / 2)
  have hsub : m % 2 ≤ m ^ 2 := by
    have hp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hmul : m ≤ m * m := by
      calc m = m * 1 := (mul_one _).symm
           _ ≤ m * m := Nat.mul_le_mul_left _ (by omega)
    rw [pow_two]
    exact (Nat.mod_le _ _).trans hmul
  have hresult : 4 * ((∑ x : ZMod m, wrappedAxisLength x : ℕ) : ℤ) =
      ((m ^ 2 - m % 2 : ℕ) : ℤ) := by
    rw [hcast, Nat.cast_sub hsub, Nat.cast_pow]
    let k : ℤ := ((m / 2 : ℕ) : ℤ)
    change 4 * (k * ((m : ℤ) - k)) = (m : ℤ) ^ 2 - ((m % 2 : ℕ) : ℤ)
    have hm : (m : ℤ) = 2 * k + ((m % 2 : ℕ) : ℤ) := by dsimp [k]; omega
    have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hpar with h | h <;> rw [h] at hm ⊢ <;> push_cast at hm ⊢ <;> rw [hm] <;> ring
  exact_mod_cast hresult

theorem wrappedMinLength_sum_exact (m : ℕ) [NeZero m] :
    6 * (∑ u : ZMod m × ZMod m, min (wrappedAxisLength u.1) (wrappedAxisLength u.2)) =
      m * (m ^ 2 - 1) := by
  have hcast :
      ((∑ u : ZMod m × ZMod m, min (wrappedAxisLength u.1) (wrappedAxisLength u.2) : ℕ) : ℤ) =
        ∑ n ∈ Finset.Icc 1 (m / 2), ((m : ℤ) + 1 - 2 * (n : ℤ)) ^ 2 := by
    rw [wrappedMinLength_sum_eq_tail, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Nat.cast_pow, tail_cast (Finset.mem_Icc.mp hn).2]
  have hp : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hsub : 1 ≤ m ^ 2 := by
    rw [pow_two]
    exact Nat.mul_pos hp hp
  have hresult : 6 * ((∑ u : ZMod m × ZMod m,
      min (wrappedAxisLength u.1) (wrappedAxisLength u.2) : ℕ) : ℤ) =
      ((m * (m ^ 2 - 1) : ℕ) : ℤ) := by
    rw [hcast, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_one,
      show (6 : ℤ) = 2 * 3 by decide, mul_assoc, sum_tail_sq_int]
    let k : ℤ := ((m / 2 : ℕ) : ℤ)
    change 2 * (k * (3 * ((m : ℤ) - k) ^ 2 + (k ^ 2 - 1))) = (m : ℤ) * ((m : ℤ) ^ 2 - 1)
    have hm : (m : ℤ) = 2 * k + ((m % 2 : ℕ) : ℤ) := by dsimp [k]; omega
    have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hpar with h | h <;> rw [h] at hm <;> push_cast at hm <;> rw [hm] <;> ring
  exact_mod_cast hresult

open Lean Elab Command in
run_cmd do
  for name in [``wrappedAxisLength_sum_exact, ``wrappedMinLength_sum_exact] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
