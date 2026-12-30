import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Explicit gate budget for the five stages of the dyadic Cauchy algorithm. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem dyadic_box_count_sum (D : ℕ) :
    (∑ j ∈ Finset.range D, 8 * 2 ^ j) + 8 = 8 * 2 ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ]
    ring

/-- The stage counts, including the initial charge scalings, are uniformly
    at most 27 times the product of the number of points and the order. -/
theorem multipole_dyadic_budget_le (D B p : ℕ) (hp : 1 ≤ p) (hLo : p ≤ B) (hHi : B ≤ 2 * p) :
    let leaves := 8 * 2 ^ D
    let k := leaves * B
    let parents := ∑ j ∈ Finset.range D, 8 * 2 ^ j
    let boxes := ∑ j ∈ Finset.range (D + 1), 8 * 2 ^ j
    k + 2 * k * p + 5 * leaves * B ^ 2 + 2 * parents * (p * (p + 1)) + 5 * boxes * p ^ 2 ≤ 27 * k * p := by
  dsimp only
  let leaves : ℕ := 8 * 2 ^ D
  let k := leaves * B
  let parents : ℕ := ∑ j ∈ Finset.range D, 8 * 2 ^ j
  let boxes : ℕ := ∑ j ∈ Finset.range (D + 1), 8 * 2 ^ j
  change k + 2 * k * p + 5 * leaves * B ^ 2 + 2 * parents * (p * (p + 1)) + 5 * boxes * p ^ 2 ≤ 27 * k * p
  have hPar : parents ≤ leaves := by
    have h : parents + 8 = leaves := dyadic_box_count_sum D
    omega
  have hBoxes : boxes ≤ 2 * leaves := by
    change (∑ j ∈ Finset.range (D + 1), 8 * 2 ^ j) ≤ 2 * leaves
    rw [Finset.sum_range_succ]
    change parents + leaves ≤ 2 * leaves
    omega
  have hPrepare : k ≤ k * p := by simpa using Nat.mul_le_mul_left k hp
  have hNear : 5 * leaves * B ^ 2 ≤ 10 * k * p := by
    calc
      _ = (5 * k) * B := by dsimp [k]; ring
      _ ≤ (5 * k) * (2 * p) := Nat.mul_le_mul_left _ hHi
      _ = _ := by ring
  have hp₂ : p * (p + 1) ≤ 2 * p ^ 2 := by
    calc
      _ ≤ p * (2 * p) := Nat.mul_le_mul_left p (by omega)
      _ = _ := by ring
  have hpB : leaves * p ^ 2 ≤ k * p := by
    calc
      _ = (leaves * p) * p := by ring
      _ ≤ (leaves * B) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left leaves hLo)
      _ = _ := rfl
  have hTrans : 2 * parents * (p * (p + 1)) ≤ 4 * k * p := by
    calc
      _ ≤ 2 * leaves * (2 * p ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hPar) hp₂
      _ = 4 * (leaves * p ^ 2) := by ring
      _ ≤ 4 * (k * p) := Nat.mul_le_mul_left _ hpB
      _ = _ := by ring
  have hInteraction : 5 * boxes * p ^ 2 ≤ 10 * k * p := by
    calc
      _ ≤ 5 * (2 * leaves) * p ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBoxes)
      _ = 10 * (leaves * p ^ 2) := by ring
      _ ≤ 10 * (k * p) := Nat.mul_le_mul_left _ hpB
      _ = _ := by ring
  calc
    _ ≤ k * p + 2 * k * p + 10 * k * p + 4 * k * p + 10 * k * p :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hPrepare _) hNear) hTrans)
        hInteraction
    _ = _ := by ring

/-- If the hierarchy has fewer than eight leaf boxes, direct evaluation
    already has comparable complexity. -/
theorem multipole_direct_budget_le {k B p : ℕ} (hSmall : k < 8 * B) (hHi : B ≤ 2 * p) :
    k ^ 2 ≤ 16 * k * p := by
  have h : k ≤ 16 * p := by omega
  calc
    _ = k * k := by ring
    _ ≤ k * (16 * p) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
