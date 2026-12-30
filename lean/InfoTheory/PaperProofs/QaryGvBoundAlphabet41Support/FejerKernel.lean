import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.ZetaLimits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators ComplexConjugate

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

private theorem unitCross (z : ℂ) (hz : Complex.normSq z = 1) (n : ℕ) :
    ((z ^ n) * conj (∑ j ∈ range n, z ^ j)).re = ∑ j ∈ range n, (z ^ (j + 1)).re := by
  rw [map_sum, mul_sum]
  change Complex.reCLM (∑ j ∈ range n, z ^ n * conj (z ^ j)) = _
  rw [map_sum]
  simp_rw [map_pow]
  calc
    _ = ∑ j ∈ range n, (z ^ (n - j)).re := by
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := (Finset.mem_range.mp hj).le
      have he : z * conj z = 1 := by simpa [hz] using Complex.mul_conj z
      have hsplit : z ^ n = z ^ (n - j) * z ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj']
      rw [hsplit, mul_assoc, ← mul_pow, he, one_pow, mul_one]
      rfl
    _ = _ := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have h := mem_range.mp hj
      congr 2
      omega

/-- The unnormalized nonnegative Fejér kernel for a point of the unit circle. -/
theorem fejerKernelIdentity (z : ℂ) (hz : Complex.normSq z = 1) (r : ℕ) :
    Complex.normSq (∑ j ∈ range (r + 1), z ^ j) =
      (r + 1 : ℝ) + 2 * ∑ j ∈ range r, ((r : ℝ) - j) * (z ^ (j + 1)).re := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, add_comm, Complex.normSq_add, map_pow, hz, one_pow,
      ih, unitCross z hz]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [sum_range_succ (f := fun j => ((r : ℝ) + 1 - j) * (z ^ (j + 1)).re)]
    rw [sum_range_succ (f := fun j => (z ^ (j + 1)).re)]
    have he :
        ∑ j ∈ range r, ((r : ℝ) + 1 - j) * (z ^ (j + 1)).re =
          (∑ j ∈ range r, ((r : ℝ) - j) * (z ^ (j + 1)).re) +
            ∑ j ∈ range r, (z ^ (j + 1)).re := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [he]
    ring

/-- Sum the Fejér kernel over the reciprocal roots after normalizing their
moduli. The trace and root-modulus input is the curve Riemann hypothesis. -/
theorem fejerBoundOfTrace {Q n : ℝ} (hQ : 1 < Q) (hn : 0 < n) {g : ℕ}
    (u : Fin (2 * g) → ℂ) (hu : ∀ i, Complex.normSq (u i) = 1)
    (c : ℕ → ℝ)
    (htrace : ∀ j, c j = -(Real.sqrt Q ^ (j + 1)) * (∑ i, (u i ^ (j + 1)).re) / n)
    (r : ℕ) :
    ∑ j ∈ range r, fejerWeight (1 / Real.sqrt Q) r j * c j ≤ (g : ℝ) / n := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.2 (by linarith)
  have hr : 0 < (r + 1 : ℝ) := by positivity
  have hkernel (i : Fin (2*g)) :
      0 ≤ (r + 1 : ℝ) + 2 * ∑ j ∈ range r, ((r : ℝ) - j) * (u i ^ (j + 1)).re := by
    rw [← fejerKernelIdentity (u i) (hu i)]
    exact Complex.normSq_nonneg _
  have htotal := Finset.sum_nonneg (fun i (_ : i ∈ univ) => hkernel i)
  rw [sum_add_distrib, ← mul_sum, sum_comm] at htotal
  simp_rw [← mul_sum] at htotal
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at htotal
  have hterm (j : ℕ) (hj : j ∈ range r) :
      fejerWeight (1 / Real.sqrt Q) r j * c j =
        -(((r : ℝ) - j) * (∑ i, (u i ^ (j + 1)).re)) / ((r + 1) * n) := by
    have hj' : (j : ℝ) < r := by exact_mod_cast mem_range.mp hj
    have hfrac : (j + 1 : ℝ) / (r + 1 : ℝ) ≤ 1 :=
      (div_le_one hr).mpr (by linarith)
    rw [fejerWeight, max_eq_right (sub_nonneg.mpr hfrac), htrace, div_pow, one_pow]
    field_simp
    <;> ring
  have he : ∑ j ∈ range r, fejerWeight (1 / Real.sqrt Q) r j * c j =
      -(∑ j ∈ range r, ((r : ℝ) - j) * ∑ i, (u i ^ (j + 1)).re) / ((r + 1) * n) := by
    rw [sum_congr rfl hterm]
    simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib]
  rw [he, div_le_iff₀ (mul_pos hr hn),
    show (g : ℝ) / n * ((r + 1 : ℝ) * n) = (g : ℝ) * (r + 1) by field_simp]
  linarith only [htotal]

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
