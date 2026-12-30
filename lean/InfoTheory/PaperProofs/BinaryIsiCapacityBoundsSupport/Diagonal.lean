import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Scalar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Binary ISI bounds. The spectral inequality below takes the eigenvalues and
test matrix in the eigenbasis as data. It does not assume a diagonal test. -/

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- Cross-multiplied Padé–Cauchy–Schwarz bound in an eigenbasis of the signal
matrix. The row energies include every off-diagonal entry. The inequality
also covers a zero test matrix and zero eigenvalues. -/
theorem pade_spectral {ι : Type*} [Fintype ι] (e : ι → ℝ) (W : ι → ι → ℝ)
    (he : ∀ i, 0 ≤ e i) :
    (∑ i, W i i * e i) ^ 2 ≤
      (∑ i, 2 * (e i - Real.log (1 + e i))) *
      ∑ i, (1 + 2 / 3 * e i) * ∑ j, W i j ^ 2 := by
  have hg (i : ι) : 0 ≤ e i - Real.log (1 + e i) := by
    have hi := he i
    exact le_trans (by positivity) (pade_log_gap hi)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (by norm_num) (hg i))
    (fun i _ => mul_nonneg (by have := he i; positivity)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)) ?_
  intro i _
  have hi := he i
  have hp : 0 < 2 * (1 + 2 / 3 * e i) := by positivity
  have h := (div_le_iff₀ hp).mp (pade_log_gap hi)
  have hw : W i i ^ 2 ≤ ∑ j, W i j ^ 2 :=
    Finset.single_le_sum (f := fun j => W i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [mul_pow]
  exact (mul_le_mul hw h (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)).trans
    (le_of_eq (by ring))

/-- The trace pairing with a diagonal signal uses only the diagonal entries of the test. -/
theorem isi_trace_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (W : Matrix ι ι ℝ) :
    (W * Matrix.diagonal e).trace = ∑ i, W i i * e i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]

/-- A symmetric test contributes its full row energy to the weighted trace. -/
theorem isi_trace_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (W : Matrix ι ι ℝ) (hW : W.IsSymm) :
    (W ^ 2 * (1 + (2 / 3 : ℝ) • Matrix.diagonal e)).trace =
      ∑ i, (1 + 2 / 3 * e i) * ∑ j, W i j ^ 2 := by
  have hrow (i : ι) : (W ^ 2) i i = ∑ j, W i j ^ 2 := by
    rw [pow_two, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW.apply i j, pow_two]
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrow, mul_comm]

theorem isi_energy_pos {ι : Type*} [Fintype ι] (e : ι → ℝ) (W : Matrix ι ι ℝ)
    (he : ∀ i, 0 ≤ e i) (hne : W ≠ 0) :
    0 < ∑ i, (1 + 2 / 3 * e i) * ∑ j, W i j ^ 2 := by
  have hentry : ∃ i j, W i j ≠ 0 := by
    by_contra! hall
    apply hne
    ext i j
    simpa only [Matrix.zero_apply] using hall i j
  have hweight (i : ι) : 0 < 1 + 2 / 3 * e i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num) (he i))
  obtain ⟨i, j, hij⟩ := hentry
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hweight k).le ?_) ?_
  · exact Finset.sum_nonneg fun l _ => sq_nonneg (W k l)
  · refine ⟨i, Finset.mem_univ i, mul_pos (hweight i) ?_⟩
    exact Finset.sum_pos' (fun l _ => sq_nonneg (W i l))
      ⟨j, Finset.mem_univ j, sq_pos_iff.mpr hij⟩

theorem isi_normalize {m T L J A B : ℝ} (hm : 0 < m) (hb : 0 < B)
    (hj : J ≤ L / (2 * m)) (hs : A ^ 2 ≤ 2 * (T - L) * B) :
    (A / m) ^ 2 / (4 * (B / m)) ≤ T / (2 * m) - J := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hb0 : B ≠ 0 := ne_of_gt hb
  have hd : 0 ≤ 4 * B * m := by positivity
  calc
    (A / m) ^ 2 / (4 * (B / m)) = A ^ 2 / (4 * B * m) := by
      field_simp [hm0, hb0] <;> ring
    _ ≤ (2 * (T - L) * B) / (4 * B * m) := div_le_div_of_nonneg_right hs hd
    _ = T / (2 * m) - L / (2 * m) := by
      field_simp [hm0, hb0] <;> ring
    _ ≤ T / (2 * m) - J := sub_le_sub_left hj _

/-- Normalized trace bound in an eigenbasis. The channel-specific upper bound
on the information rate is an explicit hypothesis. -/
theorem pade_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : ι → ℝ) (W : Matrix ι ι ℝ) (he : ∀ i, 0 ≤ e i)
    (hW : W.IsSymm) (hne : W ≠ 0) {J : ℝ}
    (hj : J ≤ (∑ i, Real.log (1 + e i)) / (2 * (Fintype.card ι : ℝ))) :
    ((W * Matrix.diagonal e).trace / (Fintype.card ι : ℝ)) ^ 2 /
      (4 * ((W ^ 2 * (1 + (2 / 3 : ℝ) • Matrix.diagonal e)).trace /
        (Fintype.card ι : ℝ))) ≤
      (Matrix.diagonal e).trace / (2 * (Fintype.card ι : ℝ)) - J := by
  rw [isi_trace_linear, isi_trace_energy e W hW, Matrix.trace_diagonal]
  apply isi_normalize (by positivity) (isi_energy_pos e W he hne) hj
  rw [← Finset.sum_sub_distrib, Finset.mul_sum _ _ (2 : ℝ)]
  exact pade_spectral e W he

open Lean Elab Command in
run_cmd do
  for n in [``pade_log_gap, ``log_le_cubic, ``quartic_kl, ``pade_spectral,
      ``isi_trace_linear, ``isi_trace_energy, ``isi_energy_pos, ``isi_normalize, ``pade_diagonal] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
