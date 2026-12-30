import Mathlib

/-! # Sums of triangular weights over a square -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open Finset

/-- Distance between two indices, as a natural number. -/
def gap (k l : ℕ) : ℕ := (k - l) + (l - k)

lemma gap_comm (k l : ℕ) : gap k l = gap l k := by unfold gap; omega

/-- Full row sum of an even function truncated at lag `m`. -/
noncomputable def rowSum (f : ℕ → ℝ) (m : ℕ) : ℝ := f 0 + 2 * ∑ t ∈ range m, f (t + 1)

lemma sum_square (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, ∑ l ∈ range n, f (gap k l) = ∑ m ∈ range n, rowSum f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), f (gap k l)
        = ∑ k ∈ range n, ∑ l ∈ range n, f (gap k l) + ∑ k ∈ range n, f (gap k n)
          + (∑ l ∈ range n, f (gap n l) + f (gap n n)) := by
      rw [sum_range_succ]
      congr 1
      · rw [← sum_add_distrib]
        exact sum_congr rfl fun k _ => sum_range_succ _ _
      · exact sum_range_succ _ _
    have h2 : ∑ k ∈ range n, f (gap k n) = ∑ t ∈ range n, f (t + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      have := mem_range.1 hk
      congr 1; unfold gap; omega
    have h3 : ∑ l ∈ range n, f (gap n l) = ∑ t ∈ range n, f (t + 1) := by
      rw [← h2]; exact sum_congr rfl fun k _ => by rw [gap_comm]
    have h4 : gap n n = 0 := by unfold gap; omega
    rw [h1, h2, h3, h4, ih, sum_range_succ (fun m => rowSum f m)]
    unfold rowSum; ring

lemma rowSum_mono {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) : Monotone (rowSum f) := fun m n h => by
  unfold rowSum
  have : ∑ t ∈ range m, f (t + 1) ≤ ∑ t ∈ range n, f (t + 1) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => hf _
  linarith

lemma rowSum_eq {f : ℕ → ℝ} {L m : ℕ} (hf : ∀ t, L ≤ t → f t = 0) (h : L ≤ m + 1) (hL : 0 < L) :
    rowSum f m = 2 * ∑ t ∈ range L, f t - f 0 := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have h1 : ∑ t ∈ range m, f (t + 1) = ∑ t ∈ range L, f (t + 1) := by
    refine (sum_subset (range_subset_range.2 (by omega)) fun t _ ht => hf _ ?_).symm
    have := mt mem_range.2 ht; omega
  rw [rowSum, h1, sum_range_succ']; ring

/-- Upper bound for the double sum of a nonnegative function of the lag supported on `[0, L)`. -/
lemma sum_square_le {f : ℕ → ℝ} {L n : ℕ} (h0 : ∀ t, 0 ≤ f t) (hf : ∀ t, L ≤ t → f t = 0)
    (hL : 0 < L) : ∑ k ∈ range n, ∑ l ∈ range n, f (gap k l)
      ≤ n * (2 * ∑ t ∈ range L, f t - f 0) := by
  rw [sum_square]
  calc _ ≤ ∑ _m ∈ range n, (2 * ∑ t ∈ range L, f t - f 0) := sum_le_sum fun m _ => by
        rw [← rowSum_eq (m := m + L) hf (by omega) hL]
        exact rowSum_mono h0 (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Lower bound for the same double sum. -/
lemma le_sum_square {f : ℕ → ℝ} {L n : ℕ} (h0 : ∀ t, 0 ≤ f t) (hf : ∀ t, L ≤ t → f t = 0)
    (hL : 0 < L) (hn : L ≤ n) : ((n : ℝ) - L) * (2 * ∑ t ∈ range L, f t - f 0)
      ≤ ∑ k ∈ range n, ∑ l ∈ range n, f (gap k l) := by
  rw [sum_square]
  have hr : ∀ m, 0 ≤ rowSum f m := fun m => by
    unfold rowSum
    have := h0 0
    have : 0 ≤ ∑ t ∈ range m, f (t + 1) := sum_nonneg fun _ _ => h0 _
    linarith
  calc ((n : ℝ) - L) * (2 * ∑ t ∈ range L, f t - f 0)
      = ∑ _m ∈ Ico L n, (2 * ∑ t ∈ range L, f t - f 0) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn]
    _ = ∑ m ∈ Ico L n, rowSum f m := sum_congr rfl fun m hm => by
        rw [rowSum_eq hf (by have := (mem_Ico.1 hm).1; omega) hL]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun m hm => mem_range.2 (mem_Ico.1 hm).2) fun m _ _ => hr m

/-- The triangular weight `(1 - t / L)_+`. -/
noncomputable def tri (L t : ℕ) : ℝ := if t < L then 1 - (t : ℝ) / L else 0

lemma tri_nonneg (L t : ℕ) : 0 ≤ tri L t := by
  unfold tri; split_ifs with h
  · have h1 : (t : ℝ) ≤ L := by exact_mod_cast h.le
    have h2 : (t : ℝ) / L ≤ 1 := div_le_one_of_le₀ h1 (Nat.cast_nonneg _)
    linarith
  · exact le_rfl

lemma tri_le_one (L t : ℕ) : tri L t ≤ 1 := by
  unfold tri; split_ifs
  · have : 0 ≤ (t : ℝ) / L := by positivity
    linarith
  · exact zero_le_one

lemma tri_zero {L : ℕ} (hL : 0 < L) : tri L 0 = 1 := by simp [tri, hL]

lemma tri_of_le {L t : ℕ} (h : L ≤ t) : tri L t = 0 := by simp [tri, not_lt.2 h]

lemma sum_id (L : ℕ) : ∑ t ∈ range L, (t : ℝ) = L * (L - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_sq (L : ℕ) : ∑ t ∈ range L, (t : ℝ) ^ 2 = L * (L - 1) * (2 * L - 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, ih]; push_cast; ring

variable {L : ℕ}

lemma sum_tri (hL : 0 < L) : 2 * ∑ t ∈ range L, tri L t - tri L 0 = L := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∑ t ∈ range L, tri L t = ∑ t ∈ range L, (1 - (t : ℝ) / L) :=
    sum_congr rfl fun t ht => by rw [tri, if_pos (mem_range.1 ht)]
  rw [h1, sum_sub_distrib, ← sum_div, sum_id, tri_zero hL]
  simp; field_simp; ring

lemma sum_tri_sq (hL : 0 < L) :
    2 * ∑ t ∈ range L, tri L t ^ 2 - tri L 0 ^ 2 = (2 * L ^ 2 + 1) / (3 * L) := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∑ t ∈ range L, tri L t ^ 2
      = ∑ t ∈ range L, (1 - 2 / L * (t : ℝ) + 1 / L ^ 2 * (t : ℝ) ^ 2) :=
    sum_congr rfl fun t ht => by rw [tri, if_pos (mem_range.1 ht)]; field_simp; ring
  rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_id, sum_sq, tri_zero hL]
  simp; field_simp; ring

lemma sum_tri_mul (hL : 0 < L) :
    2 * ∑ t ∈ range L, tri L t * t - tri L 0 * (0 : ℕ) = ((L : ℝ) ^ 2 - 1) / 3 := by
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∑ t ∈ range L, tri L t * t = ∑ t ∈ range L, ((t : ℝ) - 1 / L * (t : ℝ) ^ 2) :=
    sum_congr rfl fun t ht => by rw [tri, if_pos (mem_range.1 ht)]; field_simp
  rw [h1, sum_sub_distrib, ← mul_sum, sum_id, sum_sq]
  simp; field_simp; ring

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
