import Mathlib

/-! Dyadic weights `w_j = min(j/A, A/j)^{1/4}` used in Lemma 1, and their uniform summability
along powers of two. -/

open Real

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The weight `w(x) = min(x/A, A/x)^{1/4}`. -/
def dyadW (A x : ℝ) : ℝ := (min (x / A) (A / x)) ^ (1 / 4 : ℝ)

/-- `r = 2^{-1/4}`. -/
def rq : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))

theorem rq_pos : 0 < rq := rpow_pos_of_pos two_pos _

theorem rq_pow_four : rq ^ 4 = 1 / 2 := by
  unfold rq
  rw [← rpow_natCast, ← rpow_mul two_pos.le]
  rw [show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  norm_num

theorem rq_lt_one : rq < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem rq_le : rq ≤ 0.840897 := by
  have h4 : rq ^ 4 ≤ (0.840897 : ℝ) ^ 4 := by rw [rq_pow_four]; norm_num
  exact (pow_le_pow_iff_left₀ rq_pos.le (by norm_num) (by norm_num)).1 h4

theorem rq_inv : rq⁻¹ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
  unfold rq
  rw [rpow_neg two_pos.le, inv_inv]

theorem half_rpow_quarter : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) = rq := by
  unfold rq
  rw [one_div, inv_rpow (by norm_num), rpow_neg (by norm_num)]

/-- A nonnegative number below `2^{-k}` has fourth root below `r^k`. -/
theorem qrt_le_rq_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (h : x ≤ (1 / 2 : ℝ) ^ k) :
    x ^ (1 / 4 : ℝ) ≤ rq ^ k := by
  have e : (1 / 2 : ℝ) ^ k = (rq ^ k) ^ (4 : ℕ) := by
    rw [← pow_mul, mul_comm, pow_mul, rq_pow_four]
  rw [e] at h
  calc x ^ (1 / 4 : ℝ) ≤ ((rq ^ k) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        rpow_le_rpow hx h (by norm_num)
    _ = rq ^ k := by
        rw [← rpow_natCast ((rq ^ k)), ← rpow_mul (pow_nonneg rq_pos.le k)]
        norm_num

theorem dyadW_pos {A x : ℝ} (hA : 0 < A) (hx : 0 < x) : 0 < dyadW A x :=
  rpow_pos_of_pos (lt_min (div_pos hx hA) (div_pos hA hx)) _

theorem dyadW_le_one {A x : ℝ} (hA : 0 < A) (hx : 0 < x) : dyadW A x ≤ 1 := by
  unfold dyadW
  apply rpow_le_one (lt_min (div_pos hx hA) (div_pos hA hx)).le _ (by norm_num)
  by_cases h : x / A ≤ 1
  · exact (min_le_left _ _).trans h
  · push_neg at h
    refine (min_le_right _ _).trans ?_
    rw [div_le_one hx]
    rw [one_lt_div hA] at h
    exact h.le

theorem dyadW_le_left {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    dyadW A x ≤ (x / A) ^ (1 / 4 : ℝ) :=
  rpow_le_rpow (lt_min (div_pos hx hA) (div_pos hA hx)).le (min_le_left _ _) (by norm_num)

theorem dyadW_le_right {A x : ℝ} (hA : 0 < A) (hx : 0 < x) :
    dyadW A x ≤ (A / x) ^ (1 / 4 : ℝ) :=
  rpow_le_rpow (lt_min (div_pos hx hA) (div_pos hA hx)).le (min_le_right _ _) (by norm_num)

/-- Doubling the argument at most costs a factor `2^{-1/4}`. -/
theorem dyadW_doubling {A j L : ℝ} (hA : 0 < A) (hj : 0 < j) (hjL : j ≤ L) (hL : L < 2 * j) :
    rq * dyadW A j ≤ dyadW A L := by
  have hL0 : 0 < L := hj.trans_le hjL
  have hm0 : 0 ≤ min (j / A) (A / j) := (lt_min (div_pos hj hA) (div_pos hA hj)).le
  have key : (1 / 2 : ℝ) * min (j / A) (A / j) ≤ min (L / A) (A / L) := by
    refine le_min ?_ ?_
    · calc (1 / 2 : ℝ) * min (j / A) (A / j) ≤ min (j / A) (A / j) := by linarith
        _ ≤ j / A := min_le_left _ _
        _ ≤ L / A := div_le_div_of_nonneg_right hjL hA.le
    · calc (1 / 2 : ℝ) * min (j / A) (A / j) ≤ (1 / 2) * (A / j) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ = A / (2 * j) := by field_simp
        _ ≤ A / L := div_le_div_of_nonneg_left hA.le hL0 hL.le
  unfold dyadW
  rw [← half_rpow_quarter, ← mul_rpow (by norm_num) hm0]
  exact rpow_le_rpow (mul_nonneg (by norm_num) hm0) key (by norm_num)

theorem geom_le (n : ℕ) : ∑ i ∈ Finset.range n, rq ^ i ≤ 1 / (1 - rq) := by
  have h1 : rq - 1 ≠ 0 := sub_ne_zero.2 rq_lt_one.ne
  rw [geom_sum_eq rq_lt_one.ne]
  have : (rq ^ n - 1) / (rq - 1) = (1 - rq ^ n) / (1 - rq) := by
    rw [← neg_sub, ← neg_sub 1 rq, neg_div_neg_eq]
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg rq_pos.le n])
    (by linarith [rq_lt_one])

/-- Pointwise geometric domination of the dyadic weights. -/
theorem dyadW_pow_two_le {A : ℝ} (hA : 0 < A) (m : ℤ) (hm1 : (2 : ℝ) ^ m ≤ A)
    (hm2 : A < (2 : ℝ) ^ (m + 1)) (s : ℕ) :
    dyadW A (2 ^ s) ≤ if s < (m + 1).toNat then rq ^ ((m + 1).toNat - 1 - s)
      else rq ^ (s - (m + 1).toNat) := by
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  split_ifs with hs
  · -- `s ≤ m`
    set n0 := (m + 1).toNat with hn0
    have hn0' : (n0 : ℤ) = m + 1 := by
      rw [hn0, Int.toNat_of_nonneg]; omega
    set k := n0 - 1 - s with hk
    have hmk : m = (s : ℤ) + (k : ℤ) := by omega
    refine (dyadW_le_left hA h2s).trans (qrt_le_rq_pow (div_pos h2s hA).le k ?_)
    have h2m : (2 : ℝ) ^ m = 2 ^ s * 2 ^ k := by
      rw [hmk, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
    calc (2 : ℝ) ^ s / A ≤ 2 ^ s / 2 ^ m :=
          div_le_div_of_nonneg_left h2s.le (by positivity) hm1
      _ = (1 / 2) ^ k := by rw [h2m]; field_simp; rw [← mul_pow]; norm_num
  · push_neg at hs
    set n0 := (m + 1).toNat with hn0
    have hle : m + 1 ≤ (n0 : ℤ) := Int.self_le_toNat _
    set k := s - n0 with hk
    have hsk : s = n0 + k := by omega
    refine (dyadW_le_right hA h2s).trans (qrt_le_rq_pow (div_pos hA h2s).le k ?_)
    have hA' : A ≤ 2 ^ n0 := by
      refine hm2.le.trans ?_
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hle
    calc A / 2 ^ s ≤ 2 ^ n0 / 2 ^ s := div_le_div_of_nonneg_right hA' h2s.le
      _ = (1 / 2) ^ k := by rw [hsk, pow_add]; field_simp; rw [← mul_pow]; norm_num

/-- **Uniform dyadic summability:** `∑_{s < N} w_{2^s} ≤ 2/(1 - 2^{-1/4})` for every `A > 0`. -/
theorem dyadW_sum_le {A : ℝ} (hA : 0 < A) (N : ℕ) :
    ∑ s ∈ Finset.range N, dyadW A (2 ^ s) ≤ 2 / (1 - rq) := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow hA (by norm_num : (1 : ℝ) < 2)
  set n0 := (m + 1).toNat
  have hb := dyadW_pow_two_le hA m hm1 hm2
  set g : ℕ → ℝ := fun s => if s < n0 then rq ^ (n0 - 1 - s) else 0
  set h : ℕ → ℝ := fun s => if s < n0 then 0 else rq ^ (s - n0)
  have hgh : ∀ s, dyadW A (2 ^ s) ≤ g s + h s := by
    intro s
    refine (hb s).trans_eq ?_
    simp only [g, h]
    split_ifs <;> simp [n0]
  have hg0 : ∀ s, 0 ≤ g s := fun s => by simp only [g]; split_ifs <;> first | exact pow_nonneg rq_pos.le _ | exact le_rfl
  have hh0 : ∀ s, 0 ≤ h s := fun s => by simp only [h]; split_ifs <;> first | exact pow_nonneg rq_pos.le _ | exact le_rfl
  have hG : ∑ s ∈ Finset.range N, g s ≤ 1 / (1 - rq) := by
    calc ∑ s ∈ Finset.range N, g s ≤ ∑ s ∈ Finset.range (N + n0), g s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun s _ _ => hg0 s)
      _ = ∑ s ∈ Finset.range n0, g s := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : n0 ≤ N + n0)]
          rw [Finset.sum_eq_zero (s := Finset.Ico n0 (N + n0)) (fun s hs => by
            simp only [g, Finset.mem_Ico] at hs ⊢; simp [show ¬ s < n0 by omega]), add_zero]
      _ = ∑ s ∈ Finset.range n0, rq ^ (n0 - 1 - s) :=
          Finset.sum_congr rfl fun s hs => by
            simp only [g, Finset.mem_range] at hs ⊢; simp [hs]
      _ = ∑ s ∈ Finset.range n0, rq ^ s := Finset.sum_range_reflect (fun s => rq ^ s) n0
      _ ≤ 1 / (1 - rq) := geom_le n0
  have hH : ∑ s ∈ Finset.range N, h s ≤ 1 / (1 - rq) := by
    calc ∑ s ∈ Finset.range N, h s ≤ ∑ s ∈ Finset.range (N + n0), h s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun s _ _ => hh0 s)
      _ = ∑ s ∈ Finset.Ico n0 (N + n0), h s := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : n0 ≤ N + n0)]
          rw [Finset.sum_eq_zero (s := Finset.range n0) (fun s hs => by
            simp only [h, Finset.mem_range] at hs ⊢; simp [hs]), zero_add]
      _ = ∑ k ∈ Finset.range N, h (n0 + k) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ = ∑ k ∈ Finset.range N, rq ^ k :=
          Finset.sum_congr rfl fun k _ => by
            simp only [h]; simp [show ¬ n0 + k < n0 by omega]
      _ ≤ 1 / (1 - rq) := geom_le N
  calc ∑ s ∈ Finset.range N, dyadW A (2 ^ s)
      ≤ ∑ s ∈ Finset.range N, (g s + h s) := Finset.sum_le_sum fun s _ => hgh s
    _ = ∑ s ∈ Finset.range N, g s + ∑ s ∈ Finset.range N, h s := Finset.sum_add_distrib
    _ ≤ 1 / (1 - rq) + 1 / (1 - rq) := add_le_add hG hH
    _ = 2 / (1 - rq) := by ring

/-- `764 · 2/(1 - 2^{-1/4}) ≤ 9604`. -/
theorem dyad_const_le : 764 * (2 / (1 - rq)) ≤ 9604 := by
  have h1 : (0.159103 : ℝ) ≤ 1 - rq := by linarith [rq_le]
  have h2 : 2 / (1 - rq) ≤ 2 / 0.159103 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have h3 : (764 : ℝ) * (2 / 0.159103) ≤ 9604 := by norm_num
  nlinarith

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
