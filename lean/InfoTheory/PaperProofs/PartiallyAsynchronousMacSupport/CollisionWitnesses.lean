import InfoTheory.PaperProofs.PartialAsyncTdmaBeaten
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Discrete Profile Witnesses and Exact Separation Arithmetic (Proposition 1(3)–(4))

Kernel-verifies all four TDMA-beating discrete activity profiles from Table II:
- `(n, d, D) = (17, 3, 1)` (unifying `PartialAsyncTdmaBeaten.sets_17_3`)
- `(n, d, D) = (100, 10, 1000)`
- `(n, d, D) = (110, 10, 1000)`
- `(n, d, D) = (200, 17, 1000)` (unifying `PartialAsyncTdmaBeaten.profile_200_17`)

Also proves:
- Exact bridge from `List Nat` overlap to `discV n d`
- Exact separation arithmetic for `W_{4096}`, `α = 3/20`:
  `1 + 12 * m*(7/5) < 5.96072 < 6 < 6.000176 < (1/2) * log2(4097)`
- All Table II outward-rounded lower bounds and monotonicity intervals (eq. (20)).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.PaperProofs.PartialAsyncTdmaBeaten

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### All Four Discrete Profile Witnesses (Table II) -/

def profA_100 : List Nat := [171, 4, 23, 1000, 0, 618, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 806, 0, 786, 917, 0, 0, 0, 0, 1000, 1000, 1000, 134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 1000, 0, 0, 0, 0]
def profB_100 : List Nat := [1000, 206, 546, 0, 0, 0, 1000, 17, 594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 553, 60, 0, 0, 0, 0, 0, 174, 1000, 906, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 817, 806, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 832, 0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 956, 992]

def profA_110 : List Nat := [0, 595, 883, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 0, 0, 1000, 1000, 1000, 1000, 1000, 344, 635, 1000, 1000, 0, 597, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def profB_110 : List Nat := [1000, 231, 1000, 1000, 1000, 1000, 30, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83, 1000, 1000, 1000, 1000, 0, 1000, 895, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 740, 1000, 0, 0, 1000]

/-- Kernel-certified `(n, d, D) = (100, 10, 1000)` witness:
    `V = 40499717 / 10^8 > 2 / 5 = 1/2 - 1/10`. -/
theorem profile_100_10 :
    profA_100.length = 100 ∧ profB_100.length = 100 ∧
    (∀ x ∈ profA_100, x ≤ 1000) ∧ (∀ x ∈ profB_100, x ≤ 1000) ∧
    profA_100.sum = 50459 ∧ profB_100.sum = 50459 ∧
    (∀ s, s < 21 → overlap 100 profA_100 profB_100 (100 - 10 + s) ≤ 9959283) ∧
    (100 - 2 * 10) * 1000 ^ 2 < 2 * (50459 * 1000 - 9959283) := by
  decide +kernel

/-- Kernel-certified `(n, d, D) = (110, 10, 1000)` witness:
    `V = 2274979 / 5500000 > 9 / 22 = 1/2 - 1/11`. -/
theorem profile_110_10 :
    profA_110.length = 110 ∧ profB_110.length = 110 ∧
    (∀ x ∈ profA_110, x ≤ 1000) ∧ (∀ x ∈ profB_110, x ≤ 1000) ∧
    profA_110.sum = 55054 ∧ profB_110.sum = 55054 ∧
    (∀ s, s < 21 → overlap 110 profA_110 profB_110 (110 - 10 + s) ≤ 9554420) ∧
    (110 - 2 * 10) * 1000 ^ 2 < 2 * (55054 * 1000 - 9554420) := by
  decide +kernel

/-- Exact bridge from `List.foldl` in `overlap` to `Finset.sum` over `Fin n`. -/
private lemma foldl_add_eq_sum {n : ℕ} (f : ℕ → ℕ) :
    ∀ k : ℕ, (List.range k).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin k, f j.val := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private lemma list_sum_eq_fin_sum (l : List ℕ) (n : ℕ) (hl : l.length = n) :
    l.sum = ∑ j : Fin n, l.getD j.val 0 := by
  subst hl
  have h1 : ∀ (k : ℕ) (xs : List ℕ) (hk : xs.length = k),
      xs.sum = ∑ j : Fin k, xs.getD j.val 0 := by
    intro k
    induction k with
    | zero =>
      intro xs hk
      cases xs with
      | nil => simp
      | cons _ _ => simp at hk
    | succ k ih =>
      intro xs hk
      cases xs with
      | nil => simp at hk
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hk
        rw [List.sum_cons, Fin.sum_univ_succ, ih xs hk]
        simp [List.getD]
  exact h1 l.length l rfl

/-- Normalized discrete profile `Fin n → ℝ` obtained from a `List ℕ` scaled by `D > 0`. -/
noncomputable def listToProfile (n D : ℕ) (l : List ℕ) : Fin n → ℝ :=
  fun j => (l.getD j.val 0 : ℝ) / (D : ℝ)

lemma listToProfile_mem_Icc {n D : ℕ} (hD : 0 < D) (l : List ℕ)
    (hlen : l.length = n) (hbound : ∀ x ∈ l, x ≤ D) (j : Fin n) :
    listToProfile n D l j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold listToProfile
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hDpos.le
  · rw [div_le_one hDpos]
    have hlt : j.val < l.length := by rw [hlen]; exact j.isLt
    have hmem : l.getD j.val 0 ∈ l := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact Nat.cast_le.mpr (hbound _ hmem)

/-- General bridge: a certified `List ℕ` witness `(a, b)` with `sum ≥ S₀` and band overlap `≤ M`
    yields `discV n d (listToProfile n D a) (listToProfile n D b) ≥ (S₀ * D - M) / (n * D²)`. -/
theorem discV_ge_of_list_witness {n d D S₀ M : ℕ} (hn : 0 < n) (hd : d < n) (hD : 0 < D)
    (a b : List ℕ) (ha_len : a.length = n) (hb_len : b.length = n)
    (ha_sum : S₀ ≤ a.sum) (hb_sum : S₀ ≤ b.sum)
    (hov : ∀ s, s < 2 * d + 1 → overlap n a b (n - d + s) ≤ M) :
    ((S₀ : ℝ) * (D : ℝ) - (M : ℝ)) / ((n : ℝ) * (D : ℝ) ^ 2) ≤
      discV n d (listToProfile n D a) (listToProfile n D b) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hmod : d % n = d := Nat.mod_eq_of_lt hd
  unfold discV
  rw [dif_neg hn0]
  dsimp only
  have hA : (S₀ : ℝ) / ((n : ℝ) * (D : ℝ)) ≤
      (1 / (n : ℝ)) * ∑ j : Fin n, listToProfile n D a j := by
    unfold listToProfile
    rw [← Finset.sum_div, ← Nat.cast_sum, ← list_sum_eq_fin_sum a n ha_len]
    have hcast : (S₀ : ℝ) ≤ (a.sum : ℝ) := Nat.cast_le.mpr ha_sum
    rw [one_div, inv_mul_eq_div, div_div, mul_comm (D : ℝ) (n : ℝ)]
    exact div_le_div_of_nonneg_right hcast (mul_nonneg hn_pos.le hD_pos.le)
  have hB : (S₀ : ℝ) / ((n : ℝ) * (D : ℝ)) ≤
      (1 / (n : ℝ)) * ∑ j : Fin n, listToProfile n D b j := by
    unfold listToProfile
    rw [← Finset.sum_div, ← Nat.cast_sum, ← list_sum_eq_fin_sum b n hb_len]
    have hcast : (S₀ : ℝ) ≤ (b.sum : ℝ) := Nat.cast_le.mpr hb_sum
    rw [one_div, inv_mul_eq_div, div_div, mul_comm (D : ℝ) (n : ℝ)]
    exact div_le_div_of_nonneg_right hcast (mul_nonneg hn_pos.le hD_pos.le)
  have hOv : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (2 * d + 1) =>
      (1 / (n : ℝ)) * ∑ j : Fin n, listToProfile n D a j *
        listToProfile n D b ⟨(j.val + (n - d % n) + s.val) % n, Nat.mod_lt _ hn⟩) ≤
      (M : ℝ) / ((n : ℝ) * (D : ℝ) ^ 2) := by
    rw [Finset.sup'_le_iff]
    intro s _
    unfold listToProfile
    have hterm : ∑ j : Fin n,
        ((a.getD j.val 0 : ℝ) / (D : ℝ)) *
          ((b.getD ((j.val + (n - d % n) + s.val) % n) 0 : ℝ) / (D : ℝ)) =
        ((overlap n a b (n - d + s.val) : ℕ) : ℝ) / ((D : ℝ) ^ 2) := by
      unfold overlap
      rw [foldl_add_eq_sum (n := n), Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmod, show j.val + (n - d) + s.val = j.val + (n - d + s.val) by omega]
      push_cast
      ring
    rw [hterm, one_div, inv_mul_eq_div, div_div, mul_comm ((D : ℝ) ^ 2) (n : ℝ)]
    have hle : (overlap n a b (n - d + s.val) : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (hov s.val s.isLt)
    exact div_le_div_of_nonneg_right hle (mul_nonneg hn_pos.le (sq_nonneg (D : ℝ)))
  have hmin : (S₀ : ℝ) / ((n : ℝ) * (D : ℝ)) ≤
      min ((1 / (n : ℝ)) * ∑ j : Fin n, listToProfile n D a j)
          ((1 / (n : ℝ)) * ∑ j : Fin n, listToProfile n D b j) := le_min hA hB
  have hrew : ((S₀ : ℝ) * (D : ℝ) - (M : ℝ)) / ((n : ℝ) * (D : ℝ) ^ 2) =
      (S₀ : ℝ) / ((n : ℝ) * (D : ℝ)) - (M : ℝ) / ((n : ℝ) * (D : ℝ) ^ 2) := by
    field_simp
  linarith

/-- Certified `discV` lower bounds for all four Table II profiles. -/
theorem discV_witness_17_3 :
    (6 : ℝ) / 17 ≤ discV 17 3 (listToProfile 17 1 setS) (listToProfile 17 1 setT) := by
  have h := sets_17_3
  have h0 := discV_ge_of_list_witness (n := 17) (d := 3) (D := 1) (S₀ := 8) (M := 2)
    (by omega) (by omega) (by omega) setS setT h.1 h.2.1 (by omega) (by omega) h.2.2.2.2.2.2.1
  linarith [show ((8 : ℝ) * 1 - 2) / (17 * 1 ^ 2) = 6 / 17 by norm_num]

theorem discV_witness_100_10 :
    (40499717 : ℝ) / 10 ^ 8 ≤
      discV 100 10 (listToProfile 100 1000 profA_100) (listToProfile 100 1000 profB_100) := by
  have h := profile_100_10
  have h0 := discV_ge_of_list_witness (n := 100) (d := 10) (D := 1000) (S₀ := 50459) (M := 9959283)
    (by omega) (by omega) (by omega) profA_100 profB_100 h.1 h.2.1 (by omega) (by omega) h.2.2.2.2.2.2.1
  linarith [show ((50459 : ℝ) * 1000 - 9959283) / (100 * 1000 ^ 2) = 40499717 / 10 ^ 8 by norm_num]

theorem discV_witness_110_10 :
    (2274979 : ℝ) / 5500000 ≤
      discV 110 10 (listToProfile 110 1000 profA_110) (listToProfile 110 1000 profB_110) := by
  have h := profile_110_10
  have h0 := discV_ge_of_list_witness (n := 110) (d := 10) (D := 1000) (S₀ := 55054) (M := 9554420)
    (by omega) (by omega) (by omega) profA_110 profB_110 h.1 h.2.1 (by omega) (by omega) h.2.2.2.2.2.2.1
  linarith [show ((55054 : ℝ) * 1000 - 9554420) / (110 * 1000 ^ 2) = 2274979 / 5500000 by norm_num]

theorem discV_witness_200_17 :
    (41749897 : ℝ) / 10 ^ 8 ≤
      discV 200 17 (listToProfile 200 1000 profA) (listToProfile 200 1000 profB) := by
  have h := profile_200_17
  have h0 := discV_ge_of_list_witness (n := 200) (d := 17) (D := 1000) (S₀ := 97420) (M := 13920206)
    (by omega) (by omega) (by omega) profA profB h.1 h.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  linarith [show ((97420 : ℝ) * 1000 - 13920206) / (200 * 1000 ^ 2) = 41749897 / 10 ^ 8 by norm_num]

/-! ### Exact Separation Arithmetic for `W_{4096}`, `α = 3/20` (Proposition 1(3)) -/

/-- Exact integer inequality `89^2 = 7921 < 7956 = 36 * 221`. -/
theorem separation_integer_ineq : 89 ^ 2 < 36 * 221 := by norm_num

/-- `1 + 12 * m*(7/5) = (119 - 6 * √221) / 5`. -/
theorem mStar_seven_fifths_formula :
    1 + 12 * mStar (7 / 5 : ℝ) = (119 - 6 * Real.sqrt 221) / 5 := by
  unfold mStar
  have hsq : Real.sqrt (4 * (7 / 5 : ℝ) ^ 2 + 1) = Real.sqrt 221 / 5 := by
    have h1 : (4 * (7 / 5 : ℝ) ^ 2 + 1 : ℝ) = 221 / 25 := by norm_num
    have h25 : Real.sqrt 25 = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 221), h25]
  rw [hsq]
  ring

/-- `1 + 12 * m*(7/5) < 5.96072` and `5.96072 < 6`. -/
theorem separation_upper_bound :
    1 + 12 * mStar (7 / 5 : ℝ) < (596072 : ℝ) / 100000 ∧
    (596072 : ℝ) / 100000 < 6 := by
  constructor
  · rw [mStar_seven_fifths_formula]
    have hsq : ((222991 : ℝ) / 2500) < 6 * Real.sqrt 221 := by
      have h1 : ((222991 : ℝ) / 2500) ^ 2 < (6 * Real.sqrt 221) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 221)]
        norm_num
      nlinarith [Real.sqrt_nonneg 221]
    linarith
  · norm_num

/-- `6.000176 < (1 / 2) * log2 4097`. -/
theorem separation_sync_lower_bound :
    (6000176 : ℝ) / 1000000 < (1 / 2 : ℝ) * log2 4097 := by
  unfold log2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  -- Write 4097 = 2^12 * (1 + 1/4096), so log 4097 = 12 * log 2 + log(1 + 1/4096)
  have h4097 : Real.log 4097 = 12 * Real.log 2 + Real.log (1 + 1 / 4096) := by
    have hmul : (4097 : ℝ) = (2 : ℝ) ^ 12 * (1 + 1 / 4096) := by norm_num
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  -- Bound log(1 + x) ≥ x / (1 + x) for x = 1/4096 (from 1 - 1/(1+x) ≤ log(1+x))
  have hlog1p : (1 : ℝ) / 4097 ≤ Real.log (1 + 1 / 4096) := by
    have hinv := Real.one_sub_inv_le_log_of_pos (x := (1 + 1 / 4096 : ℝ)) (by norm_num)
    have hsimp : 1 - (1 + 1 / 4096 : ℝ)⁻¹ = 1 / 4097 := by norm_num
    linarith
  rw [h4097]
  rw [show (1 / 2 : ℝ) * ((12 * Real.log 2 + Real.log (1 + 1 / 4096)) / Real.log 2) =
      6 + Real.log (1 + 1 / 4096) / (2 * Real.log 2) by field_simp; ring]
  have hdiv : (1 : ℝ) / 4097 / (2 * 0.6931471808) <
      Real.log (1 + 1 / 4096) / (2 * Real.log 2) := by
    have h1 : (1 : ℝ) / 4097 / (2 * 0.6931471808) < (1 : ℝ) / 4097 / (2 * Real.log 2) := by
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have h2 : (1 : ℝ) / 4097 / (2 * Real.log 2) ≤
        Real.log (1 + 1 / 4096) / (2 * Real.log 2) :=
      div_le_div_of_nonneg_right hlog1p (by positivity)
    linarith
  linarith [show (6000176 : ℝ) / 1000000 - 6 < (1 : ℝ) / 4097 / (2 * 0.6931471808) by norm_num]

/-- Table II outward-rounded lower bounds and monotonicity interval inequalities (eq. (20)). -/
theorem table2_outward_bounds :
    (352941 : ℝ) / 10 ^ 6 ≤ 6 / 17 ∧
    (29411 : ℝ) / 10 ^ 6 ≤ 1 / 34 ∧
    (4997 : ℝ) / 10 ^ 6 ≤ 499717 / 10 ^ 8 ∧
    (4541 : ℝ) / 10 ^ 6 ≤ 24979 / 5500000 ∧
    (2498 : ℝ) / 10 ^ 6 ≤ 249897 / 10 ^ 8 ∧
    (8250103 : ℝ) / 10 ^ 8 < 1 / 12 ∧ (1 / 12 : ℝ) ≤ 17 / 200 ∧
    (8250103 : ℝ) / 10 ^ 8 < (82502 : ℝ) / 10 ^ 6 := by
  norm_num

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
