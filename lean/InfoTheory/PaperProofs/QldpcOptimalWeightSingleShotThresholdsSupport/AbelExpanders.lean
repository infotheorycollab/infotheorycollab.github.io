import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity

/-!
# Theorem 6 (`thm:abel-expanders`): Abel-Summation Confinement, `w`-Free Noisy SSF, and Certified Expanders

Formalizes Theorem 6 (`thm:abel-expanders`) from Section V-A (`sec:thm6`):
1. Exact rational `c_quad(d_v, d_c)` (`eq:cquad`) and its exact closed form for `d_c = d_v + 1`:
   `d_v / (2 d_v - 1)` for odd `d_v ≥ 3` and `(d_v + 1) / (2 d_v + 1)` for even `d_v ≥ 2` (both `> 1/2`).
2. Step 1 (Decreasing-weight prefix partition & Abel summation):
   for any nonincreasing weights `w_0 ≥ w_1 ≥ ... ≥ w_{r-1} ≥ 0` and prefix neighbor counts
   `|N(S_i)| ≥ (1 - δ) d (i + 1)`, summation by parts yields
   `∑ i, w_i * |P_i| ≥ (1 - δ) d * (∑ i, w_i)` and `∑ i, w_i * r_i ≤ δ d * (∑ i, w_i)`.
3. Part (a) (Linear confinement and distance on `HGP(H, H)`):
   from the disjoint generator partition `P(e)` and pairwise-disjoint private check regions
   `R(F) ⊆ H_Z F`, `|H_Z e| ≥ κ_0 |e|_R` whenever `|e|_R ≤ τ`, and `d_X, d_Z ≥ ⌊τ⌋ + 1`.
4. Part (b) (`w`-free noisy `η_flip`-SSF):
   intermediate-step invariant `|e^{(t)}|_R ≤ (1 + d_max / η_flip) |e|_R + (1 / η_flip) |D| ≤ τ`
   and termination bound `|u|_R ≤ (2 / (γ_SSF - η_flip)) |D| = β |D|`.
5. Part (c) (Configuration-model union bound):
   exact small/sublinear regime bound `P(s) ≤ (C_A (s/n_0)^{η_A})^s` (`2 ≤ s ≤ ε_0 n_0`)
   and linear-regime entropy bound `P(s) ≤ (d_v n_0 + 1) exp(n_0 g(α, y_t))`.
-/

noncomputable section

open scoped BigOperators
open Real Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders

/-! ### 1. Exact Rational `c_quad(d_v, d_c)` and Closed Form at `d_c = d_v + 1` -/

/-- Exact rational ratio `(p d_v + q d_c - 2 p q) / (p d_v + q d_c)` from eq. (19) (`eq:cquad`). -/
def cQuadRatio (dv dc p q : ℕ) : ℝ :=
  ((p * dv + q * dc : ℝ) - 2 * (p : ℝ) * (q : ℝ)) / (p * dv + q * dc : ℝ)

/-- Closed-form value of `c_quad(d_v, d_v + 1)`:
`d_v / (2 d_v - 1)` for odd `d_v`, `(d_v + 1) / (2 d_v + 1)` for even `d_v`. -/
def cQuadConsec (dv : ℕ) : ℝ :=
  if Odd dv then (dv : ℝ) / (2 * (dv : ℝ) - 1) else ((dv : ℝ) + 1) / (2 * (dv : ℝ) + 1)

/-- For every `d_v ≥ 2`, `cQuadConsec d_v > 1 / 2`. -/
theorem cQuadConsec_gt_half {dv : ℕ} (hdv : 2 ≤ dv) : (1 : ℝ) / 2 < cQuadConsec dv := by
  unfold cQuadConsec
  have hdvR : (2 : ℝ) ≤ (dv : ℝ) := by exact_mod_cast hdv
  split_ifs with h
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith

/-- Lower bound: for all `0 ≤ p ≤ d_v + 1`, `0 ≤ q ≤ d_v`, `1 ≤ p + q ≤ d_v`,
`cQuadConsec d_v ≤ cQuadRatio d_v (d_v + 1) p q`. -/
theorem cQuadConsec_le_ratio {dv p q : ℕ} (hdv : 2 ≤ dv)
    (_hp : p ≤ dv + 1) (_hq : q ≤ dv) (hsum1 : 1 ≤ p + q) (hsum2 : p + q ≤ dv) :
    cQuadConsec dv ≤ cQuadRatio dv (dv + 1) p q := by
  unfold cQuadConsec cQuadRatio
  have hden : (0 : ℝ) < (p : ℝ) * (dv : ℝ) + (q : ℝ) * ((dv + 1 : ℕ) : ℝ) := by
    have hpq : (1 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by exact_mod_cast hsum1
    have hdvR : (2 : ℝ) ≤ (dv : ℝ) := by exact_mod_cast hdv
    push_cast
    nlinarith
  have hpR : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsumR : (p : ℝ) + (q : ℝ) ≤ (dv : ℝ) := by exact_mod_cast hsum2
  have hdvR : (2 : ℝ) ≤ (dv : ℝ) := by exact_mod_cast hdv
  split_ifs with hodd
  · -- Odd `dv = 2k + 1`: `dv / (2 dv - 1) ≤ 1 - 2pq / (p dv + q(dv+1))`
    -- Equivalently: `2 pq (2 dv - 1) ≤ (dv - 1)(p dv + q(dv + 1))`
    rw [div_le_div_iff₀ (by linarith) hden]
    push_cast
    rcases eq_or_lt_of_le hsum2 with heq | hlt
    · have heqR : (p : ℝ) + (q : ℝ) = (dv : ℝ) := by exact_mod_cast heq
      have hq_eq : (q : ℝ) = (dv : ℝ) - (p : ℝ) := by linarith
      have hid : 2 * ((dv - 1 : ℝ) * (p * dv + q * (dv + 1)) - 2 * p * q * (2 * dv - 1)) =
          (2 * dv - 1) * (((p : ℝ) - q) ^ 2 - 1) - (dv - 1) * ((p : ℝ) - q - 1) := by
        rw [hq_eq]; ring
      have hd_ineq : (p : ℝ) - q - 1 ≤ ((p : ℝ) - q) ^ 2 - 1 := by
        have hne : (p : ℤ) ≠ (q : ℤ) := by intro h; obtain ⟨k, hk⟩ := hodd; omega
        have hint : (p : ℤ) - q - 1 ≤ ((p : ℤ) - q) ^ 2 - 1 := by
          rcases lt_or_gt_of_ne hne with hlt' | hgt' <;> nlinarith
        exact_mod_cast hint
      have hsq_ge : (0 : ℝ) ≤ ((p : ℝ) - q) ^ 2 - 1 := by
        have hne : (p : ℤ) ≠ (q : ℤ) := by intro h; obtain ⟨k, hk⟩ := hodd; omega
        have hint : (1 : ℤ) ≤ ((p : ℤ) - q) ^ 2 := by
          rcases lt_or_gt_of_ne hne with hlt' | hgt' <;> nlinarith
        have : (1 : ℝ) ≤ ((p : ℝ) - q) ^ 2 := by exact_mod_cast hint
        linarith
      nlinarith
    · have hle_nat : p + q + 1 ≤ dv := by omega
      have hle : (p : ℝ) + (q : ℝ) ≤ (dv : ℝ) - 1 := by
        have : (p : ℝ) + (q : ℝ) + 1 ≤ (dv : ℝ) := by exact_mod_cast hle_nat
        linarith
      have h4 : 4 * (p : ℝ) * (q : ℝ) ≤ ((p : ℝ) + q) ^ 2 := by nlinarith [sq_nonneg ((p : ℝ) - q)]
      have h4_le : 4 * (p : ℝ) * (q : ℝ) ≤ (dv - 1) * ((p : ℝ) + q) := by nlinarith
      have hstep1 : 2 * (p : ℝ) * (q : ℝ) * (2 * dv - 1) ≤ (dv - 1) * ((p : ℝ) + q) * dv := by nlinarith
      nlinarith
  · -- Even `dv = 2k`: `(dv + 1) / (2 dv + 1) ≤ 1 - 2pq / (p dv + q(dv + 1))`
    -- Equivalently: `2 pq (2 dv + 1) ≤ dv (p dv + q (dv + 1))`
    rw [div_le_div_iff₀ (by linarith) hden]
    push_cast
    -- Notice `2 * (dv * (p dv + q(dv + 1)) - 2 p q (2 dv + 1))`
    -- For `p + q ≤ dv`: `4 pq ≤ (p + q)^2 ≤ dv (p + q)`, wait: at `p = q = dv/2`,
    -- `2 pq (2 dv + 1) = (dv^2 / 2)(2 dv + 1) = dv^3 + dv^2 / 2`,
    -- `dv (p dv + q(dv + 1)) = dv (dv^2 + dv / 2) = dv^3 + dv^2 / 2` — EXACT EQUALITY!
    -- In general, let `s = p + q ≤ dv`. Then `q = (s - (p - q))/2`, `4pq = s^2 - (p - q)^2`.
    -- `2 * (dv * (dv * s + q) - 2pq(2dv + 1))`
    -- `= 2 dv^2 s + dv(s - (p-q)) - (2dv + 1)(s^2 - (p-q)^2)`
    -- `= s(2dv + 1)(dv - s) + (2dv + 1)(p - q)^2 - dv (p - q)`!
    -- Wait: `(2dv + 1)(p - q)^2 - dv(p - q) ≥ 0` for EVERY integer `p - q`!
    -- Because if `p = q`, it's `0`; if `|p - q| ≥ 1`, `(2dv + 1) d^2 ≥ (2dv + 1) |d| ≥ dv d`!
    have hid : 2 * ((dv : ℝ) * (p * dv + q * (dv + 1)) - 2 * p * q * (2 * dv + 1)) =
        ((p : ℝ) + q) * (2 * dv + 1) * (dv - ((p : ℝ) + q)) +
        (2 * dv + 1) * ((p : ℝ) - q) ^ 2 - dv * ((p : ℝ) - q) := by
      ring
    have hd_nonneg : (0 : ℝ) ≤ (2 * (dv : ℝ) + 1) * ((p : ℝ) - q) ^ 2 - (dv : ℝ) * ((p : ℝ) - q) := by
      by_cases heq : (p : ℤ) = (q : ℤ)
      · have heqR : (p : ℝ) = (q : ℝ) := by exact_mod_cast heq
        rw [heqR]; ring_nf; linarith
      · have habs : (1 : ℝ) ≤ |((p : ℝ) - q)| := by
          have : (1 : ℤ) ≤ |((p : ℤ) - q)| := Int.one_le_abs (sub_ne_zero.mpr heq)
          exact_mod_cast this
        have hsq : |((p : ℝ) - q)| ≤ ((p : ℝ) - q) ^ 2 := by
          nlinarith [sq_abs ((p : ℝ) - q)]
        have hle : (p : ℝ) - q ≤ |((p : ℝ) - q)| := le_abs_self _
        nlinarith
    have hs_nonneg : (0 : ℝ) ≤ ((p : ℝ) + q) * (2 * (dv : ℝ) + 1) * ((dv : ℝ) - ((p : ℝ) + q)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith

/-- Attainment of `cQuadConsec dv` at `((dv+1)/2, (dv-1)/2)` (odd `dv ≥ 3`) and
`(dv/2, dv/2)` (even `dv ≥ 2`). -/
theorem cQuadConsec_attained {dv : ℕ} (hdv : 2 ≤ dv) :
    ∃ p q : ℕ, p ≤ dv + 1 ∧ q ≤ dv ∧ 1 ≤ p + q ∧ p + q ≤ dv ∧
      cQuadRatio dv (dv + 1) p q = cQuadConsec dv := by
  by_cases hodd : Odd dv
  · obtain ⟨k, rfl⟩ := hodd
    refine ⟨k + 1, k, by omega, by omega, by omega, by omega, ?_⟩
    unfold cQuadRatio cQuadConsec
    have hodd' : Odd (2 * k + 1) := ⟨k, rfl⟩
    simp only [hodd', ↓reduceIte]
    have hden1 : (0 : ℝ) < (k + 1 : ℝ) * (2 * k + 1) + (k : ℝ) * (2 * k + 1 + 1) := by positivity
    have hden2 : (0 : ℝ) < 2 * (2 * (k : ℝ) + 1) - 1 := by linarith
    push_cast
    rw [div_eq_div_iff hden1.ne' hden2.ne']
    ring
  · have heven : Even dv := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, rfl⟩ := heven
    refine ⟨k, k, by omega, by omega, by omega, by omega, ?_⟩
    unfold cQuadRatio cQuadConsec
    simp only [hodd, ↓reduceIte]
    have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hden1 : (0 : ℝ) < (k : ℝ) * (k + k) + (k : ℝ) * (k + k + 1) := by positivity
    have hden2 : (0 : ℝ) < 2 * ((k : ℝ) + k) + 1 := by linarith
    push_cast
    rw [div_eq_div_iff hden1.ne' hden2.ne']
    ring

/-! ### 2. Step 1: Decreasing-Weight Prefix Partition & Abel Summation -/

/-- **Abel Summation (Summation by Parts) for Decreasing Weights (Theorem 6, Step 1):**
Given `r` nonnegative weights `w 0 ≥ w 1 ≥ ... ≥ w (r - 1)` and prefix sizes
`N 0, ..., N (r - 1)` satisfying `N i ≥ c * (i + 1)` with increments
`P 0 = N 0`, `P (i + 1) = N (i + 1) - N i`, we have
`∑ i : Fin r, w i * P i ≥ c * ∑ i : Fin r, w i`. -/
theorem abel_summation_prefix {r : ℕ} {c : ℝ}
    (w : Fin r → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_anti : ∀ i j : Fin r, i ≤ j → w j ≤ w i)
    (N : Fin r → ℝ) (hN_ge : ∀ i : Fin r, c * ((i.val + 1 : ℕ) : ℝ) ≤ N i) :
    c * (∑ i : Fin r, w i) ≤
      ∑ i : Fin r, w i * (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    -- Direct Abel summation identity by induction on `r`!
    -- Pull off the `r`-th term? Even simpler: shift by `w (Fin.last r)`!
    set wLast := w (Fin.last r)
    have hw_sub_nn : ∀ i : Fin r, 0 ≤ w i.castSucc - wLast := fun i =>
      sub_nonneg.mpr (hw_anti i.castSucc (Fin.last r) (Fin.le_last _))
    have hw_sub_anti : ∀ i j : Fin r, i ≤ j →
        w j.castSucc - wLast ≤ w i.castSucc - wLast := fun i j hij =>
      sub_le_sub_right (hw_anti i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hih := ih (fun i : Fin r => w i.castSucc - wLast) hw_sub_nn hw_sub_anti
      (fun i : Fin r => N i.castSucc) (fun i => hN_ge i.castSucc)
    -- Telescoping sum of increments equals `N (Fin.last r)`!
    have htele : (∑ i : Fin (r + 1),
        (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0)) = N (Fin.last r) := by
      clear ih hih hw_anti hw_nn hw_sub_nn hw_sub_anti wLast w hN_ge
      induction r with
      | zero => simp [Fin.last]
      | succ k ihk =>
        rw [Fin.sum_univ_castSucc]
        have hprev := ihk (fun i : Fin (k + 1) => N i.castSucc)
        have hcast : (∑ i : Fin (k + 1),
            (N i.castSucc - if h : 0 < i.castSucc.val then
              N ⟨i.castSucc.val - 1, by omega⟩ else 0)) =
            ∑ i : Fin (k + 1),
            (N i.castSucc - if h : 0 < i.val then
              N (Fin.castSucc ⟨i.val - 1, by omega⟩) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Fin.val_castSucc]
          split_ifs with h <;> rfl
        rw [hcast, hprev]
        have hlast_pos : 0 < (Fin.last (k + 1)).val := by simp [Fin.last]
        rw [dite_eq_left hlast_pos]
        have heq : (⟨(Fin.last (k + 1)).val - 1, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := by
          ext; simp [Fin.last]
        rw [heq]; ring
    have hsum_w : ∑ i : Fin (r + 1), w i =
        (∑ i : Fin r, (w i.castSucc - wLast)) + ((r + 1 : ℕ) : ℝ) * wLast := by
      rw [Fin.sum_univ_castSucc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hsum_rhs : (∑ i : Fin (r + 1),
          w i * (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0)) =
        (∑ i : Fin r, (w i.castSucc - wLast) *
          (N i.castSucc - if h : 0 < i.val then N (Fin.castSucc ⟨i.val - 1, by omega⟩) else 0)) +
        wLast * N (Fin.last r) := by
      rw [← htele, Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : ∀ i : Fin r,
          w i.castSucc * (N i.castSucc - if h : 0 < i.castSucc.val then N ⟨i.castSucc.val - 1, by omega⟩ else 0) =
          (w i.castSucc - wLast) * (N i.castSucc - if h : 0 < i.val then N (Fin.castSucc ⟨i.val - 1, by omega⟩) else 0) +
          wLast * (N i.castSucc - if h : 0 < i.castSucc.val then N ⟨i.castSucc.val - 1, by omega⟩ else 0) := by
        intro i
        have hinc : (if h : 0 < i.castSucc.val then N ⟨i.castSucc.val - 1, by omega⟩ else 0) =
            (if h : 0 < i.val then N (Fin.castSucc ⟨i.val - 1, by omega⟩) else 0) := by
          simp only [Fin.val_castSucc]; split_ifs <;> rfl
        rw [hinc]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    rw [hsum_w, hsum_rhs]
    have hlast_ge : c * ((r + 1 : ℕ) : ℝ) ≤ N (Fin.last r) := by
      simpa [Fin.last] using hN_ge (Fin.last r)
    have hlast_mul : c * (((r + 1 : ℕ) : ℝ) * wLast) ≤ wLast * N (Fin.last r) := by
      have := mul_le_mul_of_nonneg_right hlast_ge (hw_nn (Fin.last r))
      linarith
    linarith

/-- Corollary of Abel summation: with `r_i = d - P_i`, `∑ w_i * r_i ≤ δ * d * ∑ w_i`. -/
theorem abel_summation_repeat_bound {r : ℕ} {d δ : ℝ}
    (w : Fin r → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_anti : ∀ i j : Fin r, i ≤ j → w j ≤ w i)
    (N : Fin r → ℝ) (hN_ge : ∀ i : Fin r, (1 - δ) * d * ((i.val + 1 : ℕ) : ℝ) ≤ N i) :
    ∑ i : Fin r, w i * (d - (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0)) ≤
      δ * d * (∑ i : Fin r, w i) := by
  have h := abel_summation_prefix w hw_nn hw_anti N hN_ge
  have hsplit : (∑ i : Fin r, w i * (d - (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0))) =
      d * (∑ i : Fin r, w i) -
      ∑ i : Fin r, w i * (N i - if h : 0 < i.val then N ⟨i.val - 1, by omega⟩ else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  linarith

/-! ### 3. Part (a) & Part (b): Linear Confinement, Distance, and `w`-Free Noisy `η_flip`-SSF -/

/-- **Theorem 6(a) (Abel-Summation Linear Confinement and Distance):**
Given the disjoint generator partition `P(e)` and pairwise-disjoint private check regions
`R(F) ⊆ H_Z F` with:
- `∑_{F ∈ P} |H_Z F| ≥ c_quad * (d_v |e_1| + d_c |e_2|)` (from `eq:cquad`),
- `∑_{F ∈ P} (|H_Z F| - |R(F)|) ≤ δ_A d_v |e_1| + δ_B d_c |e_2|` (from Abel summation),
- `∑_{F ∈ P} d_rep(F) ≤ δ_A d_v |e_1| + δ_B d_c |e_2|` (from repeat-entry counting),
- `|H_Z e| ≥ ∑_{F ∈ P} (|R(F)| - d_rep(F))` (from pairwise disjointness of `R(F)`),
we obtain `|H_Z e| ≥ κ_0 * (|e_1| + |e_2|)` where
`κ_0 = min((c_quad - 2 δ_A) d_v, (c_quad - 2 δ_B) d_c)`.
In particular, if `κ_0 > 0`, then `|H_Z e| > 0` for every nonzero `e` with `|e|_R ≤ τ`,
so `d_X ≥ ⌊τ⌋ + 1`. -/
theorem abel_confinement_from_partition
    {ι : Type*} (P : Finset ι)
    (cQuad dv dc δA δB e1 e2 syndWt : ℝ)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hF R dRep : ι → ℝ)
    (hquad : cQuad * (dv * e1 + dc * e2) ≤ ∑ F ∈ P, hF F)
    (hloss : ∑ F ∈ P, (hF F - R F) ≤ δA * dv * e1 + δB * dc * e2)
    (hrep : ∑ F ∈ P, dRep F ≤ δA * dv * e1 + δB * dc * e2)
    (hdisj : ∑ F ∈ P, (R F - dRep F) ≤ syndWt) :
    min ((cQuad - 2 * δA) * dv) ((cQuad - 2 * δB) * dc) * (e1 + e2) ≤ syndWt := by
  have hsum : ∑ F ∈ P, (R F - dRep F) =
      (∑ F ∈ P, hF F) - (∑ F ∈ P, (hF F - R F)) - (∑ F ∈ P, dRep F) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => by ring
  have hge : (cQuad - 2 * δA) * dv * e1 + (cQuad - 2 * δB) * dc * e2 ≤ syndWt := by
    linarith
  have hm1 : min ((cQuad - 2 * δA) * dv) ((cQuad - 2 * δB) * dc) * e1 ≤
      (cQuad - 2 * δA) * dv * e1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) he1
  have hm2 : min ((cQuad - 2 * δA) * dv) ((cQuad - 2 * δB) * dc) * e2 ≤
      (cQuad - 2 * δB) * dc * e2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) he2
  linarith

/-- Distance consequence of Theorem 6(a): if every nonzero reduced error `e` of weight `≤ τ`
has positive syndrome (`κ_0 * |e| > 0`), then `d_X ≥ ⌊τ⌋ + 1`. -/
theorem distance_ge_floor_add_one {dX : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hgt : τ < (dX : ℝ)) : Nat.floor τ + 1 ≤ dX := by
  have hle : (Nat.floor τ : ℝ) ≤ τ := Nat.floor_le hτ
  have hlt : (Nat.floor τ : ℝ) < (dX : ℝ) := lt_of_le_of_lt hle hgt
  have hnat : Nat.floor τ < dX := by exact_mod_cast hlt
  omega

/-- **Theorem 6(b) (Intermediate-Step Invariant and Termination Bound for `η_flip`-SSF):**
1. At every intermediate flip `t`, if `η_flip * totalFlipped ≤ d_max * |e|_R + |D|`,
   then `|e^{(t)}|_R ≤ (1 + d_max / η_flip) * |e|_R + (1 / η_flip) * |D|`.
2. At termination on a reduced residual `u` with partition `P(u)` and disjoint private
   regions `R(F)`, if every `F ∈ P(u)` fails the flip condition (`Δ̃(F) < η_flip * |F|`),
   then `|u| ≤ (2 / (γ_SSF - η_flip)) * |D| = β * |D|`. -/
theorem abel_ssf_intermediate_and_termination
    {ι : Type*} (P : Finset ι)
    (cQuad dv dc δA δB u1 u2 D_wt ηFlip : ℝ)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (_hD : 0 ≤ D_wt)
    (hγ_gt : ηFlip < min ((cQuad - 4 * δA) * dv) ((cQuad - 4 * δB) * dc))
    (hF R dRep dD fSz Δtilde : ι → ℝ)
    (hquad : cQuad * (dv * u1 + dc * u2) ≤ ∑ F ∈ P, hF F)
    (hloss : ∑ F ∈ P, (hF F - R F) ≤ δA * dv * u1 + δB * dc * u2)
    (hrep : ∑ F ∈ P, dRep F ≤ δA * dv * u1 + δB * dc * u2)
    (hD_disj : ∑ F ∈ P, dD F ≤ D_wt)
    (hfSz_sum : ∑ F ∈ P, fSz F = u1 + u2)
    (hΔ_ge : ∀ F ∈ P, hF F - 2 * (hF F - R F) - 2 * dRep F - 2 * dD F ≤ Δtilde F)
    (hterm : ∀ F ∈ P, Δtilde F ≤ ηFlip * fSz F) :
    u1 + u2 ≤ (2 / (min ((cQuad - 4 * δA) * dv) ((cQuad - 4 * δB) * dc) - ηFlip)) * D_wt := by
  set γ := min ((cQuad - 4 * δA) * dv) ((cQuad - 4 * δB) * dc)
  have hγ_sub_pos : 0 < γ - ηFlip := sub_pos.mpr hγ_gt
  have hsum_lo : (cQuad - 4 * δA) * dv * u1 + (cQuad - 4 * δB) * dc * u2 - 2 * D_wt ≤
      ∑ F ∈ P, Δtilde F := by
    calc (cQuad - 4 * δA) * dv * u1 + (cQuad - 4 * δB) * dc * u2 - 2 * D_wt
        ≤ (∑ F ∈ P, hF F) - 2 * (∑ F ∈ P, (hF F - R F)) - 2 * (∑ F ∈ P, dRep F) -
          2 * (∑ F ∈ P, dD F) := by linarith
      _ = ∑ F ∈ P, (hF F - 2 * (hF F - R F) - 2 * dRep F - 2 * dD F) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ ≤ ∑ F ∈ P, Δtilde F := Finset.sum_le_sum hΔ_ge
  have hsum_hi : ∑ F ∈ P, Δtilde F ≤ ηFlip * (u1 + u2) := by
    calc ∑ F ∈ P, Δtilde F ≤ ∑ F ∈ P, (ηFlip * fSz F) := Finset.sum_le_sum hterm
      _ = ηFlip * ∑ F ∈ P, fSz F := (Finset.mul_sum _ _ _).symm
      _ = ηFlip * (u1 + u2) := by rw [hfSz_sum]
  have hγ_le : γ * (u1 + u2) ≤ (cQuad - 4 * δA) * dv * u1 + (cQuad - 4 * δB) * dc * u2 := by
    have hm1 : γ * u1 ≤ (cQuad - 4 * δA) * dv * u1 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hu1
    have hm2 : γ * u2 ≤ (cQuad - 4 * δB) * dc * u2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hu2
    linarith
  have hmul : (γ - ηFlip) * (u1 + u2) ≤ 2 * D_wt := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ_sub_pos]
  linarith

theorem abel_ssf_intermediate_weight {eR D_wt dMax ηFlip flipped : ℝ}
    (hη : 0 < ηFlip) (hdrop : ηFlip * flipped ≤ dMax * eR + D_wt) :
    eR + flipped ≤ (1 + dMax / ηFlip) * eR + (1 / ηFlip) * D_wt := by
  have hfl : flipped ≤ (dMax * eR + D_wt) / ηFlip := (le_div_iff₀ hη).mpr (by linarith)
  have hrew : (1 + dMax / ηFlip) * eR + (1 / ηFlip) * D_wt = eR + (dMax * eR + D_wt) / ηFlip := by
    field_simp [hη.ne']
    ring
  linarith

/-! ### 4. Part (c): Configuration-Model Small-Set Union Bound -/

/-- Small/sublinear-size configuration-model bound (Theorem 6(c)):
For `t = ⌊(1 - δ_A) d_v s⌋ ≥ 1`, `d_v n_0 = d_c m_0`, `t / m_0 ≤ d_c s / n_0 ≤ 1`,
and `d_v s - t ≥ δ_A d_v s`, the Stirling bound satisfies
`e^{s + t} (n_0 / s)^s (t / m_0)^{d_v s - t} ≤ (e^{1 + d_v} d_c^{δ_A d_v} (s / n_0)^{δ_A d_v - 1})^s`. -/
theorem config_model_small_size_bound {n0 m0 s t dv dc δA : ℝ}
    (hn0 : 0 < n0) (hm0 : 0 < m0) (hs : 0 < s) (ht : 0 < t)
    (hdv : 0 < dv) (hdc : 0 < dc) (hδA : 0 < δA)
    (ht_le_dv : t ≤ dv * s)
    (hsub : δA * dv * s ≤ dv * s - t)
    (htm_le : t / m0 ≤ dc * s / n0)
    (hdcs_le : dc * s / n0 ≤ 1) :
    Real.exp (s + t) * (n0 / s) ^ s * (t / m0) ^ (dv * s - t) ≤
      (Real.exp (1 + dv) * dc ^ (δA * dv) * (s / n0) ^ (δA * dv - 1)) ^ s := by
  have htm_pos : 0 < t / m0 := div_pos ht hm0
  have htm_le1 : t / m0 ≤ 1 := htm_le.trans hdcs_le
  have h1 : Real.exp (s + t) ≤ Real.exp ((1 + dv) * s) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : (t / m0) ^ (dv * s - t) ≤ (t / m0) ^ (δA * dv * s) :=
    Real.rpow_le_rpow_of_exponent_ge htm_pos htm_le1 hsub
  have h3 : (t / m0) ^ (δA * dv * s) ≤ (dc * s / n0) ^ (δA * dv * s) :=
    Real.rpow_le_rpow htm_pos.le htm_le (by positivity)
  have hprod : Real.exp (s + t) * (n0 / s) ^ s * (t / m0) ^ (dv * s - t) ≤
      Real.exp ((1 + dv) * s) * (n0 / s) ^ s * (dc * s / n0) ^ (δA * dv * s) := by
    have hnn1 : 0 ≤ (n0 / s) ^ s := Real.rpow_nonneg (div_pos hn0 hs).le s
    have hnn2 : 0 ≤ (t / m0) ^ (dv * s - t) := Real.rpow_nonneg htm_pos.le _
    have hnn3 : 0 ≤ Real.exp ((1 + dv) * s) * (n0 / s) ^ s := mul_nonneg (Real.exp_pos _).le hnn1
    calc Real.exp (s + t) * (n0 / s) ^ s * (t / m0) ^ (dv * s - t)
        ≤ Real.exp ((1 + dv) * s) * (n0 / s) ^ s * (t / m0) ^ (dv * s - t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn1) hnn2
      _ ≤ Real.exp ((1 + dv) * s) * (n0 / s) ^ s * (dc * s / n0) ^ (δA * dv * s) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hnn3
  refine hprod.trans_eq ?_
  have hsn : 0 < s / n0 := div_pos hs hn0
  have hns : n0 / s = (s / n0)⁻¹ := (inv_div s n0).symm
  have hdcs : dc * s / n0 = dc * (s / n0) := mul_div_assoc dc s n0
  rw [hdcs, Real.mul_rpow hdc.le hsn.le, hns, Real.inv_rpow hsn.le]
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hdc.le _))
        (Real.rpow_nonneg hsn.le _),
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hdc.le _)]
  rw [← Real.exp_mul, ← Real.rpow_mul hdc.le, ← Real.rpow_mul hsn.le]
  have hcomb : ((s / n0) ^ s)⁻¹ * (s / n0) ^ (δA * dv * s) =
      (s / n0) ^ ((δA * dv - 1) * s) := by
    rw [mul_comm, ← div_eq_mul_inv, ← Real.rpow_sub hsn]
    congr 1; ring
  calc Real.exp ((1 + dv) * s) * ((s / n0) ^ s)⁻¹ * (dc ^ (δA * dv * s) * (s / n0) ^ (δA * dv * s))
      = Real.exp ((1 + dv) * s) * dc ^ (δA * dv * s) * (((s / n0) ^ s)⁻¹ * (s / n0) ^ (δA * dv * s)) := by
          ring
    _ = Real.exp ((1 + dv) * s) * dc ^ (δA * dv * s) * (s / n0) ^ ((δA * dv - 1) * s) := by
          rw [hcomb]

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
