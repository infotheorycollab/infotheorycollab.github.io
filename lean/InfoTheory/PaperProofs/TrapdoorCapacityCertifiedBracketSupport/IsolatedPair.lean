import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue
import InfoTheory.Core.Entropy

/-!
# Exact Solution of the Isolated-Pair Problem (Proposition 1)

This module defines the pair gap kernel `K_2 = T_2 ∘ A_2` on `ℕ → ℝ` (active indices `d ≥ 1`),
proves its exact local inverse (`eq:pair_inv`) and symmetry, and proves
**Proposition 1 (Exact isolated-pair solution)** (`prop:pair`):
existence, explicit algebraic characterization (`t ∈ (3.48, 3.49)`, `q ∈ (0.89, 0.90)`),
strict inequalities (`w_1 > 6`, `w_2 = w_3 = 0`, `w_4 > 0.4`, `w_5 = 3 - 2q > 1`,
`w_d = 1` for `d ≥ 6`, `λ^{(2)}_2, λ^{(2)}_3 > 0`), and uniqueness of the eventually-1
solution of the pair KKT system (`eq:pair_kkt`).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. The Pair Gap Kernel `K_2 = T_2 ∘ A_2` -/

/-- Geometric tail average `(A_2 f)_i = ∑_{j ≥ 0} 2^{-(j+1)} f_{i+j}` (for `i ≥ 1`). -/
noncomputable def A2 (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * f (i + j)

/-- Recursive averaging operator `T_2`: `(T_2 g)_1 = g_1`, `(T_2 g)_d = ((T_2 g)_{d-1} + g_d) / 2`. -/
noncomputable def T2 (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => g 1
  | d + 2 => (T2 g (d + 1) + g (d + 2)) / 2

/-- Pair gap kernel `K_2 = T_2 ∘ A_2`. -/
noncomputable def K2 (f : ℕ → ℝ) : ℕ → ℝ := T2 (A2 f)

lemma summable_geom_half_mul_bounded {f : ℕ → ℝ} (hf : ∃ B : ℝ, ∀ n, |f n| ≤ B) (i : ℕ) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * f (i + j)) := by
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hB 0)
  have hgeom : Summable (fun j : ℕ => ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded (g := fun j => ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ j) hgeom fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (j + 1) * |f (i + j)|
      ≤ (1 / 2 : ℝ) ^ (j + 1) * B := mul_le_mul_of_nonneg_left (hB (i + j)) (by positivity)
    _ = ((1 / 2 : ℝ) * B) * (1 / 2 : ℝ) ^ j := by rw [pow_succ]; ring

lemma A2_const (c : ℝ) {i : ℕ} (hi : 1 ≤ i) : A2 (fun _ => c) i = c := by
  unfold A2
  rw [if_neg (by omega)]
  have h : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * c) = fun j => ((1 / 2 : ℝ) * c) * (1 / 2 : ℝ) ^ j := by
    funext j; rw [pow_succ]; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma T2_const (c : ℝ) {d : ℕ} (hd : 1 ≤ d) : T2 (fun _ => c) d = c := by
  match d with
  | 0 => omega
  | 1 => rfl
  | d + 2 =>
    unfold T2
    rw [T2_const c (by omega)]
    ring

lemma K2_const (c : ℝ) {d : ℕ} (hd : 1 ≤ d) : K2 (fun _ => c) d = c := by
  unfold K2
  have hA : ∀ i, 1 ≤ i → A2 (fun _ => c) i = c := fun i hi => A2_const c hi
  -- Induct on `d ≥ 1`
  match d with
  | 0 => omega
  | 1 => exact hA 1 le_rfl
  | d + 2 =>
    change (T2 (A2 (fun _ => c)) (d + 1) + A2 (fun _ => c) (d + 2)) / 2 = c
    have ih : K2 (fun _ => c) (d + 1) = c := K2_const c (by omega)
    unfold K2 at ih
    rw [ih, hA (d + 2) (by omega)]
    ring

lemma A2_add {f g : ℕ → ℝ} (hf : ∃ B, ∀ n, |f n| ≤ B) (hg : ∃ B, ∀ n, |g n| ≤ B) (i : ℕ) :
    A2 (fun n => f n + g n) i = A2 f i + A2 g i := by
  unfold A2
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte, mul_add]
    exact (summable_geom_half_mul_bounded hf i).tsum_add (summable_geom_half_mul_bounded hg i)

lemma T2_add (f g : ℕ → ℝ) (d : ℕ) :
    T2 (fun n => f n + g n) d = T2 f d + T2 g d := by
  match d with
  | 0 => simp [T2]
  | 1 => simp [T2]
  | d + 2 =>
    simp only [T2, T2_add f g (d + 1)]
    ring

lemma K2_add {f g : ℕ → ℝ} (hf : ∃ B, ∀ n, |f n| ≤ B) (hg : ∃ B, ∀ n, |g n| ≤ B) (d : ℕ) :
    K2 (fun n => f n + g n) d = K2 f d + K2 g d := by
  unfold K2
  have : A2 (fun n => f n + g n) = fun n => A2 f n + A2 g n := funext (A2_add hf hg)
  rw [this, T2_add]

lemma A2_smul (c : ℝ) (f : ℕ → ℝ) (i : ℕ) :
    A2 (fun n => c * f n) i = c * A2 f i := by
  unfold A2
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (c * f (i + j))) =
        fun j => c * ((1 / 2 : ℝ) ^ (j + 1) * f (i + j)) := by funext j; ring
    rw [this, tsum_mul_left]

lemma T2_smul (c : ℝ) (g : ℕ → ℝ) (d : ℕ) :
    T2 (fun n => c * g n) d = c * T2 g d := by
  match d with
  | 0 => simp [T2]
  | 1 => simp [T2]
  | d + 2 => simp only [T2, T2_smul c g (d + 1)]; ring

lemma K2_smul (c : ℝ) (f : ℕ → ℝ) (d : ℕ) :
    K2 (fun n => c * f n) d = c * K2 f d := by
  unfold K2
  have : A2 (fun n => c * f n) = fun n => c * A2 f n := funext (A2_smul c f)
  rw [this, T2_smul]

/-- Key recursion for `A_2`: `2 (A_2 f)_i - (A_2 f)_{i+1} = f_i` for all `i ≥ 1`. -/
lemma A2_inv {f : ℕ → ℝ} (hf : ∃ B, ∀ n, |f n| ≤ B) {i : ℕ} (hi : 1 ≤ i) :
    2 * A2 f i - A2 f (i + 1) = f i := by
  unfold A2
  rw [if_neg (by omega), if_neg (by omega)]
  have hs := summable_geom_half_mul_bounded hf i
  rw [hs.tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1 + 1) * f (i + (j + 1))) =
      (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * f (i + 1 + j) := by
    rw [← tsum_mul_left]
    congr 1; funext j
    have : i + (j + 1) = i + 1 + j := by omega
    rw [this, pow_succ]; ring
  rw [hshift]
  ring

/-- **Exact pair inverse (`eq:pair_inv`):** If `w` is bounded and `z = K_2 w`, then
`w_1 = 3 z_1 - 2 z_2` and `w_d = 5 z_d - 2 z_{d-1} - 2 z_{d+1}` for all `d ≥ 2`. -/
theorem K2_inverse {w : ℕ → ℝ} (hw : ∃ B, ∀ n, |w n| ≤ B) :
    w 1 = 3 * K2 w 1 - 2 * K2 w 2 ∧
    ∀ d : ℕ, 2 ≤ d → w d = 5 * K2 w d - 2 * K2 w (d - 1) - 2 * K2 w (d + 1) := by
  have hg1 : A2 w 1 = K2 w 1 := rfl
  have hgd : ∀ d : ℕ, 2 ≤ d → A2 w d = 2 * K2 w d - K2 w (d - 1) := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    have : K2 w (m + 2) = (K2 w (m + 1) + A2 w (m + 2)) / 2 := rfl
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    linarith
  constructor
  · have hinv := A2_inv hw (i := 1) le_rfl
    have hg2 := hgd 2 le_rfl
    linarith
  · intro d hd
    have hinv := A2_inv hw (i := d) (by omega)
    have h1 := hgd d hd
    have h2 := hgd (d + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    linarith

/-- Explicit formula for `K_2 e_1`: `(K_2 e_1)_d = 2^{-d}` for all `d ≥ 1`. -/
lemma K2_delta1 {d : ℕ} (hd : 1 ≤ d) :
    K2 (fun n => if n = 1 then (1 : ℝ) else 0) d = (1 / 2 : ℝ) ^ d := by
  have hA : ∀ i : ℕ, 1 ≤ i → A2 (fun n => if n = 1 then (1 : ℝ) else 0) i =
      if i = 1 then (1 / 2 : ℝ) else 0 := by
    intro i hi
    unfold A2
    rw [if_neg (by omega)]
    by_cases hi1 : i = 1
    · subst hi1
      rw [if_pos rfl, tsum_eq_single 0]
      · simp
      · intro j hj; dsimp only; rw [if_neg (by omega), mul_zero]
    · rw [if_neg hi1]
      rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (if i + j = 1 then (1 : ℝ) else 0)) = fun _ => 0 by
        funext j; rw [if_neg (by omega), mul_zero]]
      exact tsum_zero
  match d with
  | 0 => omega
  | 1 => simpa [K2, T2] using hA 1 le_rfl
  | d + 2 =>
    change (K2 (fun n => if n = 1 then (1 : ℝ) else 0) (d + 1) +
        A2 (fun n => if n = 1 then (1 : ℝ) else 0) (d + 2)) / 2 = (1 / 2 : ℝ) ^ (d + 2)
    rw [K2_delta1 (by omega), hA (d + 2) (by omega)]
    simp [pow_succ]; ring

/-- Symmetry of `K_2` on finitely supported `u` and bounded `v`:
`∑_{d ≥ 1} u_d (K_2 v)_d = ∑_{d ≥ 1} (K_2 u)_d v_d`. -/
lemma K2_symm_fin {u v : ℕ → ℝ} {R : ℕ} (hu : ∀ d > R, u d = 0)
    (hv : ∃ B, ∀ n, |v n| ≤ B) :
    (∑ d ∈ Finset.Icc 1 R, u d * K2 v d) =
      ∑' d : ℕ, (if 1 ≤ d then K2 u d * v d else 0) := by
  -- Use `K2_inverse` on `u`! Wait: `K2` is symmetric because for every `i, j ≥ 1`,
  -- `(K2 e_i)_j = (K2 e_j)_i`! Let's prove `(K2 e_i)_j = (K2 e_j)_i` directly!
  have hbasis : ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j →
      K2 (fun n => if n = i then (1 : ℝ) else 0) j =
      K2 (fun n => if n = j then (1 : ℝ) else 0) i := by
    -- Explicit closed form: `(A_2 e_i)_k = if k ≤ i then 2^{-(i - k + 1)} else 0`,
    -- and `(T_2 g)_j = ∑_{k=1}^j (if k = 1 then 2^{-(j-1)} else 2^{-(j-k+1)}) g_k`!
    -- Therefore `(K_2 e_i)_j = 2^{-(i+j-1)} + ∑_{k=2}^{min(i,j)} 2^{-(i+j-2k+2)}`, which is SYMMETRIC in `i, j`!!
    intro i j hi hj
    have hA_ei : ∀ (m k : ℕ), 1 ≤ k →
        A2 (fun n => if n = m then (1 : ℝ) else 0) k =
          if k ≤ m then (1 / 2 : ℝ) ^ (m - k + 1) else 0 := by
      intro m k hk
      unfold A2; rw [if_neg (by omega)]
      by_cases hkm : k ≤ m
      · rw [if_pos hkm, tsum_eq_single (m - k)]
        · have : k + (m - k) = m := by omega
          simp [this]
        · intro r hr; dsimp only; rw [if_neg (by omega), mul_zero]
      · rw [if_neg hkm]
        rw [show (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * (if k + r = m then (1 : ℝ) else 0)) = fun _ => 0 by
          funext r; rw [if_neg (by omega), mul_zero]]
        exact tsum_zero
    have hT_closed : ∀ (g : ℕ → ℝ) (n : ℕ), 1 ≤ n →
        T2 g n = (1 / 2 : ℝ) ^ (n - 1) * g 1 +
          ∑ k ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (n - k + 1) * g k := by
      intro g n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp [T2]
        · have hn1 : 1 ≤ n := by omega
          have hstep : T2 g (n + 1) = (T2 g n + g (n + 1)) / 2 := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            rfl
          rw [hstep, ih hn1]
          have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : n + 1 ∉ Finset.Icc 2 n := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          have hterm : (∑ k ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (n - k + 1) * g k) / 2 =
              ∑ k ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ (n + 1 - k + 1) * g k := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
            have hexp : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
            rw [hexp, pow_succ]; ring
          have h1 : (1 / 2 : ℝ) ^ (n - 1) * g 1 / 2 = (1 / 2 : ℝ) ^ n * g 1 := by
            have hexp : n = (n - 1) + 1 := by omega
            conv_rhs => rw [hexp, pow_succ]
            ring
          simp only [Nat.add_sub_cancel, Nat.sub_self, zero_add, pow_one]
          linarith
    have hK_closed : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
        K2 (fun n => if n = a then (1 : ℝ) else 0) b =
          (1 / 2 : ℝ) ^ (a + b - 1) +
          ∑ k ∈ Finset.Icc 2 (min a b), (1 / 2 : ℝ) ^ (a + b - 2 * k + 2) := by
      intro a b ha hb
      unfold K2
      rw [hT_closed _ b hb, hA_ei a 1 le_rfl, if_pos ha]
      have hfirst : (1 / 2 : ℝ) ^ (b - 1) * (1 / 2 : ℝ) ^ (a - 1 + 1) = (1 / 2 : ℝ) ^ (a + b - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hfirst]
      congr 1
      have hsub : Finset.Icc 2 (min a b) ⊆ Finset.Icc 2 b := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
        have hka : k ≤ a := by simp only [Finset.mem_Icc] at hk; omega
        have hkb : k ≤ b := by simp only [Finset.mem_Icc] at hk; omega
        rw [hA_ei a k hk1, if_pos hka, ← pow_add]
        congr 1; omega
      · intro k hk hnot
        have hk1 : 1 ≤ k := by simp only [Finset.mem_Icc] at hk; omega
        have hgt : ¬ (k ≤ a) := by simp only [Finset.mem_Icc] at hk hnot; omega
        rw [hA_ei a k hk1, if_neg hgt, mul_zero]
    rw [hK_closed i j hi hj, hK_closed j i hj hi, Nat.add_comm i j, Nat.min_comm i j]
  -- Now expand `u` as a finite linear combination of `e_i` (`1 ≤ i ≤ R`) and use linearity + `hbasis`!
  -- First show `K2 (fun n => ∑ i ∈ Finset.Icc 1 R, u i * (if n = i then 1 else 0))` = `∑ i, u i * K2 e_i`
  have hu_eq : ∀ n, 1 ≤ n → u n = ∑ i ∈ Finset.Icc 1 R, u i * (if n = i then (1 : ℝ) else 0) := by
    intro n hn
    by_cases hR : n ≤ R
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hn, hR⟩) h
    · rw [hu n (by omega)]
      symm; apply Finset.sum_eq_zero; intro i hi
      have : n ≠ i := by simp only [Finset.mem_Icc] at hi; omega
      simp [this]
  have hK2_u : ∀ d : ℕ, 1 ≤ d →
      K2 u d = ∑ i ∈ Finset.Icc 1 R, u i * K2 (fun n => if n = i then (1 : ℝ) else 0) d := by
    intro d hd
    have hA_u : ∀ k : ℕ, 1 ≤ k →
        A2 u k = ∑ i ∈ Finset.Icc 1 R, u i * A2 (fun n => if n = i then (1 : ℝ) else 0) k := by
      intro k hk
      have heq : A2 u k = A2 (fun n => ∑ i ∈ Finset.Icc 1 R, u i * (if n = i then (1 : ℝ) else 0)) k := by
        unfold A2; rw [if_neg (by omega), if_neg (by omega)]
        congr 1; funext j; rw [hu_eq (k + j) (by omega)]
      rw [heq]
      unfold A2; rw [if_neg (by omega)]
      simp_rw [if_neg (by omega : k ≠ 0)]
      have htsum : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * ∑ i ∈ Finset.Icc 1 R, u i * (if k + j = i then (1 : ℝ) else 0)) =
          ∑ i ∈ Finset.Icc 1 R, ∑' j : ℕ, u i * ((1 / 2 : ℝ) ^ (j + 1) * (if k + j = i then (1 : ℝ) else 0)) := by
        have hsum_in : ∀ j : ℕ,
            (1 / 2 : ℝ) ^ (j + 1) * ∑ i ∈ Finset.Icc 1 R, u i * (if k + j = i then (1 : ℝ) else 0) =
            ∑ i ∈ Finset.Icc 1 R, u i * ((1 / 2 : ℝ) ^ (j + 1) * (if k + j = i then (1 : ℝ) else 0)) := by
          intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [hsum_in]
        have hs_each : ∀ i ∈ Finset.Icc 1 R,
            Summable (fun j : ℕ => u i * ((1 / 2 : ℝ) ^ (j + 1) * (if k + j = i then (1 : ℝ) else 0))) := by
          intro i _
          have hbdd_i : ∃ B, ∀ n, |(if n = i then (1 : ℝ) else 0)| ≤ B :=
            ⟨1, fun n => by split_ifs <;> norm_num⟩
          exact (summable_geom_half_mul_bounded hbdd_i k).mul_left (u i)
        exact Summable.tsum_finsetSum hs_each
      rw [htsum]
      refine Finset.sum_congr rfl fun i _ => by simp_rw [tsum_mul_left]
    -- Propagate through `T_2` by induction on `d ≥ 1`
    have hT_lin : ∀ (n : ℕ), 1 ≤ n →
        T2 (A2 u) n = ∑ i ∈ Finset.Icc 1 R, u i * T2 (A2 (fun m => if m = i then (1 : ℝ) else 0)) n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; exact hA_u 1 le_rfl
        · have hn1 : 1 ≤ n := by omega
          have hstep : ∀ g : ℕ → ℝ, T2 g (n + 1) = (T2 g n + g (n + 1)) / 2 := by
            intro g; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rfl
          rw [hstep, ih hn1, hA_u (n + 1) (by omega)]
          simp_rw [hstep, ← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
    exact hT_lin d hd
  -- Also expand `K2 v d` as `∑'_{j ≥ 1} (K2 e_d)_j * v j`!
  have hK2_v : ∀ i : ℕ, 1 ≤ i →
      K2 v i = ∑' d : ℕ, (if 1 ≤ d then K2 (fun n => if n = i then (1 : ℝ) else 0) d * v d else 0) := by
    intro i hi
    -- Prove for each `i ≥ 1` that `K2 v i = ∑'_{d ≥ 1} (K2 e_d)_i * v d`, then apply `hbasis`!
    have hA_v : ∀ k : ℕ, 1 ≤ k →
        A2 v k = ∑' d : ℕ, (if 1 ≤ d then A2 (fun n => if n = d then (1 : ℝ) else 0) k * v d else 0) := by
      intro k hk
      have hA_ed : ∀ d : ℕ, A2 (fun n => if n = d then (1 : ℝ) else 0) k =
          if k ≤ d then (1 / 2 : ℝ) ^ (d - k + 1) else 0 := by
        intro d; unfold A2; rw [if_neg (by omega)]
        by_cases hkd : k ≤ d
        · rw [if_pos hkd, tsum_eq_single (d - k)]
          · dsimp only; rw [if_pos (by omega), mul_one]
          · intro r hr; dsimp only; rw [if_neg (by omega), mul_zero]
        · rw [if_neg hkd]
          rw [show (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * (if k + r = d then (1 : ℝ) else 0)) = fun _ => 0 by
            funext r; rw [if_neg (by omega), mul_zero]]
          exact tsum_zero
      simp_rw [hA_ed]
      unfold A2; rw [if_neg (by omega)]
      -- Reindex `d = k + j`
      let f : ℕ → ℝ := fun d => if 1 ≤ d then (if k ≤ d then (1 / 2 : ℝ) ^ (d - k + 1) else 0) * v d else 0
      have hshift := (summable_geom_half_mul_bounded hv k).hasSum
      have hsum : HasSum f (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * v (k + j)) := by
        rw [← hasSum_nat_add_iff' k]
        have hzero : ∑ d ∈ Finset.range k, f d = 0 := by
          apply Finset.sum_eq_zero; intro d hd
          have hlt : ¬ (k ≤ d) := by simp only [Finset.mem_range] at hd; omega
          simp [f, hlt]
        rw [hzero, sub_zero]
        convert hshift using 1
        funext j
        simp only [f, Nat.add_comm j k, show 1 ≤ k + j by omega, show k ≤ k + j by omega,
          ↓reduceIte, Nat.add_sub_cancel_left]
      exact hsum.tsum_eq.symm
    have hT_v : ∀ n : ℕ, 1 ≤ n →
        T2 (A2 v) n = ∑' d : ℕ, (if 1 ≤ d then K2 (fun m => if m = d then (1 : ℝ) else 0) n * v d else 0) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simpa [K2, T2] using hA_v 1 le_rfl
        · have hn1 : 1 ≤ n := by omega
          have hstep : ∀ g : ℕ → ℝ, T2 g (n + 1) = (T2 g n + g (n + 1)) / 2 := by
            intro g; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rfl
          rw [hstep, ih hn1, hA_v (n + 1) (by omega)]
          -- Summability of both `tsum`s: `(K2 e_d)_n ≤ 2^{-(d - n)}` for `d ≥ n`
          obtain ⟨B, hB⟩ := hv
          have hB0 : 0 ≤ B := le_trans (abs_nonneg (v 0)) (hB 0)
          have hK_le : ∀ m d : ℕ, 1 ≤ m →
              0 ≤ K2 (fun r => if r = d then (1 : ℝ) else 0) m ∧
              K2 (fun r => if r = d then (1 : ℝ) else 0) m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ d := by
            intro m d hm
            have hA_le : ∀ k : ℕ, 1 ≤ k →
                0 ≤ A2 (fun r => if r = d then (1 : ℝ) else 0) k ∧
                A2 (fun r => if r = d then (1 : ℝ) else 0) k ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d := by
              intro k hk
              unfold A2; rw [if_neg (by omega)]
              by_cases hkd : k ≤ d
              · rw [tsum_eq_single (d - k)]
                · have : k + (d - k) = d := by omega
                  simp only [this, ↓reduceIte, mul_one]
                  refine ⟨by positivity, ?_⟩
                  have hpow : (1 / 2 : ℝ) ^ (d - k + 1) ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d := by
                    have h1 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - k) := by
                      have hd_eq : d = k + (d - k) := by omega
                      conv_lhs => rw [hd_eq, pow_add, ← mul_assoc, ← mul_pow]
                      norm_num
                    rw [h1, pow_succ]
                    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d - k) := by positivity
                    linarith
                  exact hpow
                · intro r hr; dsimp only; rw [if_neg (by omega), mul_zero]
              · rw [show (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * (if k + r = d then (1 : ℝ) else 0)) = fun _ => 0 by
                  funext r; rw [if_neg (by omega), mul_zero], tsum_zero]
                exact ⟨le_rfl, by positivity⟩
            induction m with
            | zero => omega
            | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0; simpa [K2, T2] using hA_le 1 le_rfl
              · have hm1 : 1 ≤ m := by omega
                have hs : K2 (fun r => if r = d then (1 : ℝ) else 0) (m + 1) =
                    (K2 (fun r => if r = d then (1 : ℝ) else 0) m +
                     A2 (fun r => if r = d then (1 : ℝ) else 0) (m + 1)) / 2 := by
                  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩; rfl
                rw [hs]
                have ⟨h1a, h1b⟩ := ihm hm1
                have ⟨h2a, h2b⟩ := hA_le (m + 1) (by omega)
                refine ⟨by linarith, ?_⟩
                have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
                  rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
                have : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ d ≤ (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ d :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
                linarith
          have hs1 : Summable (fun d : ℕ => if 1 ≤ d then K2 (fun m => if m = d then (1 : ℝ) else 0) n * v d else 0) := by
            have hgeom : Summable (fun d : ℕ => ((2 : ℝ) ^ n * B) * (1 / 2 : ℝ) ^ d) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            refine Summable.of_norm_bounded hgeom fun d => ?_
            rw [Real.norm_eq_abs]
            by_cases hd1 : 1 ≤ d
            · rw [if_pos hd1, abs_mul]
              have ⟨hnn, hle⟩ := hK_le n d hn1
              rw [abs_of_nonneg hnn]
              calc K2 (fun m => if m = d then (1 : ℝ) else 0) n * |v d|
                  ≤ ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ d) * B := mul_le_mul hle (hB d) (abs_nonneg _) (by positivity)
                _ = ((2 : ℝ) ^ n * B) * (1 / 2 : ℝ) ^ d := by ring
            · rw [if_neg hd1, abs_zero]; positivity
          have hs2 : Summable (fun d : ℕ => if 1 ≤ d then A2 (fun m => if m = d then (1 : ℝ) else 0) (n + 1) * v d else 0) := by
            have hgeom : Summable (fun d : ℕ => ((2 : ℝ) ^ (n + 1) * B) * (1 / 2 : ℝ) ^ d) :=
              (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            refine Summable.of_norm_bounded hgeom fun d => ?_
            rw [Real.norm_eq_abs]
            by_cases hd1 : 1 ≤ d
            · rw [if_pos hd1, abs_mul]
              unfold A2; rw [if_neg (by omega)]
              by_cases hnd : n + 1 ≤ d
              · rw [tsum_eq_single (d - (n + 1))]
                · have : n + 1 + (d - (n + 1)) = d := by omega
                  simp only [this, ↓reduceIte, mul_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)]
                  have hpow : (1 / 2 : ℝ) ^ (d - (n + 1) + 1) ≤ (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ d := by
                    have h1 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - (n + 1)) := by
                      have hd_eq : d = (n + 1) + (d - (n + 1)) := by omega
                      rw [hd_eq, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
                      norm_num
                    rw [h1, pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d - (n + 1)) by positivity]
                  calc (1 / 2 : ℝ) ^ (d - (n + 1) + 1) * |v d|
                      ≤ ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ d) * B := mul_le_mul hpow (hB d) (abs_nonneg _) (by positivity)
                    _ = ((2 : ℝ) ^ (n + 1) * B) * (1 / 2 : ℝ) ^ d := by ring
                · intro r hr; dsimp only; rw [if_neg (by omega), mul_zero]
              · rw [show (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * (if n + 1 + r = d then (1 : ℝ) else 0)) = fun _ => 0 by
                  funext r; rw [if_neg (by omega), mul_zero], tsum_zero, abs_zero, zero_mul]
                positivity
            · rw [if_neg hd1, abs_zero]; positivity
          rw [← hs1.tsum_add hs2, ← tsum_div_const]
          congr 1; funext d
          by_cases hd1 : 1 ≤ d
          · simp only [hd1, ↓reduceIte]; unfold K2; rw [hstep]; ring
          · simp [hd1]
    change T2 (A2 v) i = _
    rw [hT_v i hi]
    congr 1; funext d
    by_cases hd1 : 1 ≤ d
    · simp only [hd1, ↓reduceIte, hbasis i d hi hd1]
    · simp [hd1]
  -- Combine `hK2_v` and `hK2_u`!
  have hsum_L : (∑ i ∈ Finset.Icc 1 R, u i * K2 v i) =
      ∑ i ∈ Finset.Icc 1 R, ∑' d : ℕ, (if 1 ≤ d then u i * (K2 (fun n => if n = i then (1 : ℝ) else 0) d * v d) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [hK2_v i hi1, ← tsum_mul_left]
    congr 1; funext d; split_ifs <;> ring
  rw [hsum_L]
  -- Swap finite sum and `tsum`
  obtain ⟨B, hB⟩ := hv
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (v 0)) (hB 0)
  have hs_i : ∀ i ∈ Finset.Icc 1 R,
      Summable (fun d : ℕ => if 1 ≤ d then u i * (K2 (fun n => if n = i then (1 : ℝ) else 0) d * v d) else 0) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hgeom : Summable (fun d : ℕ => (|u i| * (2 : ℝ) ^ i * B) * (1 / 2 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_norm_bounded hgeom fun d => ?_
    rw [Real.norm_eq_abs]
    by_cases hd1 : 1 ≤ d
    · rw [if_pos hd1, abs_mul, abs_mul, hbasis i d hi1 hd1]
      -- `0 ≤ (K2 e_d)_i ≤ 2^i * 2^{-d}`
      have hK_le : 0 ≤ K2 (fun n => if n = d then (1 : ℝ) else 0) i ∧
          K2 (fun n => if n = d then (1 : ℝ) else 0) i ≤ (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ d := by
        have hA_le : ∀ k : ℕ, 1 ≤ k →
            0 ≤ A2 (fun r => if r = d then (1 : ℝ) else 0) k ∧
            A2 (fun r => if r = d then (1 : ℝ) else 0) k ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d := by
          intro k hk; unfold A2; rw [if_neg (by omega)]
          by_cases hkd : k ≤ d
          · rw [tsum_eq_single (d - k)]
            · have : k + (d - k) = d := by omega
              simp only [this, ↓reduceIte, mul_one]
              refine ⟨by positivity, ?_⟩
              have h1 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d = (1 / 2 : ℝ) ^ (d - k) := by
                have hd_eq : d = k + (d - k) := by omega
                conv_lhs => rw [hd_eq, pow_add, ← mul_assoc, ← mul_pow]
                norm_num
              rw [h1, pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d - k) by positivity]
            · intro r hr; dsimp only; rw [if_neg (by omega), mul_zero]
          · rw [show (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * (if k + r = d then (1 : ℝ) else 0)) = fun _ => 0 by
              funext r; rw [if_neg (by omega), mul_zero], tsum_zero]
            exact ⟨le_rfl, by positivity⟩
        clear hbasis hu_eq hK2_u hK2_v hsum_L hi hgeom
        revert hi1
        induction i with
        | zero => intro hi1; omega
        | succ m ihm =>
          intro _
          by_cases hm0 : m = 0
          · subst hm0; simpa [K2, T2] using hA_le 1 le_rfl
          · have hm1 : 1 ≤ m := by omega
            have hs : K2 (fun r => if r = d then (1 : ℝ) else 0) (m + 1) =
                (K2 (fun r => if r = d then (1 : ℝ) else 0) m +
                 A2 (fun r => if r = d then (1 : ℝ) else 0) (m + 1)) / 2 := by
              obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩; rfl
            rw [hs]
            have ⟨h1a, h1b⟩ := ihm hm1
            have ⟨h2a, h2b⟩ := hA_le (m + 1) (by omega)
            refine ⟨by linarith, ?_⟩
            have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
              rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
            have : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ d ≤ (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ d :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
            linarith
      rw [abs_of_nonneg hK_le.1]
      calc |u i| * (K2 (fun n => if n = d then (1 : ℝ) else 0) i * |v d|)
          ≤ |u i| * (((2 : ℝ) ^ i * (1 / 2 : ℝ) ^ d) * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hK_le.2 (hB d) (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = (|u i| * (2 : ℝ) ^ i * B) * (1 / 2 : ℝ) ^ d := by ring
    · rw [if_neg hd1, abs_zero]; positivity
  rw [← Summable.tsum_finsetSum hs_i]
  congr 1; funext d
  by_cases hd1 : 1 ≤ d
  · simp only [hd1, ↓reduceIte, hK2_u d hd1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp [hd1]

/-! ### 2. Pair KKT System and Proposition 1 (`prop:pair`) -/

/-- Pair dual multiplier `λ^{(2)}_d = (K_2 log_2 z)_d - 2^{1-d}` (`eq:pair_mult`). -/
noncomputable def pairMult (z : ℕ → ℝ) (d : ℕ) : ℝ :=
  K2 (fun j => log2 (z j)) d - (1 / 2 : ℝ) ^ (d - 1)

/-- Pair KKT complementarity system (`eq:pair_kkt`) for an eventually-1 weight sequence `w`. -/
structure IsPairKKTSolution (w : ℕ → ℝ) : Prop where
  nonneg : ∀ d, 1 ≤ d → 0 ≤ w d
  eventually_one : ∃ R : ℕ, ∀ d, R < d → w d = 1
  z_pos : ∀ d, 1 ≤ d → 0 < K2 w d
  mult_nonneg : ∀ d, 1 ≤ d → 0 ≤ pairMult (K2 w) d
  comp : ∀ d, 1 ≤ d → w d * pairMult (K2 w) d = 0

/-- The algebraic equation `(t/4)^14 ((10t + 4) / (4t + 10))^4 = 1` (`eq:pair_root`). -/
noncomputable def pairRootFn (t : ℝ) : ℝ :=
  (t / 4) ^ 14 * ((10 * t + 4) / (4 * t + 10)) ^ 4

/-- Existence and uniqueness of `t ∈ (3.48, 3.49)` solving `pairRootFn t = 1`. -/
lemma exists_unique_pair_root :
    ∃! t : ℝ, 0 < t ∧ pairRootFn t = 1 ∧ 3.48 < t ∧ t < 3.49 := by
  have hmono : StrictMonoOn pairRootFn (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    have h1 : (a / 4) ^ 14 < (b / 4) ^ 14 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h2 : (10 * a + 4) / (4 * a + 10) < (10 * b + 4) / (4 * b + 10) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h2pow : ((10 * a + 4) / (4 * a + 10)) ^ 4 < ((10 * b + 4) / (4 * b + 10)) ^ 4 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    unfold pairRootFn
    exact mul_lt_mul'' h1 h2pow (by positivity) (by positivity)
  have hcont : ContinuousOn pairRootFn (Set.Icc (3.48 : ℝ) 3.49) := by
    unfold pairRootFn
    refine ContinuousOn.mul ?_ ?_
    · exact ((continuous_id.div_const 4).pow 14).continuousOn
    · refine ContinuousOn.pow ?_ 4
      refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (by linarith [hx.1] : (0 : ℝ) < 4 * x + 10))
      · exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
      · exact (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
  have hlt : pairRootFn 3.48 < 1 := by
    unfold pairRootFn; norm_num
  have hgt : 1 < pairRootFn 3.49 := by
    unfold pairRootFn; norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (pairRootFn 3.48) (pairRootFn 3.49) := ⟨le_of_lt hlt, le_of_lt hgt⟩
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by norm_num : (3.48 : ℝ) ≤ 3.49) hcont hmem
  have ht_gt : 3.48 < t := by
    rcases eq_or_lt_of_le ht_Icc.1 with rfl | h
    · linarith
    · exact h
  have ht_lt : t < 3.49 := by
    rcases eq_or_lt_of_le ht_Icc.2 with rfl | h
    · linarith
    · exact h
  refine ⟨t, ⟨by linarith, ht_eq, ht_gt, ht_lt⟩, ?_⟩
  rintro t' ⟨ht'0, ht'_eq, _, _⟩
  exact hmono.injOn ht'0 (show (0 : ℝ) < t by linarith) (by rw [ht'_eq, ht_eq])

/-- The unique algebraic root `t ∈ (3.48, 3.49)` of `eq:pair_root`. -/
noncomputable def pair_t : ℝ := Classical.choose exists_unique_pair_root

lemma pair_t_spec :
    0 < pair_t ∧ pairRootFn pair_t = 1 ∧ 3.48 < pair_t ∧ pair_t < 3.49 :=
  (Classical.choose_spec exists_unique_pair_root).1

noncomputable def pair_alpha : ℝ := (10 * pair_t + 4) / 21
noncomputable def pair_gamma : ℝ := (4 * pair_t + 10) / 21
noncomputable def pair_q : ℝ := (pair_t / (4 * pair_gamma)) ^ ((2 : ℝ) / 5)

lemma pair_q_bounds : 0.89 < pair_q ∧ pair_q < 0.90 := by
  have ⟨_, _, ht1, ht2⟩ := pair_t_spec
  have hγ1 : (4 * 3.48 + 10) / 21 < pair_gamma := by unfold pair_gamma; linarith
  have hγ2 : pair_gamma < (4 * 3.49 + 10) / 21 := by unfold pair_gamma; linarith
  have hγ_pos : 0 < pair_gamma := by linarith
  have hbase_pos : 0 < pair_t / (4 * pair_gamma) := by positivity
  -- Raise both inequalities to the 5th power: `0.89^5 < (t / (4γ))^2 < 0.90^5`!
  have hratio_lb : (0.89 : ℝ) ^ 5 < (pair_t / (4 * pair_gamma)) ^ 2 := by
    have h1 : 3.48 / (4 * ((4 * 3.49 + 10) / 21)) < pair_t / (4 * pair_gamma) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h2 : (0.89 : ℝ) ^ 5 < (3.48 / (4 * ((4 * 3.49 + 10) / 21))) ^ 2 := by norm_num
    have h3 : (3.48 / (4 * ((4 * 3.49 + 10) / 21))) ^ 2 < (pair_t / (4 * pair_gamma)) ^ 2 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    linarith
  have hratio_ub : (pair_t / (4 * pair_gamma)) ^ 2 < (0.90 : ℝ) ^ 5 := by
    have h1 : pair_t / (4 * pair_gamma) < 3.49 / (4 * ((4 * 3.48 + 10) / 21)) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (3.49 / (4 * ((4 * 3.48 + 10) / 21))) ^ 2 < (0.90 : ℝ) ^ 5 := by norm_num
    have h3 : (pair_t / (4 * pair_gamma)) ^ 2 < (3.49 / (4 * ((4 * 3.48 + 10) / 21))) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    linarith
  have hq5 : pair_q ^ 5 = (pair_t / (4 * pair_gamma)) ^ 2 := by
    unfold pair_q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
    norm_num
  have hq_pos : 0 < pair_q := Real.rpow_pos_of_pos hbase_pos _
  constructor
  · by_contra hle; push_neg at hle
    have : pair_q ^ 5 ≤ (0.89 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hq_pos) hle 5
    linarith
  · by_contra hge; push_neg at hge
    have : (0.90 : ℝ) ^ 5 ≤ pair_q ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
    linarith

/-- Explicit isolated-pair output weights `z = (qt, qα, qγ, q, 1, 1, ...)`. -/
noncomputable def z_pair : ℕ → ℝ
  | 0 => 0
  | 1 => pair_q * pair_t
  | 2 => pair_q * pair_alpha
  | 3 => pair_q * pair_gamma
  | 4 => pair_q
  | _ + 5 => 1

/-- Explicit isolated-pair input weights `w` from `eq:pair_inv`. -/
noncomputable def w_pair : ℕ → ℝ
  | 0 => 0
  | 1 => 3 * z_pair 1 - 2 * z_pair 2
  | d + 2 => 5 * z_pair (d + 2) - 2 * z_pair (d + 1) - 2 * z_pair (d + 3)

lemma w_pair_values :
    w_pair 1 > 6 ∧ w_pair 2 = 0 ∧ w_pair 3 = 0 ∧ w_pair 4 > 0.4 ∧
    w_pair 5 = 3 - 2 * pair_q ∧ w_pair 5 > 1 ∧ ∀ d, 6 ≤ d → w_pair d = 1 := by
  have ⟨_, _, ht1, ht2⟩ := pair_t_spec
  have ⟨hq1, hq2⟩ := pair_q_bounds
  have hw2 : w_pair 2 = 0 := by
    unfold w_pair z_pair pair_alpha pair_gamma; ring
  have hw3 : w_pair 3 = 0 := by
    unfold w_pair z_pair pair_alpha pair_gamma; ring
  have hw5 : w_pair 5 = 3 - 2 * pair_q := by
    unfold w_pair z_pair; ring
  have hw1 : w_pair 1 > 6 := by
    have : w_pair 1 = pair_q * (43 * pair_t - 8) / 21 := by
      unfold w_pair z_pair pair_alpha; ring
    rw [this]; nlinarith
  have hw4 : w_pair 4 > 0.4 := by
    have : w_pair 4 = pair_q * (85 - 8 * pair_t) / 21 - 2 := by
      unfold w_pair z_pair pair_gamma; ring
    rw [this]; nlinarith
  have hw6 : ∀ d, 6 ≤ d → w_pair d = 1 := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 6 := ⟨d - 6, by omega⟩
    unfold w_pair z_pair; ring
  exact ⟨hw1, hw2, hw3, hw4, hw5, by linarith, hw6⟩

lemma K2_w_pair_eq_z_pair : ∀ d, 1 ≤ d → K2 w_pair d = z_pair d := by
  -- Define `g_pair` by `g 1 = z 1`, `g d = 2 z d - z (d - 1)` for `d ≥ 2`, and check `A2 w_pair = g_pair` and `T2 g_pair = z_pair`!
  let g_pair : ℕ → ℝ := fun d =>
    match d with
    | 0 => 0
    | 1 => z_pair 1
    | m + 2 => 2 * z_pair (m + 2) - z_pair (m + 1)
  have hg_const : ∀ d, 6 ≤ d → g_pair d = 1 := by
    intro d hd; obtain ⟨m, rfl⟩ : ∃ m, d = m + 6 := ⟨d - 6, by omega⟩
    simp [g_pair, z_pair]; ring
  have hw_from_g : ∀ d, 1 ≤ d → w_pair d = 2 * g_pair d - g_pair (d + 1) := by
    intro d hd
    match d with
    | 0 => omega
    | 1 => simp [w_pair, g_pair]; ring
    | m + 2 => simp [w_pair, g_pair]; ring
  have hA2 : ∀ i, 1 ≤ i → A2 w_pair i = g_pair i := by
    intro i hi
    -- Since `w_pair d = 1` for `d ≥ 6` and `g_pair d = 1` for `d ≥ 6`, check `i ≥ 6` first, then downwards `5, 4, 3, 2, 1`!
    have hge6 : ∀ j, 6 ≤ j → A2 w_pair j = g_pair j := by
      intro j hj
      rw [hg_const j hj]
      unfold A2; rw [if_neg (by omega)]
      have h1 : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1) * w_pair (j + r)) =
          fun r => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        funext r
        rw [w_pair_values.2.2.2.2.2.2 (j + r) (by omega), mul_one, pow_succ]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hstep : ∀ j, 1 ≤ j → A2 w_pair (j + 1) = g_pair (j + 1) → A2 w_pair j = g_pair j := by
      intro j hj hnext
      have hw_bdd : ∃ B, ∀ n, |w_pair n| ≤ B := by
        refine ⟨max (max (|w_pair 0|) (|w_pair 1|)) (max (max (|w_pair 2|) (|w_pair 3|))
          (max (max (|w_pair 4|) (|w_pair 5|)) 1)), fun n => ?_⟩
        by_cases h6 : 6 ≤ n
        · rw [w_pair_values.2.2.2.2.2.2 n h6, abs_one]
          exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
      have hinv := A2_inv hw_bdd hj
      have hg := hw_from_g j hj
      linarith
    by_cases h6 : 6 ≤ i
    · exact hge6 i h6
    · have h5 := hstep 5 (by omega) (hge6 6 le_rfl)
      have h4 := hstep 4 (by omega) h5
      have h3 := hstep 3 (by omega) h4
      have h2 := hstep 2 (by omega) h3
      have h1 := hstep 1 (by omega) h2
      interval_cases i <;> assumption
  intro d hd
  unfold K2
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; simpa [T2, g_pair] using hA2 1 le_rfl
    · have hd1 : 1 ≤ d := by omega
      have hstep : T2 (A2 w_pair) (d + 1) = (T2 (A2 w_pair) d + A2 w_pair (d + 1)) / 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩; rfl
      rw [hstep, ih hd1, hA2 (d + 1) (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      simp [g_pair]

/-- **Proposition 1 (`prop:pair`):** `w_pair` is the UNIQUE eventually-1 nonnegative solution
of the pair KKT system (`eq:pair_kkt`), with explicit multiplier values and bounds. -/
theorem prop_isolated_pair :
    IsPairKKTSolution w_pair ∧
    pairMult z_pair 1 = 0 ∧
    pairMult z_pair 2 = 1 - (1 / 2 : ℝ) * log2 (z_pair 1) ∧
    0 < pairMult z_pair 2 ∧
    pairMult z_pair 3 = -(1 / 2 : ℝ) * log2 pair_q ∧
    0 < pairMult z_pair 3 ∧
    (∀ d, 4 ≤ d → pairMult z_pair d = 0) ∧
    (∀ w' : ℕ → ℝ, IsPairKKTSolution w' → ∀ d, 1 ≤ d → w' d = w_pair d) := by
  have ⟨ht_pos, ht_root, ht1, ht2⟩ := pair_t_spec
  have ⟨hq1, hq2⟩ := pair_q_bounds
  have hα_pos : 0 < pair_alpha := by unfold pair_alpha; linarith
  have hγ_pos : 0 < pair_gamma := by unfold pair_gamma; linarith
  have hq_pos : 0 < pair_q := by linarith
  have hz_pos : ∀ d, 1 ≤ d → 0 < z_pair d := by
    intro d hd
    match d with
    | 0 => omega
    | 1 => exact mul_pos hq_pos ht_pos
    | 2 => exact mul_pos hq_pos hα_pos
    | 3 => exact mul_pos hq_pos hγ_pos
    | 4 => exact hq_pos
    | _ + 5 => norm_num [z_pair]
  -- Define `η_j = log2 (z_pair j) - 2 * 1_{j=1}`
  let η : ℕ → ℝ := fun j => log2 (z_pair j) - (if j = 1 then 2 else 0)
  have hη_ge5 : ∀ j, 5 ≤ j → η j = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 5 := ⟨j - 5, by omega⟩
    simp [η, z_pair, log2]
  -- Algebraic identities from `pair_q` and `pair_t`:
  -- (1) `-2 η_1 + 2 η_3 + 5 η_4 = 0`
  have hrel1 : -2 * η 1 + 2 * η 3 + 5 * η 4 = 0 := by
    have hq5 : pair_q ^ 5 = (pair_t / (4 * pair_gamma)) ^ 2 := by
      unfold pair_q
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlog : Real.log (pair_q ^ 5) = Real.log ((pair_t / (4 * pair_gamma)) ^ 2) := congrArg Real.log hq5
    rw [Real.log_pow, Real.log_pow, Real.log_div (ne_of_gt ht_pos) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hγ_pos)] at hlog
    push_cast at hlog
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at hlog
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [η, z_pair, ↓reduceIte, show (3 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 1 by omega, sub_zero]
    unfold log2
    rw [Real.log_mul (ne_of_gt hq_pos) (ne_of_gt ht_pos),
        Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hγ_pos)]
    field_simp [hlog2_ne]
    linarith
  -- (2) `8 η_1 + 4 η_2 + 2 η_3 + η_4 = 0`
  have hrel2 : 8 * η 1 + 4 * η 2 + 2 * η 3 + η 4 = 0 := by
    have hlog : Real.log (pairRootFn pair_t) = 0 := by rw [ht_root, Real.log_one]
    unfold pairRootFn at hlog
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_div (ne_of_gt ht_pos) (by norm_num),
        Real.log_div (by linarith) (by linarith)] at hlog
    have hα_eq : 10 * pair_t + 4 = 21 * pair_alpha := by unfold pair_alpha; ring
    have hγ_eq : 4 * pair_t + 10 = 21 * pair_gamma := by unfold pair_gamma; ring
    rw [hα_eq, hγ_eq, Real.log_mul (by norm_num) (ne_of_gt hα_pos),
        Real.log_mul (by norm_num) (ne_of_gt hγ_pos)] at hlog
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at hlog
    -- Also use `hrel1` to eliminate `log q`: `5 log q = 2 log t - 4 log 2 - 2 log γ`
    have hq5 : pair_q ^ 5 = (pair_t / (4 * pair_gamma)) ^ 2 := by
      unfold pair_q
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlogq : Real.log (pair_q ^ 5) = Real.log ((pair_t / (4 * pair_gamma)) ^ 2) := congrArg Real.log hq5
    rw [Real.log_pow, Real.log_pow, Real.log_div (ne_of_gt ht_pos) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hγ_pos), hlog4] at hlogq
    push_cast at hlog hlogq
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [η, z_pair, ↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 1 by omega, sub_zero]
    unfold log2
    rw [Real.log_mul (ne_of_gt hq_pos) (ne_of_gt ht_pos),
        Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hα_pos),
        Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hγ_pos)]
    field_simp [hlog2_ne]
    linarith
  -- Compute `pairMult z_pair d = K2 η d` for all `d ≥ 1`!
  have hmult_eq : ∀ d, 1 ≤ d → pairMult z_pair d = K2 η d := by
    intro d hd
    have hlog_bdd : ∃ B, ∀ n, |log2 (z_pair n)| ≤ B := by
      refine ⟨max (max (|log2 (z_pair 0)|) (|log2 (z_pair 1)|))
        (max (max (|log2 (z_pair 2)|) (|log2 (z_pair 3)|)) (max (|log2 (z_pair 4)|) 1)), fun n => ?_⟩
      by_cases h5 : 5 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        simp [z_pair, log2]
      · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
    have hδ_bdd : ∃ B, ∀ n, |-2 * (if n = 1 then (1 : ℝ) else 0)| ≤ B :=
      ⟨2, fun n => by split_ifs <;> norm_num⟩
    have hη_eq : η = fun n => log2 (z_pair n) + (-2 * (if n = 1 then (1 : ℝ) else 0)) := by
      funext n; simp only [η]; split_ifs <;> ring
    rw [hη_eq, K2_add hlog_bdd hδ_bdd d, K2_smul (-2), K2_delta1 hd]
    unfold pairMult
    have hpow : -2 * (1 / 2 : ℝ) ^ d = -((1 / 2 : ℝ) ^ (d - 1)) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    linarith
  -- Compute `A2 η i` explicitly for all `i ≥ 1`
  have hAη_ge5 : ∀ i, 5 ≤ i → A2 η i = 0 := by
    intro i hi; unfold A2; rw [if_neg (by omega)]
    rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * η (i + j)) = fun _ => 0 by
      funext j; rw [hη_ge5 (i + j) (by omega), mul_zero]]
    exact tsum_zero
  have hAη4 : A2 η 4 = (1 / 2 : ℝ) * η 4 := by
    unfold A2; rw [if_neg (by omega), tsum_eq_single 0]
    · simp
    · intro j hj; rw [hη_ge5 (4 + j) (by omega), mul_zero]
  have hAη3 : A2 η 3 = (1 / 2 : ℝ) * η 3 + (1 / 4 : ℝ) * η 4 := by
    have hbdd : ∃ B, ∀ n, |η n| ≤ B := by
      refine ⟨max (max (|η 0|) (|η 1|)) (max (max (|η 2|) (|η 3|)) (max (|η 4|) 1)), fun n => ?_⟩
      by_cases h5 : 5 ≤ n
      · rw [hη_ge5 n h5, abs_zero]
        exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
    have hinv := A2_inv hbdd (i := 3) (by omega)
    rw [hAη4] at hinv; linarith
  have hAη2 : A2 η 2 = -η 1 := by
    have hbdd : ∃ B, ∀ n, |η n| ≤ B := by
      refine ⟨max (max (|η 0|) (|η 1|)) (max (max (|η 2|) (|η 3|)) (max (|η 4|) 1)), fun n => ?_⟩
      by_cases h5 : 5 ≤ n
      · rw [hη_ge5 n h5, abs_zero]
        exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
    have hinv := A2_inv hbdd (i := 2) (by omega)
    rw [hAη3] at hinv; linarith
  have hAη1 : A2 η 1 = 0 := by
    have hbdd : ∃ B, ∀ n, |η n| ≤ B := by
      refine ⟨max (max (|η 0|) (|η 1|)) (max (max (|η 2|) (|η 3|)) (max (|η 4|) 1)), fun n => ?_⟩
      by_cases h5 : 5 ≤ n
      · rw [hη_ge5 n h5, abs_zero]
        exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
    have hinv := A2_inv hbdd (i := 1) le_rfl
    rw [hAη2] at hinv; linarith
  have hm1 : pairMult z_pair 1 = 0 := by rw [hmult_eq 1 le_rfl]; exact hAη1
  have hm2 : pairMult z_pair 2 = 1 - (1 / 2 : ℝ) * log2 (z_pair 1) := by
    rw [hmult_eq 2 (by omega)]
    change (A2 η 1 + A2 η 2) / 2 = _
    rw [hAη1, hAη2]; simp [η]; ring
  have hm3 : pairMult z_pair 3 = -(1 / 2 : ℝ) * log2 pair_q := by
    rw [hmult_eq 3 (by omega)]
    change ((A2 η 1 + A2 η 2) / 2 + A2 η 3) / 2 = _
    rw [hAη1, hAη2, hAη3]
    have : -(1 / 2 : ℝ) * η 4 = -(1 / 2 : ℝ) * log2 pair_q := by simp [η, z_pair]
    linarith
  have hm4 : pairMult z_pair 4 = 0 := by
    rw [hmult_eq 4 (by omega)]
    change (((A2 η 1 + A2 η 2) / 2 + A2 η 3) / 2 + A2 η 4) / 2 = 0
    rw [hAη1, hAη2, hAη3, hAη4]; linarith
  have hm_ge4 : ∀ d, 4 ≤ d → pairMult z_pair d = 0 := by
    intro d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 4 := ⟨d - 4, by omega⟩
    induction m with
    | zero => exact hm4
    | succ m ihm =>
      rw [show m + 1 + 4 = m + 5 by omega, hmult_eq (m + 5) (by omega)]
      change (K2 η (m + 4) + A2 η (m + 5)) / 2 = 0
      rw [← hmult_eq (m + 4) (by omega), ihm (by omega), hAη_ge5 (m + 5) (by omega)]
      ring
  have hm2_pos : 0 < pairMult z_pair 2 := by
    rw [hm2]
    have hz1_lt : z_pair 1 < 4 := by unfold z_pair; nlinarith
    have hz1_pos : 0 < z_pair 1 := hz_pos 1 le_rfl
    have hlog_lt : log2 (z_pair 1) < 2 := by
      unfold log2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [div_lt_iff₀ hlog2]
      have : Real.log (z_pair 1) < Real.log 4 := Real.log_lt_log hz1_pos hz1_lt
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      linarith
    linarith
  have hm3_pos : 0 < pairMult z_pair 3 := by
    rw [hm3]
    have hlog_neg : log2 pair_q < 0 := by
      unfold log2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact div_neg_of_neg_of_pos (Real.log_neg hq_pos (by linarith)) hlog2
    linarith
  -- Verify `IsPairKKTSolution w_pair`
  have hK2_eq : ∀ d, 1 ≤ d → pairMult (K2 w_pair) d = pairMult z_pair d := by
    intro d hd
    unfold pairMult
    congr 1
    have hA : ∀ i, 1 ≤ i → A2 (fun j => log2 (K2 w_pair j)) i = A2 (fun j => log2 (z_pair j)) i := by
      intro i hi; unfold A2; rw [if_neg (by omega), if_neg (by omega)]
      congr 1; funext j; dsimp only; rw [K2_w_pair_eq_z_pair (i + j) (by omega)]
    have hT : ∀ n, 1 ≤ n → T2 (A2 (fun j => log2 (K2 w_pair j))) n = T2 (A2 (fun j => log2 (z_pair j))) n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ihn =>
        by_cases hn0 : n = 0
        · subst hn0; exact hA 1 le_rfl
        · have hs : ∀ g : ℕ → ℝ, T2 g (n + 1) = (T2 g n + g (n + 1)) / 2 := by
            intro g; obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩; rfl
          rw [hs, hs, ihn (by omega), hA (n + 1) (by omega)]
    exact hT d hd
  have hsol : IsPairKKTSolution w_pair := by
    have ⟨hw1, hw2, hw3, hw4, hw5, hw5_gt, hw6⟩ := w_pair_values
    refine ⟨?_, ⟨5, fun d hd => hw6 d (by omega)⟩, fun d hd => by rw [K2_w_pair_eq_z_pair d hd]; exact hz_pos d hd, ?_, ?_⟩
    · intro d hd
      by_cases h6 : 6 ≤ d
      · rw [hw6 d h6]; norm_num
      · interval_cases d <;> linarith
    · intro d hd
      rw [hK2_eq d hd]
      by_cases h4 : 4 ≤ d
      · rw [hm_ge4 d h4]
      · interval_cases d <;> linarith
    · intro d hd
      rw [hK2_eq d hd]
      by_cases h4 : 4 ≤ d
      · rw [hm_ge4 d h4, mul_zero]
      · interval_cases d
        · rw [hm1, mul_zero]
        · rw [hw2, zero_mul]
        · rw [hw3, zero_mul]
  -- Uniqueness via monotonicity `⟨z - z', log z - log z'⟩ = 0`!
  have huniq : ∀ w' : ℕ → ℝ, IsPairKKTSolution w' → ∀ d, 1 ≤ d → w' d = w_pair d := by
    intro w' hw'
    obtain ⟨R', hR'⟩ := hw'.eventually_one
    let R := max R' 5
    let u : ℕ → ℝ := fun d => if 1 ≤ d then w' d - w_pair d else 0
    have hu_supp : ∀ d > R, u d = 0 := by
      intro d hd
      have h1 : 1 ≤ d := by omega
      simp only [u, h1, ↓reduceIte, hR' d (by omega), w_pair_values.2.2.2.2.2.2 d (by omega), sub_self]
    let z' := K2 w'
    have hlog_diff_bdd : ∃ B, ∀ n, |log2 (z' n) - log2 (z_pair n)| ≤ B := by
      -- Since `w'` and `w_pair` are eventually 1, `z' d = 1 + O(2^{-d})` and `z_pair d = 1` for `d ≥ 5`,
      -- and `z' d > 0` for all `d ≥ 1`, so `log2 (z' n) - log2 (z_pair n)` is bounded!
      -- Even simpler: `z' d ≥ (1 / 2)^(R' + 1)`? Actually, for `d > R'`, `A2 w' d = 1`, so `T2` is a convex combination of `z' R'` and `1`, hence `z' d ∈ [min(z' R', 1), max(z' R', 1)]`!
      have hA_one : ∀ d, R' < d → A2 w' d = 1 := by
        intro d hd; unfold A2; rw [if_neg (by omega)]
        have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * w' (d + j)) = fun j => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
          funext j; rw [hR' (d + j) (by omega), mul_one, pow_succ]; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have hz'_tail : ∀ m : ℕ, min (z' (R' + 1)) 1 ≤ z' (R' + 1 + m) ∧ z' (R' + 1 + m) ≤ max (z' (R' + 1)) 1 := by
        intro m
        induction m with
        | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
        | succ m ihm =>
          have hstep : z' (R' + 1 + (m + 1)) = (z' (R' + 1 + m) + A2 w' (R' + 1 + (m + 1))) / 2 := by
            obtain ⟨p, hp⟩ : ∃ p, R' + 1 + m = p + 1 := ⟨R' + m, by omega⟩
            show K2 w' (R' + 1 + (m + 1)) = (K2 w' (R' + 1 + m) + A2 w' (R' + 1 + (m + 1))) / 2
            rw [show R' + 1 + (m + 1) = (p + 1) + 1 by omega, hp]; rfl
          rw [hstep, hA_one (R' + 1 + (m + 1)) (by omega)]
          exact ⟨by linarith [ihm.1, min_le_right (z' (R' + 1)) 1],
                 by linarith [ihm.2, le_max_right (z' (R' + 1)) 1]⟩
      let lo := min (z' (R' + 1)) 1
      let hi := max (z' (R' + 1)) 1
      have hlo_pos : 0 < lo := lt_min (hw'.z_pos (R' + 1) (by omega)) one_pos
      have htail_bdd : ∀ d, R + 1 ≤ d → |log2 (z' d) - log2 (z_pair d)| ≤ max (|log2 lo|) (|log2 hi|) := by
        intro d hd
        have hd5 : 5 ≤ d := by omega
        obtain ⟨m, hm⟩ : ∃ m, d = R' + 1 + m := ⟨d - (R' + 1), by omega⟩
        have ⟨h1, h2⟩ := hz'_tail m
        rw [← hm] at h1 h2
        obtain ⟨p, hp⟩ : ∃ p, d = p + 5 := ⟨d - 5, by omega⟩
        have hz_one : log2 (z_pair d) = 0 := by rw [hp]; simp [z_pair, log2]
        rw [hz_one, sub_zero]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlb : log2 lo ≤ log2 (z' d) :=
          div_le_div_of_nonneg_right (Real.log_le_log hlo_pos h1) (le_of_lt hlog2)
        have hub : log2 (z' d) ≤ log2 hi :=
          div_le_div_of_nonneg_right (Real.log_le_log (hw'.z_pos d (by omega)) h2) (le_of_lt hlog2)
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (log2 lo), le_max_left (|log2 lo|) (|log2 hi|)]
        · linarith [le_abs_self (log2 hi), le_max_right (|log2 lo|) (|log2 hi|)]
      let finMax := (Finset.range (R + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun d => |log2 (z' d) - log2 (z_pair d)|)
      refine ⟨max finMax (max (|log2 lo|) (|log2 hi|)), fun d => ?_⟩
      by_cases hlt : d < R + 1
      · exact le_trans (Finset.le_sup' (fun d => |log2 (z' d) - log2 (z_pair d)|) (Finset.mem_range.mpr hlt))
          (le_max_left _ _)
      · exact le_trans (htail_bdd d (by omega)) (le_max_right _ _)
    -- Apply `K2_symm_fin` to `u` and `v = log2 z' - log2 z_pair`!
    have hsym := K2_symm_fin hu_supp hlog_diff_bdd
    -- LHS is `≤ 0` by KKT complementarity!
    have hLHS_nonpos : (∑ d ∈ Finset.Icc 1 R, u d * K2 (fun n => log2 (z' n) - log2 (z_pair n)) d) ≤ 0 := by
      refine Finset.sum_nonpos fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hK_sub : K2 (fun n => log2 (z' n) - log2 (z_pair n)) d =
          pairMult z' d - pairMult z_pair d := by
        have h1 : (fun n => log2 (z' n) - log2 (z_pair n)) = fun n => log2 (z' n) + (-1 * log2 (z_pair n)) := by
          funext n; ring
        have hbdd_z : ∃ B, ∀ n, |log2 (z_pair n)| ≤ B := by
          refine ⟨max (max (|log2 (z_pair 0)|) (|log2 (z_pair 1)|))
            (max (max (|log2 (z_pair 2)|) (|log2 (z_pair 3)|)) (max (|log2 (z_pair 4)|) 1)), fun n => ?_⟩
          by_cases h5 : 5 ≤ n
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
            simp [z_pair, log2]
          · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
        have hbdd_z' : ∃ B, ∀ n, |log2 (z' n)| ≤ B := by
          obtain ⟨B1, hB1⟩ := hlog_diff_bdd
          obtain ⟨B2, hB2⟩ := hbdd_z
          refine ⟨B1 + B2, fun n => ?_⟩
          calc |log2 (z' n)| = |(log2 (z' n) - log2 (z_pair n)) + log2 (z_pair n)| := by ring_nf
            _ ≤ |log2 (z' n) - log2 (z_pair n)| + |log2 (z_pair n)| := abs_add_le _ _
            _ ≤ B1 + B2 := add_le_add (hB1 n) (hB2 n)
        have hbdd_neg : ∃ B, ∀ n, |-1 * log2 (z_pair n)| ≤ B := by
          obtain ⟨B2, hB2⟩ := hbdd_z; exact ⟨B2, fun n => by simpa using hB2 n⟩
        rw [h1, K2_add hbdd_z' hbdd_neg d, K2_smul (-1)]
        unfold pairMult; ring
      rw [hK_sub]
      simp only [u, hd1, ↓reduceIte]
      have h1 := hw'.nonneg d hd1
      have h2 := hw'.mult_nonneg d hd1
      have h3 := hw'.comp d hd1
      have h4 := hsol.nonneg d hd1
      have h5 := hsol.mult_nonneg d hd1
      have h6 := hsol.comp d hd1
      rw [hK2_eq d hd1] at h5 h6
      have hexp : (w' d - w_pair d) * (pairMult z' d - pairMult z_pair d) =
          w' d * pairMult z' d - w' d * pairMult z_pair d - w_pair d * pairMult z' d + w_pair d * pairMult z_pair d := by ring
      rw [hexp, h3, h6]
      nlinarith
    -- RHS is `∑'_{d ≥ 1} (z' d - z_pair d) * (log2 (z' d) - log2 (z_pair d)) ≥ 0`!
    have hK2_u_eq : ∀ d, 1 ≤ d → K2 u d = z' d - z_pair d := by
      intro d hd
      have hbdd_w' : ∃ B, ∀ n, |w' n| ≤ B := by
        let finM := (Finset.range (R' + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun n => |w' n|)
        refine ⟨max finM 1, fun n => ?_⟩
        by_cases hlt : n < R' + 1
        · exact le_trans (Finset.le_sup' (fun n => |w' n|) (Finset.mem_range.mpr hlt)) (le_max_left _ _)
        · rw [hR' n (by omega), abs_one]; exact le_max_right _ _
      have hbdd_wp : ∃ B, ∀ n, |-1 * w_pair n| ≤ B := by
        refine ⟨max (max (|w_pair 0|) (|w_pair 1|)) (max (max (|w_pair 2|) (|w_pair 3|))
          (max (max (|w_pair 4|) (|w_pair 5|)) 1)), fun n => ?_⟩
        simp only [neg_mul, one_mul, abs_neg]
        by_cases h6 : 6 ≤ n
        · rw [w_pair_values.2.2.2.2.2.2 n h6, abs_one]
          exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
      have hA : ∀ i, 1 ≤ i → A2 u i = A2 (fun n => w' n + (-1 * w_pair n)) i := by
        intro i hi; unfold A2; rw [if_neg (by omega), if_neg (by omega)]
        congr 1; funext j; simp only [u, show 1 ≤ i + j by omega, ↓reduceIte]; ring
      have hT : ∀ n, 1 ≤ n → T2 (A2 u) n = T2 (A2 (fun m => w' m + (-1 * w_pair m))) n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          by_cases hn0 : n = 0
          · subst hn0; exact hA 1 le_rfl
          · have hs : ∀ g : ℕ → ℝ, T2 g (n + 1) = (T2 g n + g (n + 1)) / 2 := by
              intro g; obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩; rfl
            rw [hs, hs, ihn (by omega), hA (n + 1) (by omega)]
      calc K2 u d = K2 (fun m => w' m + (-1 * w_pair m)) d := hT d hd
        _ = K2 w' d + (-1) * K2 w_pair d := by rw [K2_add hbdd_w' hbdd_wp d, K2_smul (-1)]
        _ = z' d - z_pair d := by rw [K2_w_pair_eq_z_pair d hd]; ring
    have hterm_nn : ∀ d : ℕ, 0 ≤ (if 1 ≤ d then K2 u d * (log2 (z' d) - log2 (z_pair d)) else 0) := by
      intro d
      by_cases hd1 : 1 ≤ d
      · rw [if_pos hd1, hK2_u_eq d hd1]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rcases lt_trichotomy (z' d) (z_pair d) with hlt | heq | hgt
        · have hll : log2 (z' d) < log2 (z_pair d) :=
            div_lt_div_of_pos_right (Real.log_lt_log (hw'.z_pos d hd1) hlt) hlog2
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)) (sub_nonpos.mpr (le_of_lt hll))
        · rw [heq, sub_self, zero_mul]
        · have hll : log2 (z_pair d) < log2 (z' d) :=
            div_lt_div_of_pos_right (Real.log_lt_log (hz_pos d hd1) hgt) hlog2
          exact mul_nonneg (sub_nonneg.mpr (le_of_lt hgt)) (sub_nonneg.mpr (le_of_lt hll))
      · rw [if_neg hd1]
    -- Since the `tsum` is `≤ 0` and every term is `≥ 0`, every term is `0`, forcing `z' d = z_pair d`!
    have htsum_nonpos : (∑' d : ℕ, (if 1 ≤ d then K2 u d * (log2 (z' d) - log2 (z_pair d)) else 0)) ≤ 0 := by
      rw [← hsym]; exact hLHS_nonpos
    have hs_rhs : Summable (fun d : ℕ => if 1 ≤ d then K2 u d * (log2 (z' d) - log2 (z_pair d)) else 0) := by
      obtain ⟨B, hB⟩ := hlog_diff_bdd
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
      have hA_zero : ∀ k, R < k → A2 u k = 0 := by
        intro k hk; unfold A2; rw [if_neg (by omega)]
        rw [show (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * u (k + j)) = fun _ => 0 by
          funext j; rw [hu_supp (k + j) (by omega), mul_zero]]
        exact tsum_zero
      have htail : ∀ m : ℕ, K2 u (R + 1 + m) = (1 / 2 : ℝ) ^ m * K2 u (R + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          have hstep : K2 u (R + 1 + (m + 1)) = (K2 u (R + 1 + m) + A2 u (R + 1 + (m + 1))) / 2 := by
            obtain ⟨p, hp⟩ : ∃ p, R + 1 + m = p + 1 := ⟨R + m, by omega⟩
            show K2 u (R + 1 + (m + 1)) = (K2 u (R + 1 + m) + A2 u (R + 1 + (m + 1))) / 2
            rw [show R + 1 + (m + 1) = (p + 1) + 1 by omega, hp]; rfl
          rw [hstep, ihm, hA_zero (R + 1 + (m + 1)) (by omega), pow_succ]; ring
      rw [← summable_nat_add_iff (R + 1)]
      have hgeom : Summable (fun m : ℕ => (|K2 u (R + 1)| * B) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine Summable.of_norm_bounded hgeom fun m => ?_
      rw [Real.norm_eq_abs, if_pos (by omega), Nat.add_comm m (R + 1), htail m, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)]
      calc (1 / 2 : ℝ) ^ m * |K2 u (R + 1)| * |log2 (z' (R + 1 + m)) - log2 (z_pair (R + 1 + m))|
          ≤ (1 / 2 : ℝ) ^ m * |K2 u (R + 1)| * B :=
            mul_le_mul_of_nonneg_left (hB (R + 1 + m)) (by positivity)
        _ = (|K2 u (R + 1)| * B) * (1 / 2 : ℝ) ^ m := by ring
    have hz_eq : ∀ d, 1 ≤ d → z' d = z_pair d := by
      intro d hd
      have hle := hs_rhs.le_tsum d (fun n _ => hterm_nn n)
      have hzero : K2 u d * (log2 (z' d) - log2 (z_pair d)) = 0 := by
        have h1 : (if 1 ≤ d then K2 u d * (log2 (z' d) - log2 (z_pair d)) else 0) ≤ 0 :=
          le_trans hle htsum_nonpos
        have h2 := hterm_nn d
        rw [if_pos hd] at h1 h2
        linarith
      rw [hK2_u_eq d hd] at hzero
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rcases lt_trichotomy (z' d) (z_pair d) with hlt | heq | hgt
      · have hll : log2 (z' d) < log2 (z_pair d) :=
          div_lt_div_of_pos_right (Real.log_lt_log (hw'.z_pos d hd) hlt) hlog2
        have hpos : 0 < (z' d - z_pair d) * (log2 (z' d) - log2 (z_pair d)) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hll)
        linarith
      · exact heq
      · have hll : log2 (z_pair d) < log2 (z' d) :=
          div_lt_div_of_pos_right (Real.log_lt_log (hz_pos d hd) hgt) hlog2
        have hpos : 0 < (z' d - z_pair d) * (log2 (z' d) - log2 (z_pair d)) :=
          mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hll)
        linarith
    -- Apply `K2_inverse` to `w'` and `w_pair`!
    have hbdd_w' : ∃ B, ∀ n, |w' n| ≤ B := by
      let finM := (Finset.range (R' + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun n => |w' n|)
      refine ⟨max finM 1, fun n => ?_⟩
      by_cases hlt : n < R' + 1
      · exact le_trans (Finset.le_sup' (fun n => |w' n|) (Finset.mem_range.mpr hlt)) (le_max_left _ _)
      · rw [hR' n (by omega), abs_one]; exact le_max_right _ _
    have hbdd_wp : ∃ B, ∀ n, |w_pair n| ≤ B := by
      refine ⟨max (max (|w_pair 0|) (|w_pair 1|)) (max (max (|w_pair 2|) (|w_pair 3|))
        (max (max (|w_pair 4|) (|w_pair 5|)) 1)), fun n => ?_⟩
      by_cases h6 : 6 ≤ n
      · rw [w_pair_values.2.2.2.2.2.2 n h6, abs_one]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · interval_cases n <;> simp only [le_max_iff, le_refl, true_or, or_true]
    have hinv' := K2_inverse hbdd_w'
    have hinvp := K2_inverse hbdd_wp
    intro d hd
    by_cases hd1 : d = 1
    · subst hd1
      rw [hinv'.1, hinvp.1, K2_w_pair_eq_z_pair 1 le_rfl, K2_w_pair_eq_z_pair 2 (by omega)]
      have h1 := hz_eq 1 le_rfl
      have h2 := hz_eq 2 (by omega)
      change 3 * z' 1 - 2 * z' 2 = 3 * z_pair 1 - 2 * z_pair 2
      rw [h1, h2]
    · have hd2 : 2 ≤ d := by omega
      rw [hinv'.2 d hd2, hinvp.2 d hd2,
          K2_w_pair_eq_z_pair d (by omega), K2_w_pair_eq_z_pair (d - 1) (by omega),
          K2_w_pair_eq_z_pair (d + 1) (by omega)]
      change 5 * z' d - 2 * z' (d - 1) - 2 * z' (d + 1) =
        5 * z_pair d - 2 * z_pair (d - 1) - 2 * z_pair (d + 1)
      rw [hz_eq d (by omega), hz_eq (d - 1) (by omega), hz_eq (d + 1) (by omega)]
  exact ⟨hsol, hm1, hm2, hm2_pos, hm3, hm3_pos, hm_ge4, huniq⟩

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
