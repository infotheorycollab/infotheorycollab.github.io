import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Theorem 1: The Optimal Weighted Plotkin Bound

Proves Theorem 1 (`thm:lower`) of `paper/hamming-weight-square-root/main.tex`:
For positive integers `t, T` with `s = √(t / T)` and `k ≥ π T s`:
1. `B_T(k, t) ≥ 4t - π T s - 2T` (and hence `r_T(k, t) ≥ 4t - π T s - 2T`).
2. For `s ≥ 3` (uniformly over all `k`), `B_T(k, t) ≤ 4t - π T s + (4π + 3) T`.
3. Consequently, as `s → ∞` uniformly in `k ≥ π T s`, `B_T(k, t) = 4t - π T s + O(T)`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-! ### 1. Discrete Layer-Cake Identity -/

/-- For any finite probability vector `p` on `Fin (N + 1)` with cumulative sums
    `P(m) = ∑_{i ≤ m} p_i`, we have
    `∑_{i, j} p_i p_j |i - j| = 2 ∑_{m=0}^{N-1} P(m) (1 - P(m))`. -/
theorem sum_abs_sub_eq_two_sum_cdf {N : ℕ} (p : Fin (N + 1) → ℝ)
    (hsum : ∑ i : Fin (N + 1), p i = 1) :
    let P : ℕ → ℝ := fun m => ∑ i : Fin (N + 1), if i.val ≤ m then p i else 0
    ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)| =
      2 * ∑ m ∈ Finset.range N, P m * (1 - P m) := by
  intro P
  -- Step 1: Express `|i - j|` as a sum of indicators over `m ∈ range N`.
  have habs : ∀ i j : Fin (N + 1),
      |(i.val : ℝ) - (j.val : ℝ)| =
        ∑ m ∈ Finset.range N,
          ((if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
           (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) := by
    intro i j
    rw [Finset.sum_add_distrib]
    have hcount : ∀ a b : ℕ, a ≤ N → b ≤ N →
        (∑ m ∈ Finset.range N, if a ≤ m ∧ m < b then (1 : ℝ) else 0) = ((b - a : ℕ) : ℝ) := by
      intro a b _ hb
      rw [Finset.sum_boole]
      have hfilt : (Finset.range N).filter (fun m => a ≤ m ∧ m < b) = Finset.Ico a b := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le h2 hb, h1, h2⟩
      rw [hfilt, Nat.card_Ico]
    have hi : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ N := Nat.lt_succ_iff.mp j.isLt
    rw [hcount i.val j.val hi hj, hcount j.val i.val hj hi]
    rcases le_total i.val j.val with h | h
    · have h0 : i.val - j.val = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, add_zero, Nat.cast_sub h]
      rw [abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr h])]
      ring
    · have h0 : j.val - i.val = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero, zero_add, Nat.cast_sub h]
      rw [abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr h])]
  -- Swap the sum over `m` to the outside.
  calc ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)|
      = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ∑ m ∈ Finset.range N,
          p i * p j * ((if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
            (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [habs i j, Finset.mul_sum]
    _ = ∑ i : Fin (N + 1), ∑ m ∈ Finset.range N, ∑ j : Fin (N + 1),
          p i * p j * ((if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
            (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_comm
    _ = ∑ m ∈ Finset.range N, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          p i * p j * ((if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
            (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = ∑ m ∈ Finset.range N, (2 * (P m * (1 - P m))) := by
        apply Finset.sum_congr rfl; intro m _
        have hcomp : (∑ j : Fin (N + 1), if m < j.val then p j else 0) = 1 - P m := by
          have hadd : P m + (∑ j : Fin (N + 1), if m < j.val then p j else 0) =
              ∑ j : Fin (N + 1), p j := by
            dsimp [P]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            by_cases hle : j.val ≤ m
            · have hlt : ¬ m < j.val := not_lt.mpr hle
              simp [hle, hlt]
            · have hlt : m < j.val := lt_of_not_ge hle
              simp [hle, hlt]
          linarith [hsum]
        have hterm1 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            p i * p j * (if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0)) = P m * (1 - P m) := by
          have hsplit : ∀ i j : Fin (N + 1),
              p i * p j * (if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) =
              (if i.val ≤ m then p i else 0) * (if m < j.val then p j else 0) := by
            intro i j
            by_cases h1 : i.val ≤ m <;> by_cases h2 : m < j.val <;> simp [h1, h2]
          simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hcomp]
        have hterm2 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            p i * p j * (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) = P m * (1 - P m) := by
          rw [Finset.sum_comm]
          have hswap : ∀ i j : Fin (N + 1),
              p j * p i * (if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) =
              p i * p j * (if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) := fun i j => by ring
          simp_rw [hswap]
          exact hterm1
        have hdist : ∀ i j : Fin (N + 1),
            p i * p j * ((if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
              (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0)) =
            p i * p j * (if i.val ≤ m ∧ m < j.val then (1 : ℝ) else 0) +
            p i * p j * (if j.val ≤ m ∧ m < i.val then (1 : ℝ) else 0) := fun _ _ => mul_add _ _ _
        simp_rw [hdist, Finset.sum_add_distrib]
        rw [hterm1, hterm2]
        ring
    _ = 2 * ∑ m ∈ Finset.range N, P m * (1 - P m) := (Finset.mul_sum _ _ _).symm

/-! ### 2. Sine Density Helpers for Part 1 (Lower Bound on `B_T`) -/

private def sineF (x : ℝ) : ℝ := (1 - Real.cos x) / 2

private def sineG (x : ℝ) : ℝ := (x / 2 - Real.sin (2 * x) / 4) / 4

private lemma hasDerivAt_sineF (x : ℝ) :
    HasDerivAt sineF (Real.sin x / 2) x := by
  unfold sineF
  have h1 : HasDerivAt (fun t => 1 - Real.cos t) (0 - (-Real.sin x)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
  have h2 := h1.div_const 2
  simpa [sub_neg_eq_add, zero_add] using h2

private lemma hasDerivAt_sineG (x : ℝ) :
    HasDerivAt sineG ((Real.sin x / 2) ^ 2) x := by
  unfold sineG
  have h1 : HasDerivAt (fun t => t / 2) (1 / 2 : ℝ) x := (hasDerivAt_id x).div_const 2
  have h2 : HasDerivAt (fun t => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h3 : HasDerivAt (fun t => Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x :=
    ((Real.hasDerivAt_sin (2 * x)).comp x h2).div_const 4
  have h4 := (h1.sub h3).div_const 4
  convert h4 using 1
  have hcos : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := Real.cos_two_mul' x
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith

/-- Cauchy–Schwarz on `[a, b]` for `f(x) = (1/2) sin x`:
    `(F(b) - F(a))^2 ≤ (b - a) * (G(b) - G(a))`. -/
private lemma sineF_sq_le_mul_sineG {a b : ℝ} (hab : a ≤ b) :
    (sineF b - sineF a) ^ 2 ≤ (b - a) * (sineG b - sineG a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let c : ℝ := (sineF b - sineF a) / (b - a)
    let Q : ℝ → ℝ := fun x => sineG x - 2 * c * sineF x + c ^ 2 * x
    have hderiv : ∀ x, HasDerivAt Q ((Real.sin x / 2 - c) ^ 2) x := by
      intro x
      have h1 := hasDerivAt_sineG x
      have h2 := (hasDerivAt_sineF x).const_mul (2 * c)
      have h3 : HasDerivAt (fun t => c ^ 2 * t) (c ^ 2 * 1) x :=
        (hasDerivAt_id x).const_mul (c ^ 2)
      convert (h1.sub h2).add h3 using 1
      ring
    have hmono : Monotone Q := monotone_of_deriv_nonneg
      (fun x => (hderiv x).differentiableAt)
      (fun x => by rw [(hderiv x).deriv]; exact sq_nonneg _)
    have hQaQb : Q a ≤ Q b := hmono hab
    have hdiff : 0 ≤ (sineG b - sineG a) - 2 * c * (sineF b - sineF a) + c ^ 2 * (b - a) := by
      dsimp [Q] at hQaQb; linarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    have hmul : 0 ≤ (b - a) * ((sineG b - sineG a) - 2 * c * (sineF b - sineF a) + c ^ 2 * (b - a)) :=
      mul_nonneg (le_of_lt hba) hdiff
    have hsimp : (b - a) * ((sineG b - sineG a) - 2 * c * (sineF b - sineF a) + c ^ 2 * (b - a)) =
        (b - a) * (sineG b - sineG a) - (sineF b - sineF a) ^ 2 := by
      dsimp [c]; field_simp [hba_ne]; ring
    linarith

/-- Monotonicity of `g(x) = (1/4) sin^2 x` on `[0, π/2]` and `[π/2, π]` gives Riemann sum bounds
    against `G(x)`. -/
private lemma sineG_sub_ge_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    (b - a) * (Real.sin a / 2) ^ 2 ≤ sineG b - sineG a := by
  let Q : ℝ → ℝ := fun x => sineG x - (Real.sin a / 2) ^ 2 * x
  have hderiv : ∀ x, HasDerivAt Q ((Real.sin x / 2) ^ 2 - (Real.sin a / 2) ^ 2) x := by
    intro x
    have h1 := hasDerivAt_sineG x
    have h2 : HasDerivAt (fun t => (Real.sin a / 2) ^ 2 * t) ((Real.sin a / 2) ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul _
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn Q (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      have hsin_le : Real.sin a ≤ Real.sin x :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hx.2 |>.trans hb)
          (le_of_lt hx.1)
      have hsin_nonneg : 0 ≤ Real.sin a :=
        Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
      nlinarith
  have hQaQb := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp [Q] at hQaQb; linarith

private lemma sineG_sub_ge_right {a b : ℝ} (ha : Real.pi / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    (b - a) * (Real.sin b / 2) ^ 2 ≤ sineG b - sineG a := by
  let Q : ℝ → ℝ := fun x => sineG x - (Real.sin b / 2) ^ 2 * x
  have hderiv : ∀ x, HasDerivAt Q ((Real.sin x / 2) ^ 2 - (Real.sin b / 2) ^ 2) x := by
    intro x
    have h1 := hasDerivAt_sineG x
    have h2 : HasDerivAt (fun t => (Real.sin b / 2) ^ 2 * t) ((Real.sin b / 2) ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul _
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn Q (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      -- On `[π/2, π]`, `sin x = sin (π - x)` and `0 ≤ π - b ≤ π - x ≤ π/2`.
      have hsin_le : Real.sin b ≤ Real.sin x := by
        rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [hx.1]) (by linarith [hx.2])
      have hsin_nonneg : 0 ≤ Real.sin b :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hb
      nlinarith
  have hQaQb := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  dsimp [Q] at hQaQb; linarith

private lemma sineF_mul_one_sub (x : ℝ) :
    sineF x * (1 - sineF x) = (Real.sin x / 2) ^ 2 := by
  unfold sineF
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith

private lemma sineG_zero : sineG 0 = 0 := by simp [sineG]

private lemma sineG_pi : sineG Real.pi = Real.pi / 8 := by
  unfold sineG
  have h : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  rw [h]; ring

private lemma sineG_mono : Monotone sineG := monotone_of_deriv_nonneg
  (fun x => (hasDerivAt_sineG x).differentiableAt)
  (fun x => by rw [(hasDerivAt_sineG x).deriv]; exact sq_nonneg _)

/-- Riemann sum bound for the discretized sine CDF:
    `∑_{m=0}^{N-1} F((m+1)/s) (1 - F((m+1)/s)) ≤ (π / 8) * s + 1 / 2`. -/
private lemma sine_cdf_sum_le {s : ℝ} (hs : 0 < s) (N : ℕ) (hN : (N : ℝ) ≤ Real.pi * s) :
    ∑ m ∈ Finset.range N, sineF (((m + 1 : ℕ) : ℝ) / s) * (1 - sineF (((m + 1 : ℕ) : ℝ) / s)) ≤
      (Real.pi / 8) * s + 1 / 2 := by
  simp_rw [sineF_mul_one_sub]
  -- Partition `range N` into three pieces:
  -- `L`: `(m + 2) / s ≤ π / 2` (left monotone intervals `[(m+1)/s, (m+2)/s] ⊆ [0, π/2]`)
  -- `R`: `π / 2 ≤ m / s` (right antitone intervals `[m/s, (m+1)/s] ⊆ [π/2, π]`)
  -- `M`: remaining middle indices (at most 2 indices, each term ≤ 1/4).
  let g : ℕ → ℝ := fun m => (Real.sin (((m + 1 : ℕ) : ℝ) / s) / 2) ^ 2
  let S_L : Finset ℕ := (Finset.range N).filter (fun m : ℕ => ((m + 2 : ℕ) : ℝ) / s ≤ Real.pi / 2)
  let S_R : Finset ℕ := (Finset.range N).filter (fun m : ℕ => Real.pi / 2 ≤ (m : ℝ) / s)
  let S_M : Finset ℕ := (Finset.range N).filter (fun m : ℕ =>
      ¬ (((m + 2 : ℕ) : ℝ) / s ≤ Real.pi / 2) ∧ ¬ (Real.pi / 2 ≤ (m : ℝ) / s))
  -- Disjointness and coverage:
  have hLR_disj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro m hmL hmR
    simp only [S_L, S_R, Finset.mem_filter] at hmL hmR
    have : (m : ℝ) / s < ((m + 2 : ℕ) : ℝ) / s := by
      apply div_lt_div_of_pos_right _ hs
      push_cast; linarith
    linarith
  have hsum_split : ∑ m ∈ Finset.range N, g m =
      (∑ m ∈ S_L, g m) + (∑ m ∈ S_R, g m) + (∑ m ∈ S_M, g m) := by
    have hunion : Finset.range N = (S_L ∪ S_R) ∪ S_M := by
      ext m
      simp only [S_L, S_R, S_M, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj_M : Disjoint (S_L ∪ S_R) S_M := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [S_L, S_R, S_M, Finset.mem_union, Finset.mem_filter] at h1 h2
      tauto
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_M, Finset.sum_union hLR_disj]
  -- Bound `S_L`: each `m ∈ S_L` satisfies `g m ≤ s * (G((m+2)/s) - G((m+1)/s))`.
  have hSL : ∑ m ∈ S_L, g m ≤ s * (sineG (Real.pi / 2) - sineG 0) := by
    have hstep : ∀ m ∈ S_L, g m ≤ s * (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) := by
      intro m hm
      simp only [S_L, Finset.mem_filter] at hm
      have hle_num : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h1 := sineG_sub_ge_left (by positivity)
        (div_le_div_of_nonneg_right hle_num (le_of_lt hs)) hm.2
      have hdiff : ((m + 2 : ℕ) : ℝ) / s - ((m + 1 : ℕ) : ℝ) / s = 1 / s := by
        have hcast1 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast1, hcast2]; field_simp [ne_of_gt hs]; ring
      rw [hdiff] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hs)
      have hsne : s ≠ 0 := ne_of_gt hs
      dsimp [g]
      calc (Real.sin (((m + 1 : ℕ) : ℝ) / s) / 2) ^ 2
          = s * (1 / s * (Real.sin (((m + 1 : ℕ) : ℝ) / s) / 2) ^ 2) := by field_simp [hsne]
        _ ≤ s * (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) := hmul
    by_cases hne : S_L.Nonempty
    · let K := S_L.max' hne
      have hsub : S_L ⊆ Finset.range (K + 1) := by
        intro m hm
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_L m hm))
      have hK_mem : K ∈ S_L := Finset.max'_mem S_L hne
      have hK_le : ((K + 2 : ℕ) : ℝ) / s ≤ Real.pi / 2 := (Finset.mem_filter.mp hK_mem).2
      have htel : ∑ m ∈ Finset.range (K + 1),
          (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) =
          sineG (((K + 2 : ℕ) : ℝ) / s) - sineG ((1 : ℝ) / s) := by
        have h := Finset.sum_range_sub (fun k : ℕ => sineG (((k + 1 : ℕ) : ℝ) / s)) (K + 1)
        have h0 : (((0 + 1 : ℕ) : ℝ) / s) = (1 : ℝ) / s := by norm_num
        rw [h0] at h
        exact h
      calc ∑ m ∈ S_L, g m
          ≤ ∑ m ∈ S_L, s * (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) :=
            Finset.sum_le_sum hstep
        _ ≤ ∑ m ∈ Finset.range (K + 1),
              s * (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro m _ _
            apply mul_nonneg (le_of_lt hs)
            exact sub_nonneg.mpr (sineG_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hs)))
        _ = s * ∑ m ∈ Finset.range (K + 1),
              (sineG (((m + 2 : ℕ) : ℝ) / s) - sineG (((m + 1 : ℕ) : ℝ) / s)) := by
            rw [← Finset.mul_sum]
        _ = s * (sineG (((K + 2 : ℕ) : ℝ) / s) - sineG ((1 : ℝ) / s)) := by rw [htel]
        _ ≤ s * (sineG (Real.pi / 2) - sineG 0) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hs)
            have h1 := sineG_mono hK_le
            have h2 := sineG_mono (show (0 : ℝ) ≤ (1 : ℝ) / s by positivity)
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      apply mul_nonneg (le_of_lt hs)
      exact sub_nonneg.mpr (sineG_mono (by positivity))
  -- Bound `S_R`: each `m ∈ S_R` satisfies `g m ≤ s * (G((m+1)/s) - G(m/s))`.
  have hSR : ∑ m ∈ S_R, g m ≤ s * (sineG Real.pi - sineG (Real.pi / 2)) := by
    have hstep : ∀ m ∈ S_R, g m ≤ s * (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) := by
      intro m hm
      simp only [S_R, Finset.mem_filter, Finset.mem_range] at hm
      have hm1_le : ((m + 1 : ℕ) : ℝ) / s ≤ Real.pi := by
        rw [div_le_iff₀ hs]
        have : (m + 1 : ℕ) ≤ N := hm.1
        have : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr this
        linarith
      have hle_num : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h1 := sineG_sub_ge_right hm.2
        (div_le_div_of_nonneg_right hle_num (le_of_lt hs)) hm1_le
      have hdiff : ((m + 1 : ℕ) : ℝ) / s - (m : ℝ) / s = 1 / s := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]; field_simp [ne_of_gt hs]; ring
      rw [hdiff] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hs)
      have hsne : s ≠ 0 := ne_of_gt hs
      dsimp [g]
      calc (Real.sin (((m + 1 : ℕ) : ℝ) / s) / 2) ^ 2
          = s * (1 / s * (Real.sin (((m + 1 : ℕ) : ℝ) / s) / 2) ^ 2) := by field_simp [hsne]
        _ ≤ s * (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) := hmul
    by_cases hne : S_R.Nonempty
    · let m₀ := S_R.min' hne
      have hm₀_mem : m₀ ∈ S_R := Finset.min'_mem S_R hne
      have hm₀_ge : Real.pi / 2 ≤ (m₀ : ℝ) / s := (Finset.mem_filter.mp hm₀_mem).2
      have hm₀_le : m₀ ≤ N := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm₀_mem).1)
      have hsub : S_R ⊆ Finset.Ico m₀ N := by
        intro m hm
        exact Finset.mem_Ico.mpr ⟨Finset.min'_le S_R m hm,
          Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩
      have htel : ∑ m ∈ Finset.Ico m₀ N,
          (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) =
          sineG ((N : ℝ) / s) - sineG ((m₀ : ℝ) / s) :=
        Finset.sum_Ico_sub (fun k : ℕ => sineG ((k : ℝ) / s)) hm₀_le
      calc ∑ m ∈ S_R, g m
          ≤ ∑ m ∈ S_R, s * (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) :=
            Finset.sum_le_sum hstep
        _ ≤ ∑ m ∈ Finset.Ico m₀ N,
              s * (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro m _ _
            apply mul_nonneg (le_of_lt hs)
            exact sub_nonneg.mpr (sineG_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hs)))
        _ = s * ∑ m ∈ Finset.Ico m₀ N,
              (sineG (((m + 1 : ℕ) : ℝ) / s) - sineG ((m : ℝ) / s)) := by
            rw [← Finset.mul_sum]
        _ = s * (sineG ((N : ℝ) / s) - sineG ((m₀ : ℝ) / s)) := by rw [htel]
        _ ≤ s * (sineG Real.pi - sineG (Real.pi / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hs)
            have h1 := sineG_mono ((div_le_iff₀ hs).mpr hN)
            have h2 := sineG_mono hm₀_ge
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      apply mul_nonneg (le_of_lt hs)
      exact sub_nonneg.mpr (sineG_mono (by linarith [Real.pi_pos]))
  -- Bound `S_M`: at most 2 elements, each `g m ≤ 1/4`.
  have hSM_card : S_M.card ≤ 2 := by
    by_cases hne : S_M.Nonempty
    · let a := S_M.min' hne
      have ha_mem : a ∈ S_M := Finset.min'_mem S_M hne
      have ha_gt : Real.pi / 2 < ((a + 2 : ℕ) : ℝ) / s :=
        lt_of_not_ge (Finset.mem_filter.mp ha_mem).2.1
      have hsub : S_M ⊆ {a, a + 1} := by
        intro m hm
        have hm_ge : a ≤ m := Finset.min'_le S_M m hm
        have hm_lt : (m : ℝ) / s < Real.pi / 2 :=
          lt_of_not_ge (Finset.mem_filter.mp hm).2.2
        have hlt_real : (m : ℝ) < ((a + 2 : ℕ) : ℝ) := by
          have : (m : ℝ) / s < ((a + 2 : ℕ) : ℝ) / s := lt_trans hm_lt ha_gt
          exact (div_lt_div_iff_of_pos_right hs).mp this
        have hlt_nat : m < a + 2 := by exact_mod_cast hlt_real
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc S_M.card ≤ ({a, a + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hSM : ∑ m ∈ S_M, g m ≤ 1 / 2 := by
    have hgle : ∀ m ∈ S_M, g m ≤ (1 / 4 : ℝ) := by
      intro m _
      dsimp [g]
      have hsin : |Real.sin (((m + 1 : ℕ) : ℝ) / s)| ≤ 1 := Real.abs_sin_le_one _
      have hsq : Real.sin (((m + 1 : ℕ) : ℝ) / s) ^ 2 ≤ 1 := by
        have hnn := abs_nonneg (Real.sin (((m + 1 : ℕ) : ℝ) / s))
        nlinarith [sq_abs (Real.sin (((m + 1 : ℕ) : ℝ) / s))]
      linarith
    calc ∑ m ∈ S_M, g m ≤ ∑ _m ∈ S_M, (1 / 4 : ℝ) := Finset.sum_le_sum hgle
      _ = (S_M.card : ℝ) * (1 / 4 : ℝ) := by simp
      _ ≤ (2 : ℝ) * (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hSM_card) (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [hsum_split]
  have hpi : s * (sineG (Real.pi / 2) - sineG 0) + s * (sineG Real.pi - sineG (Real.pi / 2)) =
      (Real.pi / 8) * s := by
    rw [sineG_zero, sineG_pi]; ring
  linarith

/-! ### 3. Theorem 1, Part 1: Lower Bound on `B_T(k, t)` -/

/-- **Theorem 1 (Lower Bound):** For `t, T ≥ 1`, `s = √(t / T)`, and `k ≥ π T s`,
    `B_T(k, t) ≥ 4t - π T s - 2T`. -/
theorem theorem1_lower {k t T : ℕ} (ht : 0 < t) (hT : 0 < T)
    (hk : Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) ≤ (k : ℝ)) :
    4 * (t : ℝ) - Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) - 2 * (T : ℝ) ≤
      plotkinBound k t T := by
  let s : ℝ := Real.sqrt ((t : ℝ) / (T : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ht_pos hT_pos)
  have hs_sq : s ^ 2 = (t : ℝ) / (T : ℝ) := Real.sq_sqrt (le_of_lt (div_pos ht_pos hT_pos))
  have ht_eq : (t : ℝ) = (T : ℝ) * s ^ 2 := by
    rw [hs_sq]; field_simp [ne_of_gt hT_pos]
  -- Number of bins `N = ⌊π s⌋`.
  let N : ℕ := Nat.floor (Real.pi * s)
  have hN_le : (N : ℝ) ≤ Real.pi * s := Nat.floor_le (by positivity)
  have hN_lt : Real.pi * s < ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one (Real.pi * s)
  -- Endpoints `a_i = i / s` for `0 ≤ i ≤ N` and `a_{N+1} = π`.
  let pt : ℕ → ℝ := fun i => if i ≤ N then (i : ℝ) / s else Real.pi
  have hpt_mono : ∀ i ≤ N, pt i ≤ pt (i + 1) := by
    intro i hi
    dsimp [pt]
    rw [if_pos hi]
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hs_pos)
    · exact (div_le_iff₀ hs_pos).mpr (le_trans (Nat.cast_le.mpr hi) hN_le)
  have hpt_step : ∀ i ≤ N, pt (i + 1) - pt i ≤ 1 / s := by
    intro i hi
    dsimp [pt]
    rw [if_pos hi]
    split_ifs with h1
    · push_cast; field_simp [ne_of_gt hs_pos]; linarith
    · have hi_eq : i = N := by omega
      subst hi_eq
      have : Real.pi * s - (N : ℝ) ≤ 1 := by
        have : Real.pi * s < (N : ℝ) + 1 := by exact_mod_cast hN_lt
        linarith
      rw [sub_le_iff_le_add]
      have : Real.pi ≤ ((N : ℝ) + 1) / s := (le_div_iff₀ hs_pos).mpr (by linarith)
      have hadd : 1 / s + (N : ℝ) / s = ((N : ℝ) + 1) / s := by ring
      linarith
  -- Discrete probabilities `p_i = F(pt(i+1)) - F(pt(i))` for `i : Fin (N + 1)`.
  let p : Fin (N + 1) → ℝ := fun i => sineF (pt (i.val + 1)) - sineF (pt i.val)
  have hp_nonneg : ∀ i : Fin (N + 1), 0 ≤ p i := by
    intro i
    dsimp [p]
    have hle : pt i.val ≤ pt (i.val + 1) := hpt_mono i.val (Nat.lt_succ_iff.mp i.isLt)
    have h0 : 0 ≤ pt i.val := by
      dsimp [pt]; split_ifs <;> positivity
    have hpi : pt (i.val + 1) ≤ Real.pi := by
      dsimp [pt]; split_ifs with h1
      · exact (div_le_iff₀ hs_pos).mpr (le_trans (Nat.cast_le.mpr h1) hN_le)
      · exact le_rfl
    -- `sineF` is monotone on `[0, π]`.
    have hFmono : MonotoneOn sineF (Set.Icc 0 Real.pi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      · exact fun x _ => (hasDerivAt_sineF x).continuousAt.continuousWithinAt
      · exact fun x _ => (hasDerivAt_sineF x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_sineF x).deriv]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx.1) (le_of_lt hx.2)) (by norm_num)
    exact sub_nonneg.mpr (hFmono ⟨h0, le_trans hle hpi⟩ ⟨le_trans h0 hle, hpi⟩ hle)
  have hp_sum : ∑ i : Fin (N + 1), p i = 1 := by
    dsimp [p]
    rw [Fin.sum_univ_eq_sum_range (fun i => sineF (pt (i + 1)) - sineF (pt i)) (N + 1)]
    rw [Finset.sum_range_sub (fun i => sineF (pt i)) (N + 1)]
    have hpt0 : pt 0 = 0 := by simp [pt]
    have hptN : pt (N + 1) = Real.pi := by
      dsimp [pt]; rw [if_neg (by omega)]
    rw [hpt0, hptN]
    simp [sineF]
  -- Bound `∑ p_i^2 ≤ π / (8 s)`.
  have hp_sq_sum : ∑ i : Fin (N + 1), p i ^ 2 ≤ Real.pi / (8 * s) := by
    calc ∑ i : Fin (N + 1), p i ^ 2
        ≤ ∑ i : Fin (N + 1), (1 / s) * (sineG (pt (i.val + 1)) - sineG (pt i.val)) := by
          apply Finset.sum_le_sum; intro i _
          have hi : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
          have h1 := sineF_sq_le_mul_sineG (hpt_mono i.val hi)
          have h2 := hpt_step i.val hi
          have hGnonneg : 0 ≤ sineG (pt (i.val + 1)) - sineG (pt i.val) :=
            sub_nonneg.mpr (sineG_mono (hpt_mono i.val hi))
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hGnonneg)
      _ = (1 / s) * ∑ i : Fin (N + 1), (sineG (pt (i.val + 1)) - sineG (pt i.val)) := by
          rw [← Finset.mul_sum]
      _ = (1 / s) * (sineG (pt (N + 1)) - sineG (pt 0)) := by
          have htel : ∑ i : Fin (N + 1), (sineG (pt (i.val + 1)) - sineG (pt i.val)) =
              sineG (pt (N + 1)) - sineG (pt 0) := by
            rw [Fin.sum_univ_eq_sum_range (fun i => sineG (pt (i + 1)) - sineG (pt i)) (N + 1)]
            exact Finset.sum_range_sub (fun i => sineG (pt i)) (N + 1)
          rw [htel]
      _ = Real.pi / (8 * s) := by
          have hpt0 : pt 0 = 0 := by simp [pt]
          have hptN : pt (N + 1) = Real.pi := by dsimp [pt]; rw [if_neg (by omega)]
          rw [hpt0, hptN, sineG_zero, sineG_pi]; ring
  -- Bound `∑ p_i p_j |i - j| ≤ (π / 4) s + 1`.
  have hp_dist_sum :
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)| ≤
        (Real.pi / 4) * s + 1 := by
    rw [sum_abs_sub_eq_two_sum_cdf p hp_sum]
    have hcdf : ∀ m ∈ Finset.range N,
        (∑ i : Fin (N + 1), if i.val ≤ m then p i else 0) = sineF (((m + 1 : ℕ) : ℝ) / s) := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ m then sineF (pt (i + 1)) - sineF (pt i) else 0) (N + 1)]
      have hfilt : (∑ i ∈ Finset.range (N + 1), if i ≤ m then sineF (pt (i + 1)) - sineF (pt i) else 0) =
          ∑ i ∈ Finset.range (m + 1), (sineF (pt (i + 1)) - sineF (pt i)) := by
        rw [← Finset.sum_filter]
        have heq : (Finset.range (N + 1)).filter (fun i => i ≤ m) = Finset.range (m + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [heq]
      rw [hfilt, Finset.sum_range_sub (fun i => sineF (pt i)) (m + 1)]
      have hpt0 : pt 0 = 0 := by simp [pt]
      have hptm : pt (m + 1) = ((m + 1 : ℕ) : ℝ) / s := by dsimp [pt]; rw [if_pos (by omega)]
      rw [hpt0, hptm]
      simp [sineF]
    have hsum_eq :
        ∑ m ∈ Finset.range N,
          (∑ i : Fin (N + 1), if i.val ≤ m then p i else 0) *
            (1 - ∑ i : Fin (N + 1), if i.val ≤ m then p i else 0) =
        ∑ m ∈ Finset.range N,
          sineF (((m + 1 : ℕ) : ℝ) / s) * (1 - sineF (((m + 1 : ℕ) : ℝ) / s)) :=
      Finset.sum_congr rfl (fun m hm => by rw [hcdf m hm])
    rw [hsum_eq]
    have h1 := sine_cdf_sum_le hs_pos N hN_le
    linarith
  -- Construct distribution `μ` on `Fin k → Bool` supported on nested representatives `1^{Ti} 0^{k-Ti}`.
  have hTN_le_k : T * N ≤ k := by
    have h1 : (T : ℝ) * (N : ℝ) ≤ (k : ℝ) := by
      calc (T : ℝ) * (N : ℝ) ≤ (T : ℝ) * (Real.pi * s) :=
            mul_le_mul_of_nonneg_left hN_le (le_of_lt hT_pos)
        _ = Real.pi * (T : ℝ) * s := by ring
        _ ≤ (k : ℝ) := hk
    exact_mod_cast h1
  let rep : Fin (N + 1) → (Fin k → Bool) := fun i => nestedRep k (T * i.val)
  have hrep_wt : ∀ i : Fin (N + 1), hammingWt (rep i) = T * i.val := fun i =>
    hammingWt_nestedRep (le_trans (Nat.mul_le_mul_left T (Nat.lt_succ_iff.mp i.isLt)) hTN_le_k)
  have hrep_bin : ∀ i : Fin (N + 1), binnedWt T (rep i) = i.val := fun i => by
    unfold binnedWt; rw [hrep_wt i, Nat.mul_div_cancel_left _ hT]
  have hrep_inj : Function.Injective rep := by
    intro i j hij
    have := congrArg (binnedWt T) hij
    rw [hrep_bin i, hrep_bin j] at this
    exact Fin.ext this
  let μ : (Fin k → Bool) → ℝ := fun u =>
    ∑ i : Fin (N + 1), if u = rep i then p i else 0
  have hμ_prob : IsProbDist μ := by
    refine ⟨?_, ?_⟩
    · intro u
      apply Finset.sum_nonneg; intro i _
      split_ifs
      · exact hp_nonneg i
      · exact le_rfl
    · dsimp [μ]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin (N + 1),
          (∑ u : Fin k → Bool, if u = rep i then p i else 0) = p i := fun i => by simp
      simp_rw [hinner]
      exact hp_sum
  -- Evaluate `weightedPlotkinObj t T μ` on `rep`.
  have hobj_eq : weightedPlotkinObj t T μ =
      2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        p i * p j * (demandT t T (rep i) (rep j) : ℝ) := by
    unfold weightedPlotkinObj
    congr 1
    have hinner : ∀ u : Fin k → Bool,
        ∑ v : Fin k → Bool, μ u * μ v * (demandT t T u v : ℝ) =
        ∑ j : Fin (N + 1), μ u * p j * (demandT t T u (rep j) : ℝ) := by
      intro u
      calc ∑ v : Fin k → Bool, μ u * μ v * (demandT t T u v : ℝ)
          = ∑ v : Fin k → Bool, ∑ j : Fin (N + 1),
              μ u * (if v = rep j then p j else 0) * (demandT t T u v : ℝ) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [μ]
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ j : Fin (N + 1), ∑ v : Fin k → Bool,
              μ u * (if v = rep j then p j else 0) * (demandT t T u v : ℝ) := Finset.sum_comm
        _ = ∑ j : Fin (N + 1), μ u * p j * (demandT t T u (rep j) : ℝ) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single (rep j)]
            · simp
            · intro v _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (N + 1), ∑ u : Fin k → Bool, μ u * p j * (demandT t T u (rep j) : ℝ)
        = ∑ j : Fin (N + 1), ∑ u : Fin k → Bool, ∑ i : Fin (N + 1),
            (if u = rep i then p i else 0) * p j * (demandT t T u (rep j) : ℝ) := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro u _
          dsimp [μ]
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), ∑ u : Fin k → Bool,
            (if u = rep i then p i else 0) * p j * (demandT t T u (rep j) : ℝ) := by
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = ∑ j : Fin (N + 1), ∑ i : Fin (N + 1),
            p i * p j * (demandT t T (rep i) (rep j) : ℝ) := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_eq_single (rep i)]
          · simp
          · intro u _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            p i * p j * (demandT t T (rep i) (rep j) : ℝ) := Finset.sum_comm
  -- Bound each `demandT t T (rep i) (rep j)` from below.
  have hdem_ge : ∀ i j : Fin (N + 1),
      (if i ≠ j then (2 * (t : ℝ) - (T : ℝ) * |(i.val : ℝ) - (j.val : ℝ)|) else 0) ≤
        (demandT t T (rep i) (rep j) : ℝ) := by
    intro i j
    unfold demandT
    rw [hrep_bin i, hrep_bin j]
    by_cases hij : i = j
    · subst hij; simp
    · have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_pos hij, if_pos hval_ne]
      have hdist : hammingDist (rep i) (rep j) = T * natDist i.val j.val := by
        dsimp [rep]
        rw [hammingDist_nestedRep
          (le_trans (Nat.mul_le_mul_left T (Nat.lt_succ_iff.mp i.isLt)) hTN_le_k)
          (le_trans (Nat.mul_le_mul_left T (Nat.lt_succ_iff.mp j.isLt)) hTN_le_k)]
        unfold natDist
        rcases le_total i.val j.val with h | h
        · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left T h),
            zero_add, zero_add, Nat.mul_sub_left_distrib]
        · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left T h),
            add_zero, add_zero, Nat.mul_sub_left_distrib]
      rw [hdist]
      have hnat_dist : (natDist i.val j.val : ℝ) = |(i.val : ℝ) - (j.val : ℝ)| := by
        unfold natDist
        rcases le_total i.val j.val with h | h
        · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
            abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr h])]; ring
        · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
            abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr h])]
      by_cases hle : T * natDist i.val j.val ≤ 2 * t + 1
      · rw [Nat.cast_sub hle]; push_cast; rw [hnat_dist]; linarith
      · have hgt : 2 * t + 1 < T * natDist i.val j.val := lt_of_not_ge hle
        have hgt_r : (2 * (t : ℝ) + 1) < (T : ℝ) * (natDist i.val j.val : ℝ) := by exact_mod_cast hgt
        rw [Nat.sub_eq_zero_of_le (le_of_lt hgt), Nat.cast_zero, hnat_dist] at *
        linarith
  have hplotkin_ge : weightedPlotkinObj t T μ ≤ plotkinBound k t T :=
    weightedPlotkinObj_le_plotkinBound μ hμ_prob
  have hlower :
      4 * (t : ℝ) * (1 - ∑ i : Fin (N + 1), p i ^ 2) -
        2 * (T : ℝ) * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)| ≤
      weightedPlotkinObj t T μ := by
    rw [hobj_eq]
    have hsum_le :
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          p i * p j * (if i ≠ j then (2 * (t : ℝ) - (T : ℝ) * |(i.val : ℝ) - (j.val : ℝ)|) else 0) ≤
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          p i * p j * (demandT t T (rep i) (rep j) : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (hdem_ge i j) (mul_nonneg (hp_nonneg i) (hp_nonneg j))
    have hdiag_zero : ∀ i j : Fin (N + 1),
        p i * p j * (if i ≠ j then (2 * (t : ℝ) - (T : ℝ) * |(i.val : ℝ) - (j.val : ℝ)|) else 0) =
        2 * (t : ℝ) * (p i * p j - (if i = j then p i * p j else 0)) -
        (T : ℝ) * (p i * p j * |(i.val : ℝ) - (j.val : ℝ)|) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]; ring
    simp_rw [hdiag_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have h1 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j) = 1 := by
      simp_rw [← Finset.mul_sum, hp_sum, mul_one, hp_sum]
    have h2 : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i = j then p i * p j else 0) =
        ∑ i : Fin (N + 1), p i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub_eq :
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (p i * p j - (if i = j then p i * p j else 0))) =
        1 - ∑ i : Fin (N + 1), p i ^ 2 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [h1, h2]
    rw [hsub_eq] at hsum_le
    linarith
  -- Combine `hp_sq_sum` and `hp_dist_sum`.
  have hcomb1 : 4 * (t : ℝ) * (∑ i : Fin (N + 1), p i ^ 2) ≤ (Real.pi / 2) * (T : ℝ) * s := by
    calc 4 * (t : ℝ) * (∑ i : Fin (N + 1), p i ^ 2)
        ≤ 4 * (t : ℝ) * (Real.pi / (8 * s)) :=
          mul_le_mul_of_nonneg_left hp_sq_sum (by positivity)
      _ = (Real.pi / 2) * (T : ℝ) * s := by
          rw [ht_eq]; field_simp [ne_of_gt hs_pos]; ring
  have hcomb2 : 2 * (T : ℝ) *
      (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)|) ≤
      (Real.pi / 2) * (T : ℝ) * s + 2 * (T : ℝ) := by
    calc 2 * (T : ℝ) *
          (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)|)
        ≤ 2 * (T : ℝ) * ((Real.pi / 4) * s + 1) :=
          mul_le_mul_of_nonneg_left hp_dist_sum (by positivity)
      _ = (Real.pi / 2) * (T : ℝ) * s + 2 * (T : ℝ) := by ring
  linarith

/-! ### 4. Variational Lower Bound Helper for Part 2 (Upper Bound on `B_T`) -/

private def betaH (v : ℝ) : ℝ :=
  (2 * v - 1) / 4 * Real.sqrt (v * (1 - v)) + Real.arcsin (2 * v - 1) / 8

private lemma betaH_zero : betaH 0 = -Real.pi / 16 := by
  unfold betaH
  simp only [mul_zero, zero_sub, zero_mul, Real.sqrt_zero, Real.arcsin_neg, Real.arcsin_one]
  ring

private lemma betaH_one : betaH 1 = Real.pi / 16 := by
  unfold betaH
  simp only [mul_one, sub_self, mul_zero, Real.sqrt_zero, zero_add]
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h, Real.arcsin_one]
  ring

private lemma continuousOn_betaH : ContinuousOn betaH (Set.Icc 0 1) := by
  unfold betaH
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · exact (((continuous_const.mul continuous_id).sub continuous_const).div_const 4).continuousOn
    · exact (continuous_id.mul (continuous_const.sub continuous_id)).sqrt.continuousOn
  · exact (Real.continuous_arcsin.comp ((continuous_const.mul continuous_id).sub continuous_const)).div_const 8
      |>.continuousOn

private lemma hasDerivAt_betaH {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    HasDerivAt betaH (Real.sqrt (v * (1 - v))) v := by
  unfold betaH
  have hprod_pos : 0 < v * (1 - v) := mul_pos hv0 (sub_pos.mpr hv1)
  have hprod_ne : v * (1 - v) ≠ 0 := ne_of_gt hprod_pos
  have hlin : HasDerivAt (fun x => 2 * x - 1) 2 v := by
    simpa using ((hasDerivAt_id v).const_mul 2).sub_const 1
  have hlin4 : HasDerivAt (fun x => (2 * x - 1) / 4) (2 / 4 : ℝ) v := hlin.div_const 4
  have hprod : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * v) v := by
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * v) v := by
      have h2 := (hasDerivAt_id v).sub (hasDerivAt_pow 2 v)
      have hfun : (id - fun x : ℝ => x ^ 2) = (fun x : ℝ => x - x ^ 2) := rfl
      rw [hfun] at h2
      convert h2 using 1
      norm_num
    have heq : (fun x : ℝ => x * (1 - x)) = (fun x : ℝ => x - x ^ 2) := funext (fun x => by ring)
    rwa [heq]
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x * (1 - x)))
      ((1 - 2 * v) / (2 * Real.sqrt (v * (1 - v)))) v := by
    have h1 := (Real.hasDerivAt_sqrt hprod_ne).comp v hprod
    have heq : (fun x : ℝ => Real.sqrt (x * (1 - x))) = Real.sqrt ∘ (fun x : ℝ => x * (1 - x)) := rfl
    rw [heq]
    convert h1 using 1; ring
  have hterm1 := hlin4.mul hsqrt
  have harcsin_sq : 1 - (2 * v - 1) ^ 2 = 4 * (v * (1 - v)) := by ring
  have hsqrt4 : Real.sqrt (1 - (2 * v - 1) ^ 2) = 2 * Real.sqrt (v * (1 - v)) := by
    rw [harcsin_sq, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by norm_num
    rw [this]
  have harcsin : HasDerivAt (fun x : ℝ => Real.arcsin (2 * x - 1) / 8)
      (2 / (8 * (2 * Real.sqrt (v * (1 - v))))) v := by
    have hne1 : 2 * v - 1 ≠ -1 := by linarith
    have hne2 : 2 * v - 1 ≠ 1 := by linarith
    have h0 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (2 * v - 1) ^ 2)) (2 * v - 1) :=
      Real.hasDerivAt_arcsin hne1 hne2
    have h1 := (h0.comp v hlin).div_const 8
    have heq : (fun x : ℝ => Real.arcsin (2 * x - 1) / 8) =
        fun x => (Real.arcsin ∘ (fun y => 2 * y - 1)) x / 8 := rfl
    rw [heq]
    convert h1 using 1
    rw [hsqrt4]; ring
  convert hterm1.add harcsin using 1
  have hsq_pos : 0 < Real.sqrt (v * (1 - v)) := Real.sqrt_pos.mpr hprod_pos
  have hsq_ne : Real.sqrt (v * (1 - v)) ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : Real.sqrt (v * (1 - v)) ^ 2 = v * (1 - v) := Real.sq_sqrt (le_of_lt hprod_pos)
  field_simp [hsq_ne]
  nlinarith [hsq_sq]

/-- Per-interval variational inequality on `[a, b] ⊆ [0, 1]`:
    `4 s^2 (b - a)^2 + 4 * ((a(1-a) + b(1-b))/2 + (b-a)^2/6) ≥ 8 s (betaH b - betaH a)`. -/
private lemma interval_variational_bound {s a b : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    8 * s * (betaH b - betaH a) ≤
      4 * s ^ 2 * (b - a) ^ 2 + 4 * ((a * (1 - a) + b * (1 - b)) / 2 + (b - a) ^ 2 / 6) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp; positivity
  · let p : ℝ := b - a
    have hp : 0 < p := sub_pos.mpr hlt
    let Φ : ℝ → ℝ := fun v => 4 * s ^ 2 * p * v + (4 / p) * (v ^ 2 / 2 - v ^ 3 / 3) - 8 * s * betaH v
    have hcont : ContinuousOn Φ (Set.Icc a b) := by
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.add ?_ ?_
        · exact (continuous_const.mul continuous_id).continuousOn
        · exact (continuous_const.mul (((continuous_id.pow 2).div_const 2).sub
            ((continuous_id.pow 3).div_const 3))).continuousOn
      · exact (continuousOn_betaH.mono (Set.Icc_subset_Icc ha hb)).const_mul (8 * s)
    have hderiv : ∀ v ∈ Set.Ioo a b,
        HasDerivAt Φ (4 * s ^ 2 * p + (4 / p) * (v * (1 - v)) - 8 * s * Real.sqrt (v * (1 - v))) v := by
      intro v hv
      have hv0 : 0 < v := lt_of_le_of_lt ha hv.1
      have hv1 : v < 1 := lt_of_lt_of_le hv.2 hb
      have h1 : HasDerivAt (fun x => 4 * s ^ 2 * p * x) (4 * s ^ 2 * p * 1) v :=
        (hasDerivAt_id v).const_mul _
      have h2 : HasDerivAt (fun x => (4 / p) * (x ^ 2 / 2 - x ^ 3 / 3))
          ((4 / p) * (2 * v ^ 1 / 2 - 3 * v ^ 2 / 3)) v := by
        exact (((hasDerivAt_pow 2 v).div_const 2).sub ((hasDerivAt_pow 3 v).div_const 3)).const_mul _
      have h3 := (hasDerivAt_betaH hv0 hv1).const_mul (8 * s)
      convert (h1.add h2).sub h3 using 1; ring
    have hmono : MonotoneOn Φ (Set.Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      · intro v hv
        rw [interior_Icc] at hv
        exact (hderiv v hv).differentiableAt.differentiableWithinAt
      · intro v hv
        rw [interior_Icc] at hv
        rw [(hderiv v hv).deriv]
        have hv0 : 0 < v := lt_of_le_of_lt ha hv.1
        have hv1 : v < 1 := lt_of_lt_of_le hv.2 hb
        have hsq : Real.sqrt (v * (1 - v)) ^ 2 = v * (1 - v) :=
          Real.sq_sqrt (le_of_lt (mul_pos hv0 (sub_pos.mpr hv1)))
        have hpne : p ≠ 0 := ne_of_gt hp
        have hsq_nonneg : 0 ≤ (2 * s * p - 2 * Real.sqrt (v * (1 - v))) ^ 2 / p :=
          div_nonneg (sq_nonneg _) (le_of_lt hp)
        have hid : 4 * s ^ 2 * p + 4 / p * (v * (1 - v)) - 8 * s * Real.sqrt (v * (1 - v)) =
            (2 * s * p - 2 * Real.sqrt (v * (1 - v))) ^ 2 / p := by
          field_simp [hpne]
          nlinarith [hsq]
        linarith
    have hΦ : Φ a ≤ Φ b := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
    have hpne : p ≠ 0 := ne_of_gt hp
    have hid : Φ b - Φ a =
        4 * s ^ 2 * (b - a) ^ 2 + 4 * ((a * (1 - a) + b * (1 - b)) / 2 + (b - a) ^ 2 / 6) -
        8 * s * (betaH b - betaH a) := by
      dsimp [Φ, p]
      field_simp [hpne]
      ring
    linarith

/-- Discrete variational inequality on any finite probability vector `p : Fin (M + 1) → ℝ`:
    `4 s^2 ∑ p_i^2 + 2 ∑_{i, j} p_i p_j |i - j| ≥ π s - 2 / 3`. -/
theorem discrete_variational_bound {M : ℕ} {s : ℝ} (hs : 0 < s)
    (p : Fin (M + 1) → ℝ) (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    Real.pi * s - 2 / 3 ≤
      4 * s ^ 2 * ∑ i : Fin (M + 1), p i ^ 2 +
        2 * ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)| := by
  -- Cumulative sums `F(k) = ∑_{i < k} p_i` for `0 ≤ k ≤ M + 1`.
  let F : ℕ → ℝ := fun k => ∑ i : Fin (M + 1), if i.val < k then p i else 0
  have hF0 : F 0 = 0 := by simp [F]
  have hFtop : F (M + 1) = 1 := by
    dsimp [F]
    have h : ∀ i : Fin (M + 1), i.val < M + 1 := fun i => i.isLt
    simp_rw [if_pos (h _)]
    exact hp_sum
  have hF_step : ∀ i : Fin (M + 1), F (i.val + 1) - F i.val = p i := by
    intro i
    dsimp [F]
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hlt1 : j.val < i.val + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ j.val < i.val + 1 := by omega
        simp [hlt, hlt1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hF_nonneg : ∀ k, 0 ≤ F k := fun k =>
    Finset.sum_nonneg (fun i _ => by split_ifs; exact hp_nonneg i; exact le_rfl)
  have hF_le_one : ∀ k, F k ≤ 1 := fun k => by
    rw [← hp_sum]
    apply Finset.sum_le_sum; intro i _
    split_ifs
    · exact le_rfl
    · exact hp_nonneg i
  -- Sum `interval_variational_bound` over `i : Fin (M + 1)`.
  have hsum_iv :
      ∑ i : Fin (M + 1), 8 * s * (betaH (F (i.val + 1)) - betaH (F i.val)) ≤
      ∑ i : Fin (M + 1),
        (4 * s ^ 2 * p i ^ 2 +
          4 * ((F i.val * (1 - F i.val) + F (i.val + 1) * (1 - F (i.val + 1))) / 2 + p i ^ 2 / 6)) := by
    apply Finset.sum_le_sum; intro i _
    have hstep := hF_step i
    have hle : F i.val ≤ F (i.val + 1) := by linarith [hp_nonneg i]
    have h1 := interval_variational_bound hs (hF_nonneg i.val) hle (hF_le_one (i.val + 1))
    rw [hstep] at h1
    exact h1
  -- LHS telescopes to `8 s (betaH 1 - betaH 0) = π s`.
  have hlhs :
      ∑ i : Fin (M + 1), 8 * s * (betaH (F (i.val + 1)) - betaH (F i.val)) = Real.pi * s := by
    rw [← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => betaH (F (k + 1)) - betaH (F k)) (M + 1)]
    rw [Finset.sum_range_sub (fun k => betaH (F k)) (M + 1)]
    rw [hF0, hFtop, betaH_zero, betaH_one]
    ring
  -- Simplify RHS using `sum_abs_sub_eq_two_sum_cdf`.
  have hcdf_sum :
      ∑ i : Fin (M + 1), (F i.val * (1 - F i.val) + F (i.val + 1) * (1 - F (i.val + 1))) / 2 =
      ∑ m ∈ Finset.range M, F (m + 1) * (1 - F (m + 1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (F k * (1 - F k) + F (k + 1) * (1 - F (k + 1))) / 2) (M + 1)]
    simp_rw [add_div, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (M + 1), F k * (1 - F k) / 2 =
        ∑ m ∈ Finset.range M, F (m + 1) * (1 - F (m + 1)) / 2 := by
      rw [Finset.sum_range_succ']
      simp [hF0]
    have h2 : ∑ k ∈ Finset.range (M + 1), F (k + 1) * (1 - F (k + 1)) / 2 =
        ∑ m ∈ Finset.range M, F (m + 1) * (1 - F (m + 1)) / 2 := by
      rw [Finset.sum_range_succ]
      simp [hFtop]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  have hF_eq_P : ∀ m : ℕ, F (m + 1) = ∑ i : Fin (M + 1), if i.val ≤ m then p i else 0 := by
    intro m; dsimp [F]
    apply Finset.sum_congr rfl; intro i _
    have : i.val < m + 1 ↔ i.val ≤ m := Nat.lt_succ_iff
    simp [this]
  have hdist :
      2 * ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), p i * p j * |(i.val : ℝ) - (j.val : ℝ)| =
      4 * ∑ m ∈ Finset.range M, F (m + 1) * (1 - F (m + 1)) := by
    rw [sum_abs_sub_eq_two_sum_cdf p hp_sum]
    simp_rw [hF_eq_P]; ring
  have hp_sq_le_one : ∑ i : Fin (M + 1), p i ^ 2 ≤ 1 := by
    calc ∑ i : Fin (M + 1), p i ^ 2
        ≤ ∑ i : Fin (M + 1), p i := by
          apply Finset.sum_le_sum; intro i _
          have hle1 : p i ≤ 1 := by
            rw [← hp_sum]
            exact Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ i)
          nlinarith [hp_nonneg i]
      _ = 1 := hp_sum
  -- Put everything together.
  have hrhs_simp :
      ∑ i : Fin (M + 1),
        (4 * s ^ 2 * p i ^ 2 +
          4 * ((F i.val * (1 - F i.val) + F (i.val + 1) * (1 - F (i.val + 1))) / 2 + p i ^ 2 / 6)) =
      4 * s ^ 2 * ∑ i : Fin (M + 1), p i ^ 2 +
        4 * ∑ m ∈ Finset.range M, F (m + 1) * (1 - F (m + 1)) +
        (2 / 3) * ∑ i : Fin (M + 1), p i ^ 2 := by
    have hsplit : ∀ i : Fin (M + 1),
        4 * s ^ 2 * p i ^ 2 +
          4 * ((F i.val * (1 - F i.val) + F (i.val + 1) * (1 - F (i.val + 1))) / 2 + p i ^ 2 / 6) =
        4 * s ^ 2 * p i ^ 2 +
          4 * ((F i.val * (1 - F i.val) + F (i.val + 1) * (1 - F (i.val + 1))) / 2) +
          (2 / 3) * p i ^ 2 := fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcdf_sum]
  rw [hlhs, hrhs_simp, ← hdist] at hsum_iv
  linarith

/-! ### 5. Theorem 1, Part 2: Reverse Upper Bound on `B_T(k, t)` -/

/-- **Theorem 1 (Upper Bound on `B_T`):** For `t, T ≥ 1` with `s = √(t / T) ≥ 3` and any `k`,
    `B_T(k, t) ≤ 4t - π T s + (4π + 3) T`. -/
theorem theorem1_upper {k t T : ℕ} (ht : 0 < t) (hT : 0 < T)
    (hs3 : 3 ≤ Real.sqrt ((t : ℝ) / (T : ℝ))) :
    plotkinBound k t T ≤
      4 * (t : ℝ) - Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) + (4 * Real.pi + 3) * (T : ℝ) := by
  let s : ℝ := Real.sqrt ((t : ℝ) / (T : ℝ))
  have hs_pos : 0 < s := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hs_sq : s ^ 2 = (t : ℝ) / (T : ℝ) := Real.sq_sqrt (le_of_lt (div_pos (Nat.cast_pos.mpr ht) hT_pos))
  have ht_eq : (t : ℝ) = (T : ℝ) * s ^ 2 := by
    rw [hs_sq]; field_simp [ne_of_gt hT_pos]
  unfold plotkinBound
  apply csSup_le
  · refine ⟨weightedPlotkinObj t T (fun u => if u = (fun _ => false) then 1 else 0),
      fun u => if u = (fun _ => false) then 1 else 0, ⟨?_, ?_⟩, rfl⟩
    · intro u; dsimp; split_ifs <;> norm_num
    · simp
  · rintro x ⟨μ, hμ, rfl⟩
    -- Push `μ` forward to bin probabilities `p : Fin (M + 1) → ℝ` where `M = k / T`.
    let M : ℕ := k / T
    have hbin_le : ∀ u : Fin k → Bool, binnedWt T u ≤ M := fun u => by
      unfold binnedWt
      apply Nat.div_le_div_right
      unfold hammingWt
      calc (Finset.univ.filter (fun i : Fin k => u i = true)).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = k := by simp
    let p : Fin (M + 1) → ℝ := fun i =>
      ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => binnedWt T u = i.val), μ u
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i => Finset.sum_nonneg (fun u _ => hμ.1 u)
    have hp_sum : ∑ i : Fin (M + 1), p i = 1 := by
      dsimp [p]
      rw [← hμ.2]
      have hpart : (∑ i : Fin (M + 1),
          ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => binnedWt T u = i.val), μ u) =
          ∑ u : Fin k → Bool, μ u := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          exact ⟨⟨binnedWt T u, Nat.lt_succ_of_le (hbin_le u)⟩, rfl⟩
        · intro i _ j _ hij
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [Finset.mem_filter] at hu1 hu2
          exact hij (Fin.ext (hu1.2.symm.trans hu2.2))
      exact hpart
    -- Step 1: Bound `2 E[D_T(U, V)] ≤ 4t + 2T - T * A` (equation (5)).
    let A : ℝ := 4 * s ^ 2 * ∑ i : Fin (M + 1), p i ^ 2 +
      2 * ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
        p i * p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2)
    have hclip : weightedPlotkinObj t T μ ≤ 4 * (t : ℝ) + 2 * (T : ℝ) - (T : ℝ) * A := by
      -- For every pair `u, v` with bins `i, j`:
      -- `2 D_T(u, v) ≤ 4t + 2T - 4t * 1_{i=j} - 2T * min(|i - j|, 2 s^2)`.
      have hpt : ∀ u v : Fin k → Bool,
          2 * (demandT t T u v : ℝ) ≤
            4 * (t : ℝ) + 2 * (T : ℝ) -
            (if binnedWt T u = binnedWt T v then 4 * (T : ℝ) * s ^ 2 else 0) -
            2 * (T : ℝ) * min |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| (2 * s ^ 2) := by
        intro u v
        unfold demandT
        by_cases heq : binnedWt T u = binnedWt T v
        · rw [if_neg (not_not.mpr heq), if_pos heq]
          have habs0 : |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| = 0 := by rw [heq]; simp
          rw [habs0, min_eq_left (by positivity)]
          simp only [Nat.cast_zero, mul_zero, sub_zero]
          linarith [ht_eq, hT_pos]
        · rw [if_pos heq, if_neg heq]
          have hdist := hammingDist_ge_of_binnedWt_ne hT u v heq
          have hnat_dist : (natDist (binnedWt T u) (binnedWt T v) : ℝ) =
              |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| := by
            unfold natDist
            rcases le_total (binnedWt T u) (binnedWt T v) with h | h
            · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
                abs_of_nonpos (by linarith [Nat.cast_le (α := ℝ).mpr h])]; ring
            · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
                abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr h])]
          have hdist_pos : 1 ≤ natDist (binnedWt T u) (binnedWt T v) := by
            unfold natDist; omega
          have hdist_r : (T : ℝ) * (|(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| - 1) + 1 ≤
              (hammingDist u v : ℝ) := by
            have h1 : ((T * (natDist (binnedWt T u) (binnedWt T v) - 1) + 1 : ℕ) : ℝ) ≤
                (hammingDist u v : ℝ) := Nat.cast_le.mpr hdist
            push_cast [Nat.cast_sub hdist_pos] at h1
            rwa [hnat_dist] at h1
          by_cases hsub : hammingDist u v ≤ 2 * t + 1
          · rw [Nat.cast_sub hsub]; push_cast
            have hmin_le : min |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| (2 * s ^ 2) ≤
                |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| := min_le_left _ _
            have hmin_le2 : min |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| (2 * s ^ 2) ≤ 2 * s ^ 2 :=
              min_le_right _ _
            -- `2 * (2t + 1 - d(u, v)) ≤ 4t + 2T - 2T |i - j|`.
            -- Wait: if `|i - j| ≤ 2 s^2`, `min = |i - j|` and we use `d(u,v) ≥ T(|i-j|-1)+1`.
            -- If `|i - j| ≥ 2 s^2`, `2 * D_T ≤ 2 * (2t + 1 - (T(2s^2-1)+1)) = 2T = 4t + 2T - 4Ts^2`.
            nlinarith [ht_eq]
          · rw [Nat.sub_eq_zero_of_le (le_of_lt (lt_of_not_ge hsub)), Nat.cast_zero]
            have hmin_le2 : min |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| (2 * s ^ 2) ≤ 2 * s ^ 2 :=
              min_le_right _ _
            nlinarith [ht_eq]
      -- Sum `hpt` weighted by `μ u * μ v` and group by bins `i, j : Fin (M + 1)`.
      unfold weightedPlotkinObj
      rw [Finset.mul_sum]
      calc ∑ u : Fin k → Bool, 2 * ∑ v : Fin k → Bool, μ u * μ v * (demandT t T u v : ℝ)
          = ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * (2 * (demandT t T u v : ℝ)) := by
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _; ring
        _ ≤ ∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v *
              (4 * (t : ℝ) + 2 * (T : ℝ) -
                (if binnedWt T u = binnedWt T v then 4 * (T : ℝ) * s ^ 2 else 0) -
                2 * (T : ℝ) * min |(binnedWt T u : ℝ) - (binnedWt T v : ℝ)| (2 * s ^ 2)) := by
            apply Finset.sum_le_sum; intro u _
            apply Finset.sum_le_sum; intro v _
            exact mul_le_mul_of_nonneg_left (hpt u v) (mul_nonneg (hμ.1 u) (hμ.1 v))
        _ = 4 * (t : ℝ) + 2 * (T : ℝ) - (T : ℝ) * A := by
            -- Group by bins `i = binnedWt T u`, `j = binnedWt T v`.
            have hgroup : ∀ f : ℕ → ℕ → ℝ,
                (∑ u : Fin k → Bool, ∑ v : Fin k → Bool, μ u * μ v * f (binnedWt T u) (binnedWt T v)) =
                ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), p i * p j * f i.val j.val := by
              intro f
              have hpart_u : ∀ g : (Fin k → Bool) → ℝ,
                  (∑ u : Fin k → Bool, g u) =
                  ∑ i : Fin (M + 1),
                    ∑ u ∈ Finset.univ.filter (fun u : Fin k → Bool => binnedWt T u = i.val), g u := by
                intro g
                rw [← Finset.sum_biUnion]
                · congr 1; ext u
                  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
                  exact ⟨fun _ => ⟨⟨binnedWt T u, Nat.lt_succ_of_le (hbin_le u)⟩, rfl⟩, fun _ => trivial⟩
                · intro i _ j _ hij
                  dsimp [Function.onFun]
                  rw [Finset.disjoint_left]; intro u h1 h2
                  simp only [Finset.mem_filter] at h1 h2
                  exact hij (Fin.ext (h1.2.symm.trans h2.2))
              rw [hpart_u]
              apply Finset.sum_congr rfl; intro i _
              have hstep1 : ∀ u ∈ Finset.univ.filter (fun u : Fin k → Bool => binnedWt T u = i.val),
                  (∑ v : Fin k → Bool, μ u * μ v * f (binnedWt T u) (binnedWt T v)) =
                  ∑ j : Fin (M + 1), μ u * p j * f i.val j.val := by
                intro u hu
                have hui : binnedWt T u = i.val := (Finset.mem_filter.mp hu).2
                rw [hpart_u]
                apply Finset.sum_congr rfl; intro j _
                dsimp [p]
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro v hv
                have hvj : binnedWt T v = j.val := (Finset.mem_filter.mp hv).2
                rw [hui, hvj]
              rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              dsimp [p]
              rw [Finset.sum_mul, Finset.sum_mul]
            rw [hgroup (fun a b => 4 * (t : ℝ) + 2 * (T : ℝ) -
              (if a = b then 4 * (T : ℝ) * s ^ 2 else 0) -
              2 * (T : ℝ) * min |(a : ℝ) - (b : ℝ)| (2 * s ^ 2))]
            have hsplit : ∀ i j : Fin (M + 1),
                p i * p j * (4 * (t : ℝ) + 2 * (T : ℝ) -
                  (if i.val = j.val then 4 * (T : ℝ) * s ^ 2 else 0) -
                  2 * (T : ℝ) * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2)) =
                (4 * (t : ℝ) + 2 * (T : ℝ)) * (p i * p j) -
                (4 * (T : ℝ) * s ^ 2) * (if i = j then p i * p j else 0) -
                (2 * (T : ℝ)) * (p i * p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2)) := by
              intro i j
              by_cases hij : i = j
              · subst hij; simp; ring
              · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
                simp [hij, hne]; ring
            simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have h2 : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), if i = j then p i * p j else 0) =
                ∑ i : Fin (M + 1), p i ^ 2 := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h2]; simp only [hp_sum, mul_one]; dsimp [A]; ring
    -- Step 2: Show `A ≥ π s - (4 π + 1)`.
    have hA_ge : Real.pi * s - (4 * Real.pi + 1) ≤ A := by
      by_cases hA4 : 4 * s ≤ A
      · have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith [Real.pi_pos]
      · push_neg at hA4
        -- Since `2 ∑_i p_i (∑_j p_j min(|i-j|, 2s^2)) ≤ A < 4s`, there exists `i₀` with
        -- `∑_j p_j min(|i₀-j|, 2s^2) ≤ 2s`.
        have havg : ∃ i₀ : Fin (M + 1),
            ∑ j : Fin (M + 1), p j * min |(i₀.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) ≤ 2 * s := by
          by_contra hall
          push_neg at hall
          have hge : 2 * s < ∑ i : Fin (M + 1), p i *
              ∑ j : Fin (M + 1), p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
            have h1 : ∑ i : Fin (M + 1), p i * (2 * s) <
                ∑ i : Fin (M + 1), p i *
                  ∑ j : Fin (M + 1), p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
              -- Pick any `i` with `p i > 0`.
              have hex_pos : ∃ i : Fin (M + 1), 0 < p i := by
                by_contra h0; push_neg at h0
                have hsum0 : ∑ i : Fin (M + 1), p i ≤ 0 := Finset.sum_nonpos (fun i _ => h0 i)
                linarith [hp_sum]
              rcases hex_pos with ⟨i1, hi1⟩
              apply Finset.sum_lt_sum
              · intro i _
                exact mul_le_mul_of_nonneg_left (le_of_lt (hall i)) (hp_nonneg i)
              · exact ⟨i1, Finset.mem_univ i1, mul_lt_mul_of_pos_left (hall i1) hi1⟩
            rw [← Finset.sum_mul, hp_sum, one_mul] at h1
            exact h1
          have hsq_nonneg : 0 ≤ 4 * s ^ 2 * ∑ i : Fin (M + 1), p i ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
          have heq : ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
              p i * p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) =
              ∑ i : Fin (M + 1), p i *
                ∑ j : Fin (M + 1), p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
          dsimp [A] at hA4
          linarith
        rcases havg with ⟨i₀, hi₀⟩
        -- Define the radius-`s^2` ball `S = {j : |j - i₀| ≤ s^2}` and its mass `a = ∑_{j ∈ S} p_j`.
        let S : Finset (Fin (M + 1)) :=
          Finset.univ.filter (fun j : Fin (M + 1) => |(i₀.val : ℝ) - (j.val : ℝ)| ≤ s ^ 2)
        let a : ℝ := ∑ j ∈ S, p j
        -- By Markov, `1 - a ≤ 2 / s`, so `a ≥ 1 - 2 / s ≥ 1 / 3 > 0`.
        have ha_ge : 1 - 2 / s ≤ a := by
          have hout : s ^ 2 * (1 - a) ≤ 2 * s := by
            have hcomp : 1 - a = ∑ j ∈ Sᶜ, p j := by
              have := Finset.sum_add_sum_compl S p
              dsimp [a]; linarith [hp_sum]
            rw [hcomp, Finset.mul_sum]
            calc ∑ j ∈ Sᶜ, s ^ 2 * p j
                ≤ ∑ j ∈ Sᶜ, p j * min |(i₀.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
                  apply Finset.sum_le_sum; intro j hj
                  have hgt : s ^ 2 < |(i₀.val : ℝ) - (j.val : ℝ)| := by
                    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                      not_le] at hj
                    exact hj
                  have hmin : s ^ 2 ≤ min |(i₀.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) :=
                    le_min (le_of_lt hgt) (by nlinarith)
                  nlinarith [hp_nonneg j]
              _ ≤ ∑ j : Fin (M + 1), p j * min |(i₀.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
                  apply Finset.sum_le_univ_sum_of_nonneg
                  intro j
                  exact mul_nonneg (hp_nonneg j) (le_min (abs_nonneg _) (by positivity))
              _ ≤ 2 * s := hi₀
          have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          have h1 : 1 - a ≤ (2 * s) / s ^ 2 := (le_div_iff₀' hs_sq_pos).mpr hout
          have h2 : (2 * s) / s ^ 2 = 2 / s := by field_simp [ne_of_gt hs_pos]
          linarith
        have ha_pos : 0 < a := by
          have : 2 / s ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3
          linarith
        -- Renormalized law `p' i = (if i ∈ S then p i / a else 0)`.
        let p' : Fin (M + 1) → ℝ := fun i => if i ∈ S then p i / a else 0
        have hp'_nonneg : ∀ i, 0 ≤ p' i := fun i => by
          dsimp [p']; split_ifs
          · exact div_nonneg (hp_nonneg i) (le_of_lt ha_pos)
          · exact le_rfl
        have hp'_sum : ∑ i : Fin (M + 1), p' i = 1 := by
          dsimp [p']
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
          rw [hfilt, ← Finset.sum_div]
          exact div_self (ne_of_gt ha_pos)
        -- Restrict `A` to pairs in `S`: clipping is inactive on `S × S`.
        have hA_restrict :
            a ^ 2 * (4 * s ^ 2 * ∑ i : Fin (M + 1), p' i ^ 2 +
              2 * ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), p' i * p' j * |(i.val : ℝ) - (j.val : ℝ)|) ≤ A := by
          have h1 : a ^ 2 * ∑ i : Fin (M + 1), p' i ^ 2 ≤ ∑ i : Fin (M + 1), p i ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro i _
            dsimp [p']
            split_ifs
            · have : a ^ 2 * (p i / a) ^ 2 = p i ^ 2 := by field_simp [ne_of_gt ha_pos]
              linarith
            · simp [sq_nonneg]
          have h2 : a ^ 2 * ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
              p' i * p' j * |(i.val : ℝ) - (j.val : ℝ)| ≤
              ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
                p i * p j * min |(i.val : ℝ) - (j.val : ℝ)| (2 * s ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro j _
            dsimp [p']
            by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
            · simp only [hi, hj, ↓reduceIte]
              have hhi : |(i₀.val : ℝ) - (i.val : ℝ)| ≤ s ^ 2 := (Finset.mem_filter.mp hi).2
              have hhj : |(i₀.val : ℝ) - (j.val : ℝ)| ≤ s ^ 2 := (Finset.mem_filter.mp hj).2
              have htri : |(i.val : ℝ) - (j.val : ℝ)| ≤ 2 * s ^ 2 := by
                have := abs_sub_le (i.val : ℝ) (i₀.val : ℝ) (j.val : ℝ)
                rw [abs_sub_comm (i.val : ℝ) (i₀.val : ℝ)] at this
                linarith
              rw [min_eq_left htri]
              have : a ^ 2 * (p i / a * (p j / a) * |(i.val : ℝ) - (j.val : ℝ)|) =
                  p i * p j * |(i.val : ℝ) - (j.val : ℝ)| := by field_simp [ne_of_gt ha_pos]
              linarith
            · simp only [hi, hj, ↓reduceIte, mul_zero, zero_mul]
              exact mul_nonneg (mul_nonneg (hp_nonneg i) (hp_nonneg j))
                (le_min (abs_nonneg _) (by positivity))
            · simp only [hi, hj, ↓reduceIte, mul_zero, zero_mul]
              exact mul_nonneg (mul_nonneg (hp_nonneg i) (hp_nonneg j))
                (le_min (abs_nonneg _) (by positivity))
            · simp only [hi, hj, ↓reduceIte, mul_zero, zero_mul]
              exact mul_nonneg (mul_nonneg (hp_nonneg i) (hp_nonneg j))
                (le_min (abs_nonneg _) (by positivity))
          dsimp [A]
          nlinarith [sq_nonneg s]
        -- Apply `discrete_variational_bound` to `p'`.
        have hvar := discrete_variational_bound hs_pos p' hp'_nonneg hp'_sum
        have ha2_ge : 1 - 4 / s ≤ a ^ 2 := by
          have h0 : 0 ≤ 1 - 2 / s := by
            have : 2 / s ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3
            linarith
          have hsq : (1 - 2 / s) ^ 2 ≤ a ^ 2 := by nlinarith
          have hexp2 : (1 - 2 / s) ^ 2 = 1 - 4 / s + (2 / s) ^ 2 := by ring
          have h4 : 0 ≤ (2 / s) ^ 2 := sq_nonneg _
          linarith
        have hpis_nonneg : 0 ≤ Real.pi * s - 2 / 3 := by
          have hpi3 : 3 < Real.pi := Real.pi_gt_three
          nlinarith
        have hprod : (1 - 4 / s) * (Real.pi * s - 2 / 3) ≤ a ^ 2 * (Real.pi * s - 2 / 3) :=
          mul_le_mul_of_nonneg_right ha2_ge hpis_nonneg
        have hexp : (1 - 4 / s) * (Real.pi * s - 2 / 3) =
            Real.pi * s - 4 * Real.pi - 2 / 3 + 8 / (3 * s) := by
          field_simp [ne_of_gt hs_pos]; ring
        have h8pos : 0 ≤ 8 / (3 * s) := by positivity
        nlinarith [sq_nonneg a]
    -- Substitute `hA_ge` into `hclip`.
    have hTA : (T : ℝ) * (Real.pi * s - (4 * Real.pi + 1)) ≤ (T : ℝ) * A :=
      mul_le_mul_of_nonneg_left hA_ge (le_of_lt hT_pos)
    linarith

/-- **Theorem 1 (Combined Asymptotic Form):** Uniformly over all positive integers `k, t, T`
    with `s = √(t / T) ≥ 3` and `k ≥ π T s`,
    `|B_T(k, t) - (4t - π T s)| ≤ (4π + 3) T`. -/
theorem theorem1_asymptotic {k t T : ℕ} (ht : 0 < t) (hT : 0 < T)
    (hs3 : 3 ≤ Real.sqrt ((t : ℝ) / (T : ℝ)))
    (hk : Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) ≤ (k : ℝ)) :
    |plotkinBound k t T - (4 * (t : ℝ) - Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)))| ≤
      (4 * Real.pi + 3) * (T : ℝ) := by
  have hlo := theorem1_lower ht hT hk
  have hhi := theorem1_upper (k := k) ht hT hs3
  rw [abs_le]
  constructor
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    nlinarith
  · linarith

/-- Corollary of Theorem 1 and equation (3): for `t, T ≥ 1`, `s = √(t/T)`, and `k ≥ π T s`,
    `r_T(k, t) ≥ 4t - π √(t T) - 2 T`. -/
theorem minRedundancy_ge_theorem1 {k t T : ℕ} (ht : 0 < t) (hT : 0 < T)
    (hk : Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) ≤ (k : ℝ)) :
    4 * (t : ℝ) - Real.pi * Real.sqrt ((t : ℝ) * (T : ℝ)) - 2 * (T : ℝ) ≤
      (minRedundancy k t T : ℝ) := by
  have h1 := theorem1_lower ht hT hk
  have h2 := plotkinBound_le_minRedundancy k t T
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hT)
  have hsqrt : (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) = Real.sqrt ((t : ℝ) * (T : ℝ)) := by
    calc (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ))
        = Real.sqrt ((T : ℝ) ^ 2) * Real.sqrt ((t : ℝ) / (T : ℝ)) := by rw [Real.sqrt_sq hT_nonneg]
      _ = Real.sqrt ((T : ℝ) ^ 2 * ((t : ℝ) / (T : ℝ))) := (Real.sqrt_mul (sq_nonneg (T : ℝ)) _).symm
      _ = Real.sqrt ((t : ℝ) * (T : ℝ)) := by congr 1; field_simp [hT_ne]
  have hpi : Real.pi * (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) =
      Real.pi * Real.sqrt ((t : ℝ) * (T : ℝ)) := by
    rw [mul_assoc, hsqrt]
  linarith

end InfoTheory.PaperProofs.HammingWeightSquareRoot
