import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Defs

/-!
# Cumulative-Weight Link Bound, Four-Level Relaxation, Supermodular Split, and Monotone Integrands

Formalization of:
- **Lemma 2** (`lem:cumulative`): `cumulative_link_bound`, `cumulative_link_bound_mono`,
  `cumulative_link_bound_chain`
- **Corollary 1** (`cor:four`): `four_level_relaxation`
- **Lemma 3** (`lem:split`): `supermodular_split`
- **Lemma 7** (`lem:mono`): `dl_integrand_mono_A1`, `dl_integrand_mono_B`,
  `dl_integrand_anti_A`, `dr_integrand_mono_B1`, `dr_integrand_mono_A`,
  `dr_integrand_anti_B`
- Four-level and split objectives `T_four`, `DL`, `DR`, `T_split`, `G_four` and eq. (13).
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Finset Real
open scoped BigOperators

/-! ### Lemma 2 (`lem:cumulative`): Cumulative-weight link bound -/

/-- Projection of `v` onto `[x, y]`. -/
def proj (x y v : ℝ) : ℝ := min y (max x v)

lemma left_step {x y : ℝ} (h : x ≤ y) (v : ℝ) :
    (proj x y v - x) ^ 2 ≤ (max (v - x) 0) ^ 2 - (max (v - y) 0) ^ 2 := by
  unfold proj
  rcases le_total v x with hx | hx
  · rw [max_eq_left hx, min_eq_right h, max_eq_right (sub_nonpos.mpr hx),
      max_eq_right (sub_nonpos.mpr (hx.trans h))]
    simp
  rw [max_eq_right hx, max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total v y with hy | hy
  · rw [min_eq_right hy, max_eq_right (sub_nonpos.mpr hy)]
    simp
  rw [min_eq_left hy, max_eq_left (sub_nonneg.mpr hy)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

lemma right_step {x y : ℝ} (h : x ≤ y) (v : ℝ) :
    (proj x y v - y) ^ 2 ≤ (max (y - v) 0) ^ 2 - (max (x - v) 0) ^ 2 := by
  have e : proj (-y) (-x) (-v) = -proj x y v := by
    unfold proj
    rcases le_total v x with hx | hx
    · rw [max_eq_left hx, min_eq_right h, max_eq_right (neg_le_neg (hx.trans h)),
        min_eq_left (neg_le_neg hx)]
    rcases le_total v y with hy | hy
    · rw [max_eq_right hx, min_eq_right hy, max_eq_right (neg_le_neg hy),
        min_eq_right (neg_le_neg hx)]
    · rw [max_eq_right hx, min_eq_left hy, max_eq_left (neg_le_neg hy),
        min_eq_right (neg_le_neg h)]
  have H := left_step (neg_le_neg h) (-v)
  rw [e, show -v - -y = y - v by ring, show -v - -x = x - v by ring,
    show (-proj x y v - -y) ^ 2 = (proj x y v - y) ^ 2 by ring] at H
  exact H

def linkCharge (s : ℕ → ℝ) (v : ℝ) (j i : ℕ) : ℝ :=
  let p := proj (s i) (s (i + 1)) v
  if j ≤ i then (p - s i) ^ 2 else (p - s (i + 1)) ^ 2

lemma linkCharge_telescope {m : ℕ} (s : ℕ → ℝ) (hs : ∀ i < m, s i ≤ s (i + 1)) (v : ℝ)
    {j : ℕ} (hj : j ≤ m) :
    ∑ i ∈ range m, linkCharge s v j i ≤ (v - s j) ^ 2 := by
  let F : ℕ → ℝ := fun i =>
    if i ≤ j then (max (s i - v) 0) ^ 2
    else (max (s j - v) 0) ^ 2 + (max (v - s j) 0) ^ 2 - (max (v - s i) 0) ^ 2
  have step : ∀ i ∈ range m, linkCharge s v j i ≤ F (i + 1) - F i := by
    intro i hi
    have h := hs i (mem_range.mp hi)
    by_cases hij : i < j
    · simp only [linkCharge, F, ite_eq_right (not_le.mpr hij), ite_eq_left hij.le,
        ite_eq_left (show i + 1 ≤ j from hij)]
      exact right_step h v
    · have h₁ : j ≤ i := le_of_not_gt hij
      simp only [linkCharge, F, ite_eq_left h₁, ite_eq_right (show ¬ i + 1 ≤ j by omega)]
      have g := left_step h v
      split
      · have : i = j := by omega
        subst i
        linarith
      · linarith
  have H := sum_le_sum step
  rw [sum_range_sub] at H
  apply H.trans
  have E : (max (s j - v) 0) ^ 2 + (max (v - s j) 0) ^ 2 = (v - s j) ^ 2 := by
    rcases le_total v (s j) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  simp only [F, ite_eq_left (Nat.zero_le j), E]
  split
  · have : m = j := by omega
    subst m
    linarith only [E, sq_nonneg (max (v - s j) 0), sq_nonneg (max (s 0 - v) 0)]
  · linarith only [sq_nonneg (max (v - s m) 0), sq_nonneg (max (s 0 - v) 0)]

/-- **Lemma 2 (`lem:cumulative`)**: Cumulative-weight link bound for `N = m + 1` ordered points
`s 0 ≤ s 1 ≤ ... ≤ s m` with nonnegative weights `W 0, ..., W m`. -/
theorem cumulative_link_bound {m : ℕ} (s W : ℕ → ℝ)
    (hs : ∀ i < m, s i ≤ s (i + 1)) (hW : ∀ j ≤ m, 0 ≤ W j) (v : ℝ) :
    ∑ i ∈ range m,
      (s (i + 1) - s i) ^ 2 *
        psi (∑ j ∈ range (i + 1), W j) (∑ j ∈ Ico (i + 1) (m + 1), W j) ≤
      ∑ j ∈ range (m + 1), W j * (v - s j) ^ 2 := by
  have h1 : ∑ j ∈ range (m + 1), W j * ∑ i ∈ range m, linkCharge s v j i ≤
      ∑ j ∈ range (m + 1), W j * (v - s j) ^ 2 := by
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (linkCharge_telescope s hs v hj') (hW j hj')
  refine le_trans ?_ h1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have him : i < m := mem_range.mp hi
  have hsplit : ∑ j ∈ range (m + 1), W j * linkCharge s v j i =
      (∑ j ∈ range (i + 1), W j) * (proj (s i) (s (i + 1)) v - s i) ^ 2 +
      (∑ j ∈ Ico (i + 1) (m + 1), W j) * (proj (s i) (s (i + 1)) v - s (i + 1)) ^ 2 := by
    have hunion : range (m + 1) = range (i + 1) ∪ Ico (i + 1) (m + 1) := by
      ext j; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (i + 1)) (Ico (i + 1) (m + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_range, mem_Ico] at hj1 hj2; omega
    rw [hunion, sum_union hdisj, sum_mul, sum_mul]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp [linkCharge, this]
    · refine sum_congr rfl fun j hj => ?_
      have : ¬ j ≤ i := by have := (mem_Ico.mp hj).1; omega
      simp [linkCharge, this]
  rw [hsplit]
  refine psi_le_quad ?_ ?_ (s i) (s (i + 1)) (proj (s i) (s (i + 1)) v)
  · exact sum_nonneg fun j hj => hW j (by have := mem_range.mp hj; omega)
  · exact sum_nonneg fun j hj => hW j (by have := (mem_Ico.mp hj).2; omega)

/-- Second part of **Lemma 2 (`lem:cumulative`)**: replacing `A_i, B_{i+1}` by any smaller
nonnegative weights `A'_i ≤ A_i`, `B'_{i+1} ≤ B_{i+1}`. -/
theorem cumulative_link_bound_mono {m : ℕ} (s W A' B' : ℕ → ℝ)
    (hs : ∀ i < m, s i ≤ s (i + 1)) (hW : ∀ j ≤ m, 0 ≤ W j)
    (hA0 : ∀ i < m, 0 ≤ A' i) (hB0 : ∀ i < m, 0 ≤ B' i)
    (hA : ∀ i < m, A' i ≤ ∑ j ∈ range (i + 1), W j)
    (hB : ∀ i < m, B' i ≤ ∑ j ∈ Ico (i + 1) (m + 1), W j) (v : ℝ) :
    ∑ i ∈ range m, (s (i + 1) - s i) ^ 2 * psi (A' i) (B' i) ≤
      ∑ j ∈ range (m + 1), W j * (v - s j) ^ 2 := by
  refine le_trans ?_ (cumulative_link_bound s W hs hW v)
  refine sum_le_sum fun i hi => ?_
  have him : i < m := mem_range.mp hi
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hBsum : 0 ≤ ∑ j ∈ Ico (i + 1) (m + 1), W j :=
    sum_nonneg fun j hj => hW j (by have := (mem_Ico.mp hj).2; omega)
  exact (psi_mono_left (hA0 i him) (hA i him) (hB0 i him)).trans
    (psi_mono_right ((hA0 i him).trans (hA i him)) (hB0 i him) (hB i him))

/-- Chain-indexed version of Lemma 2 on `chainIdx n = {-n, ..., n}` with four-level truncated
weights `W (i - 1) + W i` and `W (i + 1) + W (i + 2)` (zero outside `chainIdx n`). -/
theorem cumulative_link_bound_four_level (n : ℕ) (s W : ℤ → ℝ)
    (hs : ∀ i ∈ linkIdx n, s i ≤ s (i + 1))
    (hW : ∀ j ∈ chainIdx n, 0 ≤ W j)
    (hWout : ∀ j, j ∉ chainIdx n → W j = 0) (v : ℝ) :
    ∑ i ∈ linkIdx n,
      (s (i + 1) - s i) ^ 2 * psi (W (i - 1) + W i) (W (i + 1) + W (i + 2)) ≤
      ∑ j ∈ chainIdx n, W j * (v - s j) ^ 2 := by
  let shift : ℕ → ℤ := fun k => (k : ℤ) - (n : ℤ)
  let s' : ℕ → ℝ := fun k => s (shift k)
  let W' : ℕ → ℝ := fun k => W (shift k)
  let A' : ℕ → ℝ := fun k => W (shift k - 1) + W (shift k)
  let B' : ℕ → ℝ := fun k => W (shift k + 1) + W (shift k + 2)
  have hW_all : ∀ j : ℤ, 0 ≤ W j := by
    intro j
    by_cases hj : j ∈ chainIdx n
    · exact hW j hj
    · rw [hWout j hj]
  have hs' : ∀ k < 2 * n, s' k ≤ s' (k + 1) := by
    intro k hk
    have hmem : shift k ∈ linkIdx n := by
      simp only [linkIdx, mem_Icc, shift]; omega
    have h1 : shift (k + 1) = shift k + 1 := by simp [shift]; omega
    simpa [s', h1] using hs (shift k) hmem
  have hW' : ∀ k ≤ 2 * n, 0 ≤ W' k := fun k _ => hW_all (shift k)
  have hA' : ∀ k < 2 * n, A' k ≤ ∑ j ∈ range (k + 1), W' j := by
    intro k hk
    dsimp only [A', W']
    by_cases hk0 : k = 0
    · subst hk0
      have hout : shift 0 - 1 ∉ chainIdx n := by simp [chainIdx, shift]
      rw [hWout _ hout, zero_add]
      simp
    · have hk1 : k - 1 ∈ range (k + 1) := mem_range.mpr (by omega)
      have hk2 : k ∈ range (k + 1) := mem_range.mpr (by omega)
      have hne : k - 1 ≠ k := by omega
      have hshift : shift (k - 1) = shift k - 1 := by
        dsimp only [shift]; omega
      calc W (shift k - 1) + W (shift k)
          = W' (k - 1) + W' k := by simp [W', hshift]
        _ = ∑ j ∈ ({k - 1, k} : Finset ℕ), W' j := by rw [sum_pair hne]
        _ ≤ ∑ j ∈ range (k + 1), W' j := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hW_all _)
            intro j hj; simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption
  have hB' : ∀ k < 2 * n, B' k ≤ ∑ j ∈ Ico (k + 1) (2 * n + 1), W' j := by
    intro k hk
    dsimp only [B', W']
    by_cases hklast : k + 1 = 2 * n
    · have hout : shift k + 2 ∉ chainIdx n := by simp [chainIdx, shift]; omega
      rw [hWout _ hout, add_zero]
      have hmem : k + 1 ∈ Ico (k + 1) (2 * n + 1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hshift : shift (k + 1) = shift k + 1 := by simp [shift]; omega
      rw [← hshift]
      exact single_le_sum (fun j _ => hW_all _) hmem
    · have h1 : k + 1 ∈ Ico (k + 1) (2 * n + 1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      have h2 : k + 2 ∈ Ico (k + 1) (2 * n + 1) := mem_Ico.mpr ⟨by omega, by omega⟩
      have hne : k + 1 ≠ k + 2 := by omega
      have hs1 : shift (k + 1) = shift k + 1 := by simp [shift]; omega
      have hs2 : shift (k + 2) = shift k + 2 := by simp [shift]; omega
      calc W (shift k + 1) + W (shift k + 2)
          = W' (k + 1) + W' (k + 2) := by simp [W', hs1, hs2]
        _ = ∑ j ∈ ({k + 1, k + 2} : Finset ℕ), W' j := by rw [sum_pair hne]
        _ ≤ ∑ j ∈ Ico (k + 1) (2 * n + 1), W' j := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hW_all _)
            intro j hj; simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption
  have H := cumulative_link_bound_mono s' W' A' B' hs' hW'
    (fun k _ => add_nonneg (hW_all _) (hW_all _))
    (fun k _ => add_nonneg (hW_all _) (hW_all _)) hA' hB' v
  have hLHS : ∑ i ∈ linkIdx n,
      (s (i + 1) - s i) ^ 2 * psi (W (i - 1) + W i) (W (i + 1) + W (i + 2)) =
      ∑ k ∈ range (2 * n), (s' (k + 1) - s' k) ^ 2 * psi (A' k) (B' k) := by
    refine (Finset.sum_nbij' (fun k => shift k) (fun i => (i + (n : ℤ)).toNat)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; simp only [linkIdx, mem_Icc, shift, mem_range] at hk ⊢; omega
    · intro i hi; simp only [linkIdx, mem_Icc, mem_range] at hi ⊢; omega
    · intro k hk; simp only [shift, mem_range] at hk ⊢; omega
    · intro i hi; simp only [linkIdx, mem_Icc, shift] at hi ⊢; omega
    · intro k _
      have hs1 : shift (k + 1) = shift k + 1 := by simp [shift]; omega
      simp only [s', A', B', hs1]
  have hRHS : ∑ j ∈ chainIdx n, W j * (v - s j) ^ 2 =
      ∑ k ∈ range (2 * n + 1), W' k * (v - s' k) ^ 2 := by
    refine (Finset.sum_nbij' (fun k => shift k) (fun j => (j + (n : ℤ)).toNat)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; simp only [chainIdx, mem_Icc, shift, mem_range] at hk ⊢; omega
    · intro j hj; simp only [chainIdx, mem_Icc, mem_range] at hj ⊢; omega
    · intro k hk; simp only [shift, mem_range] at hk ⊢; omega
    · intro j hj; simp only [chainIdx, mem_Icc, shift] at hj ⊢; omega
    · intro k _; rfl
  rw [hLHS, hRHS]
  exact H

/-! ### Corollary 1 (`cor:four`): Four-level relaxation -/

/-- Weighted Gaussian likelihood `W_j(y) = w_j φ(y - s_j)` for `|j| ≤ n`, and `0` otherwise. -/
def chainWeightFn (n : ℕ) (w s : ℤ → ℝ) (j : ℤ) (y : ℝ) : ℝ :=
  if j ∈ chainIdx n then w j * phi (y - s j) else 0

lemma chainWeightFn_nonneg {n : ℕ} {w s : ℤ → ℝ}
    (hw : ∀ j ∈ chainIdx n, 0 ≤ w j) (j : ℤ) (y : ℝ) :
    0 ≤ chainWeightFn n w s j y := by
  unfold chainWeightFn
  split_ifs with h
  · exact mul_nonneg (hw j h) (phi_nonneg _)
  · exact le_rfl

lemma chainWeightFn_pos {n : ℕ} {w s : ℤ → ℝ}
    (hw : ∀ j ∈ chainIdx n, 0 < w j) {j : ℤ} (hj : j ∈ chainIdx n) (y : ℝ) :
    0 < chainWeightFn n w s j y := by
  simp [chainWeightFn, hj, mul_pos (hw j hj) (phi_pos _)]

/-- Pointwise optimal Bayes risk `min_v ∑_{|j| ≤ n} W_j(y) (v - s_j)²`. -/
def chainPointwiseRisk (n : ℕ) (w s : ℤ → ℝ) (y : ℝ) : ℝ :=
  ⨅ v : ℝ, ∑ j ∈ chainIdx n, chainWeightFn n w s j y * (v - s j) ^ 2

lemma chainPointwiseRisk_eq_posterior (n : ℕ) (w s : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) (y : ℝ) :
    let W := fun j => chainWeightFn n w s j y
    let S := ∑ j ∈ chainIdx n, W j
    let vstar := (∑ j ∈ chainIdx n, W j * s j) / S
    chainPointwiseRisk n w s y = ∑ j ∈ chainIdx n, W j * (vstar - s j) ^ 2 := by
  intro W S vstar
  have hS : 0 < S := by
    refine sum_pos (fun j hj => chainWeightFn_pos hw hj y) ⟨0, by simp [chainIdx]⟩
  have hquad : ∀ v : ℝ, ∑ j ∈ chainIdx n, W j * (v - s j) ^ 2 =
      ∑ j ∈ chainIdx n, W j * (vstar - s j) ^ 2 + S * (v - vstar) ^ 2 := by
    intro v
    have h1 : ∀ j ∈ chainIdx n, W j * (v - s j) ^ 2 =
        W j * (vstar - s j) ^ 2 + 2 * (v - vstar) * (W j * (vstar - s j)) +
        W j * (v - vstar) ^ 2 := fun j _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    have hzero : ∑ j ∈ chainIdx n, W j * (vstar - s j) = 0 := by
      have : ∀ j ∈ chainIdx n, W j * (vstar - s j) = W j * vstar - W j * s j :=
        fun j _ => by ring
      rw [sum_congr rfl this, sum_sub_distrib, ← sum_mul]
      dsimp only [vstar]
      rw [mul_div_cancel₀ _ hS.ne', sub_self]
    rw [hzero, mul_zero, add_zero]
  unfold chainPointwiseRisk
  apply le_antisymm
  · refine ciInf_le ⟨0, ?_⟩ vstar
    rintro _ ⟨v, rfl⟩
    exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_nonneg (fun k hk => (hw k hk).le) j y) (sq_nonneg _)
  · refine le_ciInf fun v => ?_
    rw [hquad v]
    linarith [mul_nonneg hS.le (sq_nonneg (v - vstar))]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ y : ℝ, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : ℝ, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a t))
      (integrable_sum_finset t f fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma integrable_chainPointwiseRisk (n : ℕ) (w s : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) :
    Integrable (chainPointwiseRisk n w s) := by
  have hcont : Continuous (chainPointwiseRisk n w s) := by
    have heq : chainPointwiseRisk n w s = fun y =>
        let W := fun j => chainWeightFn n w s j y
        let S := ∑ j ∈ chainIdx n, W j
        let vstar := (∑ j ∈ chainIdx n, W j * s j) / S
        ∑ j ∈ chainIdx n, W j * (vstar - s j) ^ 2 := by
      ext y; exact chainPointwiseRisk_eq_posterior n w s hw y
    rw [heq]
    have hWcont : ∀ j ∈ chainIdx n, Continuous (fun y => chainWeightFn n w s j y) := by
      intro j hj
      simp only [chainWeightFn, hj, ↓reduceIte]
      exact continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const))
    have hScont : Continuous (fun y => ∑ j ∈ chainIdx n, chainWeightFn n w s j y) :=
      continuous_sum_finset _ _ hWcont
    have hSpos : ∀ y, ∑ j ∈ chainIdx n, chainWeightFn n w s j y ≠ 0 := fun y =>
      (sum_pos (fun j hj => chainWeightFn_pos hw hj y) ⟨0, by simp [chainIdx]⟩).ne'
    have hvcont : Continuous (fun y =>
        (∑ j ∈ chainIdx n, chainWeightFn n w s j y * s j) /
          ∑ j ∈ chainIdx n, chainWeightFn n w s j y) :=
      (continuous_sum_finset _ _ fun j hj => (hWcont j hj).mul continuous_const).div hScont hSpos
    exact continuous_sum_finset _ _ fun j hj =>
      (hWcont j hj).mul ((hvcont.sub continuous_const).pow 2)
  -- Dominated by setting v = 0: ∑ j, w j * (s j)^2 * phi (y - s j)
  have hdom : Integrable (fun y => ∑ j ∈ chainIdx n, w j * (s j) ^ 2 * phi (y - s j)) :=
    integrable_sum_finset _ _ fun j _ =>
      (integrable_phi.comp_sub_right (s j)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hnn : 0 ≤ chainPointwiseRisk n w s y := by
    rw [chainPointwiseRisk_eq_posterior n w s hw y]
    exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_pos hw hj y).le (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have h0 : chainPointwiseRisk n w s y ≤
      ∑ j ∈ chainIdx n, chainWeightFn n w s j y * (0 - s j) ^ 2 := by
    refine ciInf_le ⟨0, ?_⟩ 0
    rintro _ ⟨v, rfl⟩
    exact sum_nonneg fun j hj => mul_nonneg (chainWeightFn_pos hw hj y).le (sq_nonneg _)
  refine h0.trans_eq ?_
  refine sum_congr rfl fun j hj => ?_
  simp only [chainWeightFn, hj, ↓reduceIte, zero_sub, neg_sq]; ring

lemma integrable_four_level_link (n : ℕ) (w s : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) (i : ℤ) :
    Integrable (fun y : ℝ =>
      psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
          (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y)) := by
  have hWcont : ∀ j : ℤ, Continuous (fun y => chainWeightFn n w s j y) := by
    intro j
    unfold chainWeightFn
    split_ifs
    · exact continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const))
    · exact continuous_const
  have hWint : ∀ j : ℤ, Integrable (fun y => chainWeightFn n w s j y) := by
    intro j
    unfold chainWeightFn
    split_ifs
    · exact (integrable_phi.comp_sub_right (s j)).const_mul _
    · exact integrable_zero _ _ _
  have hWnn : ∀ j y, 0 ≤ chainWeightFn n w s j y :=
    fun j y => chainWeightFn_nonneg (fun k hk => (hw k hk).le) j y
  have hmeas : AEStronglyMeasurable (fun y : ℝ =>
      psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
          (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y)) volume := by
    have hm1 := (hWcont (i - 1)).measurable.add (hWcont i).measurable
    have hm2 := (hWcont (i + 1)).measurable.add (hWcont (i + 2)).measurable
    exact ((hm1.mul hm2).div (hm1.add hm2)).aestronglyMeasurable
  refine ((hWint (i - 1)).add (hWint i)).mono' hmeas ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (psi_nonneg (add_nonneg (hWnn _ _) (hWnn _ _)) (add_nonneg (hWnn _ _) (hWnn _ _)))]
  exact psi_le_left (add_nonneg (hWnn _ _) (hWnn _ _)) (add_nonneg (hWnn _ _) (hWnn _ _))

/-- **Corollary 1 (`cor:four`)**: Four-level relaxation of the chain Bayes risk. -/
theorem four_level_relaxation (n : ℕ) (w s : ℤ → ℝ)
    (hs : ∀ i ∈ linkIdx n, s i ≤ s (i + 1))
    (hw : ∀ j ∈ chainIdx n, 0 < w j) :
    ∑ i ∈ linkIdx n, (s (i + 1) - s i) ^ 2 *
      ∫ y : ℝ, psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
                   (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y) ≤
      ∫ y : ℝ, chainPointwiseRisk n w s y := by
  have hint_sum : Integrable (fun y : ℝ => ∑ i ∈ linkIdx n, (s (i + 1) - s i) ^ 2 *
      psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
          (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y)) :=
    integrable_sum_finset _ _ fun i _ => (integrable_four_level_link n w s hw i).const_mul _
  have hrw : ∑ i ∈ linkIdx n, (s (i + 1) - s i) ^ 2 *
      ∫ y : ℝ, psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
                   (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y) =
      ∫ y : ℝ, ∑ i ∈ linkIdx n, (s (i + 1) - s i) ^ 2 *
        psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
            (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y) := by
    rw [integral_sum_finset _ _ (fun i _ => (integrable_four_level_link n w s hw i).const_mul _)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  rw [hrw]
  refine integral_mono hint_sum (integrable_chainPointwiseRisk n w s hw) fun y => ?_
  rw [chainPointwiseRisk_eq_posterior n w s hw y]
  exact cumulative_link_bound_four_level n s (fun j => chainWeightFn n w s j y) hs
    (fun j hj => (chainWeightFn_pos hw hj y).le)
    (fun j hj => by simp [chainWeightFn, hj]) _

/-! ### Lemma 3 (`lem:split`): Supermodular split -/

/-- **Lemma 3 (`lem:split`)**: Supermodular split of `ψ(A + A₁, B + B₁)`. -/
theorem supermodular_split {A B A₁ B₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) :
    psi A B + A₁ * B ^ 2 / ((A + A₁ + B) * (A + B)) +
      B₁ * A ^ 2 / ((A + B + B₁) * (A + B)) ≤ psi (A + A₁) (B + B₁) := by
  have inc : ∀ u v w : ℝ, 0 < u → 0 < v → 0 ≤ w →
      psi (u + w) v = psi u v + w * v ^ 2 / ((u + w + v) * (u + v)) := by
    intro u v w hu hv hw
    unfold psi
    field_simp
    ring
  rw [inc A (B + B₁) A₁ hA (by positivity) hA₁, psi_comm A (B + B₁),
    inc B A B₁ hB hA hB₁, psi_comm B A,
    show B + B₁ + A = A + B + B₁ by ring, add_comm B A]
  have ratio : ∀ u : ℝ, 0 < u → B / (u + B) ≤ (B + B₁) / (u + (B + B₁)) := by
    intro u hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hprod : (B / (A + A₁ + B)) * (B / (A + B)) ≤
      ((B + B₁) / (A + A₁ + (B + B₁))) * ((B + B₁) / (A + (B + B₁))) :=
    mul_le_mul (ratio (A + A₁) (by positivity)) (ratio A hA) (by positivity) (by positivity)
  have H := mul_le_mul_of_nonneg_left hprod hA₁
  have hL : A₁ * (B / (A + A₁ + B) * (B / (A + B))) =
      A₁ * B ^ 2 / ((A + A₁ + B) * (A + B)) := by
    rw [div_mul_div_comm, ← mul_div_assoc, ← sq]
  have hR : A₁ * ((B + B₁) / (A + A₁ + (B + B₁)) * ((B + B₁) / (A + (B + B₁)))) =
      A₁ * (B + B₁) ^ 2 / ((A + A₁ + (B + B₁)) * (A + (B + B₁))) := by
    rw [div_mul_div_comm, ← mul_div_assoc, ← sq]
  rw [hL, hR] at H
  linarith

/-! ### Lemma 7 (`lem:mono`): Monotone integrands -/

/-- Left-correction kernel `A₁ B² / ((A + A₁ + B)(A + B))`. -/
def dlKernel (A A₁ B : ℝ) : ℝ :=
  A₁ * B ^ 2 / ((A + A₁ + B) * (A + B))

/-- Right-correction kernel `B₁ A² / ((A + B + B₁)(A + B))`. -/
def drKernel (A B B₁ : ℝ) : ℝ :=
  B₁ * A ^ 2 / ((A + B + B₁) * (A + B))

lemma dlKernel_nonneg {A A₁ B : ℝ} (hA : 0 < A) (hA₁ : 0 ≤ A₁) (hB : 0 < B) :
    0 ≤ dlKernel A A₁ B := by
  unfold dlKernel; positivity

lemma drKernel_nonneg {A B B₁ : ℝ} (hA : 0 < A) (hB : 0 < B) (hB₁ : 0 ≤ B₁) :
    0 ≤ drKernel A B B₁ := by
  unfold drKernel; positivity

/-- **Lemma 7 (`lem:mono`)**, part 1a: `dlKernel` is nondecreasing in `A₁`. -/
theorem dl_integrand_mono_A1 {A B A₁ A₁' : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hA₁ : 0 ≤ A₁) (h : A₁ ≤ A₁') :
    dlKernel A A₁ B ≤ dlKernel A A₁' B := by
  have hA₁' : 0 ≤ A₁' := hA₁.trans h
  unfold dlKernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : A₁' * B ^ 2 * ((A + A₁ + B) * (A + B)) -
      A₁ * B ^ 2 * ((A + A₁' + B) * (A + B)) =
      (A₁' - A₁) * B ^ 2 * (A + B) ^ 2 := by ring
  have h2 : 0 ≤ (A₁' - A₁) * B ^ 2 * (A + B) ^ 2 := by positivity
  linarith

/-- **Lemma 7 (`lem:mono`)**, part 1b: `dlKernel` is nondecreasing in `B`. -/
theorem dl_integrand_mono_B {A A₁ B B' : ℝ}
    (hA : 0 < A) (hA₁ : 0 ≤ A₁) (hB : 0 < B) (h : B ≤ B') :
    dlKernel A A₁ B ≤ dlKernel A A₁ B' := by
  have hB' : 0 < B' := hB.trans_le h
  unfold dlKernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : A₁ * B' ^ 2 * ((A + A₁ + B) * (A + B)) -
      A₁ * B ^ 2 * ((A + A₁ + B') * (A + B')) =
      A₁ * (B' - B) * ((A + A₁) * A * (B' + B) + (2 * A + A₁) * B * B') := by ring
  have hpos : 0 ≤ (A + A₁) * A * (B' + B) + (2 * A + A₁) * B * B' := by positivity
  have hprod : 0 ≤ A₁ * (B' - B) * ((A + A₁) * A * (B' + B) + (2 * A + A₁) * B * B') :=
    mul_nonneg (mul_nonneg hA₁ (sub_nonneg.mpr h)) hpos
  linarith

/-- **Lemma 7 (`lem:mono`)**, part 1c: `dlKernel` is nonincreasing in `A`. -/
theorem dl_integrand_anti_A {A A' A₁ B : ℝ}
    (hA : 0 < A) (hA₁ : 0 ≤ A₁) (hB : 0 < B) (h : A ≤ A') :
    dlKernel A' A₁ B ≤ dlKernel A A₁ B := by
  have hA' : 0 < A' := hA.trans_le h
  unfold dlKernel
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

/-- **Lemma 7 (`lem:mono`)**, part 2a: `drKernel` is nondecreasing in `B₁`. -/
theorem dr_integrand_mono_B1 {A B B₁ B₁' : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hB₁ : 0 ≤ B₁) (h : B₁ ≤ B₁') :
    drKernel A B B₁ ≤ drKernel A B B₁' := by
  have heq : ∀ x, drKernel A B x = dlKernel B x A := fun x => by
    unfold drKernel dlKernel; congr 1; ring
  rw [heq, heq]
  exact dl_integrand_mono_A1 hB hA hB₁ h

/-- **Lemma 7 (`lem:mono`)**, part 2b: `drKernel` is nondecreasing in `A`. -/
theorem dr_integrand_mono_A {A A' B B₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hB₁ : 0 ≤ B₁) (h : A ≤ A') :
    drKernel A B B₁ ≤ drKernel A' B B₁ := by
  have heq : ∀ x, drKernel x B B₁ = dlKernel B B₁ x := fun x => by
    unfold drKernel dlKernel; congr 1; ring
  rw [heq, heq]
  exact dl_integrand_mono_B hB hB₁ hA h

/-- **Lemma 7 (`lem:mono`)**, part 2c: `drKernel` is nonincreasing in `B`. -/
theorem dr_integrand_anti_B {A B B' B₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hB₁ : 0 ≤ B₁) (h : B ≤ B') :
    drKernel A B' B₁ ≤ drKernel A B B₁ := by
  have heq : ∀ x, drKernel A x B₁ = dlKernel x B₁ A := fun x => by
    unfold drKernel dlKernel; congr 1; ring
  rw [heq, heq]
  exact dl_integrand_anti_A hB hB₁ hA h

/-! ### Four-level objective `T_4`, split terms `DL`, `DR`, and eq. (13) -/

/-- Feasible displacement set `𝒰 = {u : d + u_{i+1} - u_i ≥ 0 ∀ i ∈ linkIdx n}`. -/
def feasibleDisp (d : ℝ) (n : ℕ) : Set (ℤ → ℝ) :=
  {u | ∀ i ∈ linkIdx n, 0 ≤ d + u (i + 1) - u i}

/-- Four-level objective `T_4(w; u)` from eq. (9), centred at `x_i = i * d` (translation-invariant). -/
def T_four (k d : ℝ) (n : ℕ) (w u : ℤ → ℝ) : ℝ :=
  let s : ℤ → ℝ := fun j => (j : ℝ) * d + u j
  ∑ i ∈ chainIdx n, k ^ 2 * w i * (u i) ^ 2 +
    ∑ i ∈ linkIdx n, (d + u (i + 1) - u i) ^ 2 *
      ∫ y : ℝ, psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
                   (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y)

/-- Left three-point correction `D^L_i(g, t)` from eq. (11). -/
def DL (n : ℕ) (w : ℤ → ℝ) (i : ℤ) (g t : ℝ) : ℝ :=
  if i - 1 ∈ chainIdx n then
    t ^ 2 * ∫ y : ℝ, dlKernel (w i * phi y) (w (i - 1) * phi (y + g)) (w (i + 1) * phi (y - t))
  else 0

/-- Right three-point correction `D^R_i(t, g)` from eq. (12). -/
def DR (n : ℕ) (w : ℤ → ℝ) (i : ℤ) (t g : ℝ) : ℝ :=
  if i + 2 ∈ chainIdx n then
    t ^ 2 * ∫ y : ℝ, drKernel (w i * phi y) (w (i + 1) * phi (y - t)) (w (i + 2) * phi (y - t - g))
  else 0

/-- Split relaxation `T(w; u)` from eq. (13). -/
def T_split (k d : ℝ) (n : ℕ) (w u : ℤ → ℝ) : ℝ :=
  ∑ i ∈ chainIdx n, k ^ 2 * w i * (u i) ^ 2 +
    ∑ i ∈ linkIdx n,
      (F_bin (w i) (w (i + 1)) (d + u (i + 1) - u i) +
       DL n w i (d + u i - u (i - 1)) (d + u (i + 1) - u i) +
       DR n w i (d + u (i + 1) - u i) (d + u (i + 2) - u (i + 1)))

lemma integrable_dlKernel_gauss {a a₁ b : ℝ} (ha : 0 < a) (ha₁ : 0 ≤ a₁) (hb : 0 < b) (g t : ℝ) :
    Integrable (fun y : ℝ => dlKernel (a * phi y) (a₁ * phi (y + g)) (b * phi (y - t))) := by
  have hcont : Continuous (fun y : ℝ => dlKernel (a * phi y) (a₁ * phi (y + g)) (b * phi (y - t))) := by
    unfold dlKernel
    have hA : Continuous (fun y => a * phi y) := continuous_const.mul continuous_phi
    have hA1 : Continuous (fun y => a₁ * phi (y + g)) :=
      continuous_const.mul (continuous_phi.comp (continuous_id.add continuous_const))
    have hB : Continuous (fun y => b * phi (y - t)) :=
      continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const))
    refine Continuous.div (hA1.mul (hB.pow 2)) (((hA.add hA1).add hB).mul (hA.add hB)) fun y => ?_
    have hp1 : 0 < a * phi y := mul_pos ha (phi_pos y)
    have hp2 : 0 ≤ a₁ * phi (y + g) := mul_nonneg ha₁ (phi_nonneg _)
    have hp3 : 0 < b * phi (y - t) := mul_pos hb (phi_pos _)
    exact (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp1 hp2) hp3.le)
      (add_pos hp1 hp3)).ne'
  refine ((integrable_phi.comp_sub_right t).const_mul b).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hA := mul_pos ha (phi_pos y)
  have hA1 := mul_nonneg ha₁ (phi_nonneg (y + g))
  have hB := mul_pos hb (phi_pos (y - t))
  rw [Real.norm_of_nonneg (dlKernel_nonneg hA hA1 hB)]
  unfold dlKernel
  rw [div_le_iff₀ (by positivity)]
  have : b * phi (y - t) * ((a * phi y + a₁ * phi (y + g) + b * phi (y - t)) * (a * phi y + b * phi (y - t))) -
      a₁ * phi (y + g) * (b * phi (y - t)) ^ 2 =
      b * phi (y - t) * ((a * phi y + b * phi (y - t)) ^ 2 + a * phi y * (a₁ * phi (y + g))) := by ring
  have hpos : 0 ≤ b * phi (y - t) * ((a * phi y + b * phi (y - t)) ^ 2 + a * phi y * (a₁ * phi (y + g))) := by
    positivity
  linarith

lemma integrable_drKernel_gauss {a b b₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hb₁ : 0 ≤ b₁) (t g : ℝ) :
    Integrable (fun y : ℝ => drKernel (a * phi y) (b * phi (y - t)) (b₁ * phi (y - t - g))) := by
  have hcont : Continuous (fun y : ℝ => drKernel (a * phi y) (b * phi (y - t)) (b₁ * phi (y - t - g))) := by
    unfold drKernel
    have hA : Continuous (fun y => a * phi y) := continuous_const.mul continuous_phi
    have hB : Continuous (fun y => b * phi (y - t)) :=
      continuous_const.mul (continuous_phi.comp (continuous_id.sub continuous_const))
    have hB1 : Continuous (fun y => b₁ * phi (y - t - g)) :=
      continuous_const.mul (continuous_phi.comp ((continuous_id.sub continuous_const).sub continuous_const))
    refine Continuous.div (hB1.mul (hA.pow 2)) (((hA.add hB).add hB1).mul (hA.add hB)) fun y => ?_
    have hp1 : 0 < a * phi y := mul_pos ha (phi_pos y)
    have hp2 : 0 < b * phi (y - t) := mul_pos hb (phi_pos _)
    have hp3 : 0 ≤ b₁ * phi (y - t - g) := mul_nonneg hb₁ (phi_nonneg _)
    exact (mul_pos (add_pos_of_pos_of_nonneg (add_pos hp1 hp2) hp3)
      (add_pos hp1 hp2)).ne'
  refine (integrable_phi.const_mul a).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hA := mul_pos ha (phi_pos y)
  have hB := mul_pos hb (phi_pos (y - t))
  have hB1 := mul_nonneg hb₁ (phi_nonneg (y - t - g))
  rw [Real.norm_of_nonneg (drKernel_nonneg hA hB hB1)]
  unfold drKernel
  rw [div_le_iff₀ (by positivity)]
  have : a * phi y * ((a * phi y + b * phi (y - t) + b₁ * phi (y - t - g)) * (a * phi y + b * phi (y - t))) -
      b₁ * phi (y - t - g) * (a * phi y) ^ 2 =
      a * phi y * ((a * phi y + b * phi (y - t)) ^ 2 + b * phi (y - t) * (b₁ * phi (y - t - g))) := by ring
  have hpos : 0 ≤ a * phi y * ((a * phi y + b * phi (y - t)) ^ 2 + b * phi (y - t) * (b₁ * phi (y - t - g))) := by
    positivity
  linarith

/-- Equation (13): `T(w; u) ≤ T_4(w; u)` for all positive weights `w` and all `u`. -/
theorem T_split_le_T_four (k d : ℝ) (n : ℕ) (w u : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) :
    T_split k d n w u ≤ T_four k d n w u := by
  unfold T_split T_four
  dsimp only
  apply add_le_add_right
  refine sum_le_sum fun i hi => ?_
  set s : ℤ → ℝ := fun j => (j : ℝ) * d + u j
  set t := d + u (i + 1) - u i
  set gL := d + u i - u (i - 1)
  set gR := d + u (i + 2) - u (i + 1)
  have hi_mem : i ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
  have hi1_mem : i + 1 ∈ chainIdx n := by simp only [linkIdx, chainIdx, mem_Icc] at hi ⊢; omega
  have hs_shift : ∀ y : ℝ, y + s i - s i = y := fun y => by ring
  have hs_t : ∀ y : ℝ, y + s i - s (i + 1) = y - t := fun y => by
    simp only [s, t, Int.cast_add, Int.cast_one]; ring
  have hs_gL : ∀ y : ℝ, y + s i - s (i - 1) = y + gL := fun y => by
    simp only [s, gL, Int.cast_sub, Int.cast_one]; ring
  have hs_gR : ∀ y : ℝ, y + s i - s (i + 2) = y - t - gR := fun y => by
    simp only [s, t, gR, Int.cast_add, Int.cast_ofNat]; ring
  -- Shift the integral in T_four by s i
  have hshift := (integral_add_right_eq_self (μ := volume)
    (fun y => psi (chainWeightFn n w s (i - 1) y + chainWeightFn n w s i y)
                  (chainWeightFn n w s (i + 1) y + chainWeightFn n w s (i + 2) y)) (s i)).symm
  rw [hshift]
  have hA : ∀ y, chainWeightFn n w s i (y + s i) = w i * phi y := fun y => by
    simp [chainWeightFn, hi_mem, hs_shift]
  have hB : ∀ y, chainWeightFn n w s (i + 1) (y + s i) = w (i + 1) * phi (y - t) := fun y => by
    simp [chainWeightFn, hi1_mem, hs_t]
  have hA1 : ∀ y, chainWeightFn n w s (i - 1) (y + s i) =
      if i - 1 ∈ chainIdx n then w (i - 1) * phi (y + gL) else 0 := fun y => by
    simp [chainWeightFn, hs_gL]
  have hB1 : ∀ y, chainWeightFn n w s (i + 2) (y + s i) =
      if i + 2 ∈ chainIdx n then w (i + 2) * phi (y - t - gR) else 0 := fun y => by
    simp [chainWeightFn, hs_gR]
  set f1 : ℝ → ℝ := fun y => psi (w i * phi y) (w (i + 1) * phi (y - t))
  set f2 : ℝ → ℝ := fun y =>
    if i - 1 ∈ chainIdx n then dlKernel (w i * phi y) (w (i - 1) * phi (y + gL)) (w (i + 1) * phi (y - t))
    else 0
  set f3 : ℝ → ℝ := fun y =>
    if i + 2 ∈ chainIdx n then drKernel (w i * phi y) (w (i + 1) * phi (y - t)) (w (i + 2) * phi (y - t - gR))
    else 0
  have hf1 : Integrable f1 := integrable_psi_gauss (hw i hi_mem).le (hw (i + 1) hi1_mem).le t
  have hf2 : Integrable f2 := by
    by_cases h : i - 1 ∈ chainIdx n
    · simp only [f2, h, ↓reduceIte]
      exact integrable_dlKernel_gauss (hw i hi_mem) (hw _ h).le (hw (i + 1) hi1_mem) gL t
    · simp only [f2, h, ↓reduceIte]; exact integrable_zero _ _ _
  have hf3 : Integrable f3 := by
    by_cases h : i + 2 ∈ chainIdx n
    · simp only [f3, h, ↓reduceIte]
      exact integrable_drKernel_gauss (hw i hi_mem) (hw (i + 1) hi1_mem) (hw _ h).le t gR
    · simp only [f3, h, ↓reduceIte]; exact integrable_zero _ _ _
  have hLHS : F_bin (w i) (w (i + 1)) t + DL n w i gL t + DR n w i t gR =
      t ^ 2 * ∫ y : ℝ, (f1 y + f2 y + f3 y) := by
    have hint_eq : ∫ y : ℝ, (f1 y + f2 y + f3 y) = (∫ y : ℝ, f1 y) + (∫ y : ℝ, f2 y) + (∫ y : ℝ, f3 y) := by
      have h12 := integral_add hf1 hf2
      have h123 := integral_add (hf1.add hf2) hf3
      exact h123.trans (congrArg (· + ∫ y : ℝ, f3 y) h12)
    rw [hint_eq]
    by_cases hL : i - 1 ∈ chainIdx n <;> by_cases hR : i + 2 ∈ chainIdx n <;>
      simp only [F_bin, DL, DR, f1, f2, f3, hL, hR, ↓reduceIte, integral_zero] <;> ring
  rw [hLHS]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  refine integral_mono ((hf1.add hf2).add hf3)
    ((integrable_four_level_link n w s hw i).comp_add_right (s i)) fun y => ?_
  rw [hA y, hB y, hA1 y, hB1 y]
  have hAp : 0 < w i * phi y := mul_pos (hw i hi_mem) (phi_pos y)
  have hBp : 0 < w (i + 1) * phi (y - t) := mul_pos (hw (i + 1) hi1_mem) (phi_pos _)
  set A1v := if i - 1 ∈ chainIdx n then w (i - 1) * phi (y + gL) else 0
  set B1v := if i + 2 ∈ chainIdx n then w (i + 2) * phi (y - t - gR) else 0
  have hA1nn : 0 ≤ A1v := by
    dsimp only [A1v]; split_ifs with h
    · exact mul_nonneg (hw _ h).le (phi_nonneg _)
    · exact le_rfl
  have hB1nn : 0 ≤ B1v := by
    dsimp only [B1v]; split_ifs with h
    · exact mul_nonneg (hw _ h).le (phi_nonneg _)
    · exact le_rfl
  have hsp := supermodular_split hAp hBp hA1nn hB1nn
  rw [add_comm (w i * phi y) A1v] at hsp
  refine le_trans ?_ hsp
  have hf2_eq : f2 y = dlKernel (w i * phi y) A1v (w (i + 1) * phi (y - t)) := by
    dsimp only [f2, A1v]; split_ifs <;> simp [dlKernel]
  have hf3_eq : f3 y = drKernel (w i * phi y) (w (i + 1) * phi (y - t)) B1v := by
    dsimp only [f3, B1v]; split_ifs <;> simp [drKernel]
  rw [hf2_eq, hf3_eq]
  unfold f1 dlKernel drKernel
  rw [add_comm (w i * phi y) A1v]

/-- Relaxed value function `G(w) = inf_{u ∈ 𝒰} T_4(w; u)`. -/
def G_four (k d : ℝ) (n : ℕ) (w : ℤ → ℝ) : ℝ :=
  ⨅ u : {u : ℤ → ℝ // u ∈ feasibleDisp d n}, T_four k d n w u.1

lemma T_four_nonneg (k d : ℝ) (n : ℕ) (w u : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) : 0 ≤ T_four k d n w u := by
  unfold T_four
  refine add_nonneg (sum_nonneg fun i hi => by positivity [hw i hi])
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun y => ?_))
  exact psi_nonneg
    (add_nonneg (chainWeightFn_nonneg (fun j hj => (hw j hj).le) _ y)
                (chainWeightFn_nonneg (fun j hj => (hw j hj).le) _ y))
    (add_nonneg (chainWeightFn_nonneg (fun j hj => (hw j hj).le) _ y)
                (chainWeightFn_nonneg (fun j hj => (hw j hj).le) _ y))

lemma T_four_mono (k d : ℝ) (n : ℕ) (w w' u : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) (hw' : ∀ j ∈ chainIdx n, 0 < w' j)
    (hle : ∀ j ∈ chainIdx n, w j ≤ w' j) :
    T_four k d n w u ≤ T_four k d n w' u := by
  unfold T_four
  refine add_le_add (sum_le_sum fun i hi => ?_) (sum_le_sum fun i _ => ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle i hi) (sq_nonneg k)) (sq_nonneg _)
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine integral_mono (integrable_four_level_link n w _ hw i)
      (integrable_four_level_link n w' _ hw' i) fun y => ?_
    have hWle : ∀ j, chainWeightFn n w (fun j => (j : ℝ) * d + u j) j y ≤
        chainWeightFn n w' (fun j => (j : ℝ) * d + u j) j y := fun j => by
      unfold chainWeightFn; split_ifs with hj
      · exact mul_le_mul_of_nonneg_right (hle j hj) (phi_nonneg _)
      · exact le_rfl
    have hWnn : ∀ j, 0 ≤ chainWeightFn n w (fun j => (j : ℝ) * d + u j) j y :=
      fun j => chainWeightFn_nonneg (fun k hk => (hw k hk).le) j y
    have hWnn' : ∀ j, 0 ≤ chainWeightFn n w' (fun j => (j : ℝ) * d + u j) j y :=
      fun j => chainWeightFn_nonneg (fun k hk => (hw' k hk).le) j y
    exact (psi_mono_left (add_nonneg (hWnn _) (hWnn _))
      (add_le_add (hWle _) (hWle _)) (add_nonneg (hWnn _) (hWnn _))).trans
      (psi_mono_right (add_nonneg (hWnn' _) (hWnn' _))
        (add_nonneg (hWnn _) (hWnn _)) (add_le_add (hWle _) (hWle _)))

lemma T_four_pos_hom (k d : ℝ) (n : ℕ) {c : ℝ} (hc : 0 < c) (w u : ℤ → ℝ) :
    T_four k d n (fun j => c * w j) u = c * T_four k d n w u := by
  unfold T_four
  dsimp only
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => by ring
  · refine sum_congr rfl fun i _ => ?_
    have hW : ∀ j y, chainWeightFn n (fun j => c * w j) (fun j => (j : ℝ) * d + u j) j y =
        c * chainWeightFn n w (fun j => (j : ℝ) * d + u j) j y := fun j y => by
      unfold chainWeightFn; split_ifs <;> ring
    simp_rw [hW, ← mul_add, psi_pos_hom hc.le, integral_const_mul]
    ring

lemma T_four_concave (k d : ℝ) (n : ℕ) (w₁ w₂ u : ℤ → ℝ) {θ : ℝ}
    (hw₁ : ∀ j ∈ chainIdx n, 0 < w₁ j) (hw₂ : ∀ j ∈ chainIdx n, 0 < w₂ j)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * T_four k d n w₁ u + θ * T_four k d n w₂ u ≤
      T_four k d n (fun j => (1 - θ) * w₁ j + θ * w₂ j) u := by
  set w := fun j => (1 - θ) * w₁ j + θ * w₂ j
  have hw : ∀ j ∈ chainIdx n, 0 < w j := fun j hj => by
    dsimp only [w]
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using hw₁ j hj
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ1) (hw₁ j hj).le)
        (mul_pos hpos (hw₂ j hj))
  unfold T_four
  dsimp only
  rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
  have hctrl' : ∑ i ∈ chainIdx n, (1 - θ) * (k ^ 2 * w₁ i * u i ^ 2) +
      ∑ i ∈ chainIdx n, θ * (k ^ 2 * w₂ i * u i ^ 2) =
      ∑ i ∈ chainIdx n, k ^ 2 * w i * u i ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => by dsimp only [w]; ring
  have hlink : ∑ i ∈ linkIdx n, (1 - θ) * ((d + u (i + 1) - u i) ^ 2 *
        ∫ y : ℝ, psi (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i - 1) y +
                      chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) i y)
                     (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 1) y +
                      chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 2) y)) +
      ∑ i ∈ linkIdx n, θ * ((d + u (i + 1) - u i) ^ 2 *
        ∫ y : ℝ, psi (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i - 1) y +
                      chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) i y)
                     (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 1) y +
                      chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 2) y)) ≤
      ∑ i ∈ linkIdx n, (d + u (i + 1) - u i) ^ 2 *
        ∫ y : ℝ, psi (chainWeightFn n w (fun j => (j : ℝ) * d + u j) (i - 1) y +
                      chainWeightFn n w (fun j => (j : ℝ) * d + u j) i y)
                     (chainWeightFn n w (fun j => (j : ℝ) * d + u j) (i + 1) y +
                      chainWeightFn n w (fun j => (j : ℝ) * d + u j) (i + 2) y) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hint1 := integrable_four_level_link n w₁ (fun j => (j : ℝ) * d + u j) hw₁ i
    have hint2 := integrable_four_level_link n w₂ (fun j => (j : ℝ) * d + u j) hw₂ i
    have hint := integrable_four_level_link n w (fun j => (j : ℝ) * d + u j) hw i
    set I1 := ∫ y : ℝ, psi (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i - 1) y +
                      chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) i y)
                     (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 1) y +
                      chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 2) y)
    set I2 := ∫ y : ℝ, psi (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i - 1) y +
                      chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) i y)
                     (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 1) y +
                      chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 2) y)
    rw [show (1 - θ) * ((d + u (i + 1) - u i) ^ 2 * I1) + θ * ((d + u (i + 1) - u i) ^ 2 * I2) =
        (d + u (i + 1) - u i) ^ 2 * ((1 - θ) * I1 + θ * I2) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    dsimp only [I1, I2]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    refine integral_mono ((hint1.const_mul _).add (hint2.const_mul _)) hint fun y => ?_
    have hWcomb : ∀ j, chainWeightFn n w (fun j => (j : ℝ) * d + u j) j y =
        (1 - θ) * chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) j y +
        θ * chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) j y := fun j => by
      unfold chainWeightFn; dsimp only [w]; split_ifs <;> ring
    simp_rw [hWcomb]
    have h1 : ((1 - θ) * chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i - 1) y +
        θ * chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i - 1) y) +
        ((1 - θ) * chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) i y +
        θ * chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) i y) =
        (1 - θ) * (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i - 1) y +
                   chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) i y) +
        θ * (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i - 1) y +
             chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) i y) := by ring
    have h2 : ((1 - θ) * chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 1) y +
        θ * chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 1) y) +
        ((1 - θ) * chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 2) y +
        θ * chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 2) y) =
        (1 - θ) * (chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 1) y +
                   chainWeightFn n w₁ (fun j => (j : ℝ) * d + u j) (i + 2) y) +
        θ * (chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 1) y +
             chainWeightFn n w₂ (fun j => (j : ℝ) * d + u j) (i + 2) y) := by ring
    rw [h1, h2]
    exact psi_concave_comb
      (add_nonneg (chainWeightFn_nonneg (fun k hk => (hw₁ k hk).le) _ y)
                  (chainWeightFn_nonneg (fun k hk => (hw₁ k hk).le) _ y))
      (add_nonneg (chainWeightFn_nonneg (fun k hk => (hw₁ k hk).le) _ y)
                  (chainWeightFn_nonneg (fun k hk => (hw₁ k hk).le) _ y))
      (add_nonneg (chainWeightFn_nonneg (fun k hk => (hw₂ k hk).le) _ y)
                  (chainWeightFn_nonneg (fun k hk => (hw₂ k hk).le) _ y))
      (add_nonneg (chainWeightFn_nonneg (fun k hk => (hw₂ k hk).le) _ y)
                  (chainWeightFn_nonneg (fun k hk => (hw₂ k hk).le) _ y))
      hθ0 hθ1
  linarith

lemma feasibleDisp_nonempty {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    Nonempty {u : ℤ → ℝ // u ∈ feasibleDisp d n} :=
  ⟨⟨0, fun _ _ => by simp [hd]⟩⟩

lemma G_four_bddBelow (k d : ℝ) (n : ℕ) (w : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) :
    BddBelow (Set.range fun u : {u : ℤ → ℝ // u ∈ feasibleDisp d n} => T_four k d n w u.1) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact T_four_nonneg k d n w u.1 hw⟩

lemma G_four_nonneg (k d : ℝ) (n : ℕ) (w : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) : 0 ≤ G_four k d n w := by
  unfold G_four
  by_cases hne : Nonempty {u : ℤ → ℝ // u ∈ feasibleDisp d n}
  · exact le_ciInf fun u => T_four_nonneg k d n w u.1 hw
  · have : IsEmpty {u : ℤ → ℝ // u ∈ feasibleDisp d n} := not_nonempty_iff.mp hne
    rw [Real.iInf_of_isEmpty]

lemma G_four_mono (k d : ℝ) (hd : 0 ≤ d) (n : ℕ) (w w' : ℤ → ℝ)
    (hw : ∀ j ∈ chainIdx n, 0 < w j) (hw' : ∀ j ∈ chainIdx n, 0 < w' j)
    (hle : ∀ j ∈ chainIdx n, w j ≤ w' j) :
    G_four k d n w ≤ G_four k d n w' := by
  have := feasibleDisp_nonempty hd n
  exact ciInf_mono (G_four_bddBelow k d n w hw) fun u => T_four_mono k d n w w' u.1 hw hw' hle

lemma G_four_pos_hom (k d : ℝ) (hd : 0 ≤ d) (n : ℕ) {c : ℝ} (hc : 0 < c) (w : ℤ → ℝ) :
    G_four k d n (fun j => c * w j) = c * G_four k d n w := by
  have := feasibleDisp_nonempty hd n
  unfold G_four
  simp_rw [T_four_pos_hom k d n hc]
  exact (Real.mul_iInf_of_nonneg hc.le _).symm

lemma G_four_concave (k d : ℝ) (hd : 0 ≤ d) (n : ℕ) (w₁ w₂ : ℤ → ℝ) {θ : ℝ}
    (hw₁ : ∀ j ∈ chainIdx n, 0 < w₁ j) (hw₂ : ∀ j ∈ chainIdx n, 0 < w₂ j)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * G_four k d n w₁ + θ * G_four k d n w₂ ≤
      G_four k d n (fun j => (1 - θ) * w₁ j + θ * w₂ j) := by
  have := feasibleDisp_nonempty hd n
  refine le_ciInf fun u => ?_
  have h1 : G_four k d n w₁ ≤ T_four k d n w₁ u.1 := ciInf_le (G_four_bddBelow k d n w₁ hw₁) u
  have h2 : G_four k d n w₂ ≤ T_four k d n w₂ u.1 := ciInf_le (G_four_bddBelow k d n w₂ hw₂) u
  calc (1 - θ) * G_four k d n w₁ + θ * G_four k d n w₂
      ≤ (1 - θ) * T_four k d n w₁ u.1 + θ * T_four k d n w₂ u.1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hθ1))
                   (mul_le_mul_of_nonneg_left h2 hθ0)
    _ ≤ T_four k d n (fun j => (1 - θ) * w₁ j + θ * w₂ j) u.1 :=
        T_four_concave k d n w₁ w₂ u.1 hw₁ hw₂ hθ0 hθ1

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
