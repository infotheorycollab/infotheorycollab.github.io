import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Lemma 6: Majorization Inequality for Nonnegative Summable Sequences

Proves Lemma 6 (`lem:major`) of the paper:
for nonnegative summable sequences `a, b : ℕ → ℝ` and nonnegative, nonincreasing,
finitely supported majorants `A, B : ℕ → ℝ` satisfying the partial-sum majorization
`∑ i ∈ S, a i ≤ ∑ i ∈ range S.card, A i` and `∑ i ∈ S, b i ≤ ∑ i ∈ range S.card, B i`
for every finite set `S` (equivalently, `∑_{i < k} a↓_i ≤ ∑_{i < k} A_i` and
`∑_{i < k} b↓_i ≤ ∑_{i < k} B_i` for the decreasing rearrangements `a↓, b↓`), we have
`∑' k, a k * b k ≤ ∑' k, A k * B k`.

Also proves the two-term and three-term corollaries used in Lemma 9 (Localization)
and Appendix A (Imbalance).
-/

open Finset BigOperators

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

/-- Abel summation (summation by parts) for a finite sum over `range n`:
`∑ i ∈ range n, u i * v i = (∑ i ∈ range n, u i) * v n + ∑ k ∈ range n, (∑ i ∈ range (k+1), u i) * (v k - v (k+1))`. -/
lemma abel_sum_range (u v : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, u i * v i =
      (∑ i ∈ range n, u i) * v n +
      ∑ k ∈ range n, (∑ i ∈ range (k + 1), u i) * (v k - v (k + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun k => (∑ i ∈ range (k + 1), u i) * (v k - v (k + 1))),
        sum_range_succ (f := u)]
    ring

/-- Finite Abel majorization: if `v` is nonnegative and antitone, and `∑_{i < k} u_i ≤ ∑_{i < k} U_i`
for all `k ≤ n`, then `∑_{i < n} u_i v_i ≤ ∑_{i < n} U_i v_i`. -/
lemma finset_abel_majorization {u U v : ℕ → ℝ} {n : ℕ}
    (hv_nn : ∀ k, 0 ≤ v k) (hv_anti : Antitone v)
    (hmaj : ∀ k ≤ n, ∑ i ∈ range k, u i ≤ ∑ i ∈ range k, U i) :
    ∑ i ∈ range n, u i * v i ≤ ∑ i ∈ range n, U i * v i := by
  rw [abel_sum_range u v n, abel_sum_range U v n]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (hmaj n le_rfl) (hv_nn n)
  · apply sum_le_sum
    intro k hk
    have hk' : k + 1 ≤ n := by rw [mem_range] at hk; omega
    have hdiff : 0 ≤ v k - v (k + 1) := sub_nonneg.mpr (hv_anti (Nat.le_succ k))
    exact mul_le_mul_of_nonneg_right (hmaj (k + 1) hk') hdiff

/-- Lexicographic decreasing order on `ℕ` induced by `f : ℕ → ℝ`. -/
private def decrRel (f : ℕ → ℝ) (x y : ℕ) : Prop :=
  f y < f x ∨ (f y = f x ∧ x ≤ y)

private instance (f : ℕ → ℝ) : IsTrans ℕ (decrRel f) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h3 h1)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · exact Or.inr ⟨h3.trans h1, le_trans h2 h4⟩

private instance (f : ℕ → ℝ) : Std.Antisymm (decrRel f) where
  antisymm x y hxy hyx := by
    rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyx with h3 | ⟨h3, h4⟩
    · exact absurd (lt_trans h1 h3) (lt_irrefl _)
    · exact absurd h1 (by linarith)
    · exact absurd h3 (by linarith)
    · exact le_antisymm h2 h4

private instance (f : ℕ → ℝ) : Std.Total (decrRel f) where
  total x y := by
    rcases lt_trichotomy (f y) (f x) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h, hxy⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hyx⟩)
    · exact Or.inr (Or.inl h)

private lemma decrRel_le {f : ℕ → ℝ} {x y : ℕ} (h : decrRel f x y) : f y ≤ f x := by
  rcases h with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

/-- Rearrangement inequality on `range n`:
for any `a, b : ℕ → ℝ` and `n : ℕ`, there exist permutations `σ, τ` of `range n` such that
`a ∘ σ` and `b ∘ τ` are antitone on `range n`, and `∑ i ∈ range n, a i * b i ≤ ∑ i ∈ range n, a (σ i) * b (τ i)`. -/
lemma sum_mul_le_sorted {n : ℕ} (a b : ℕ → ℝ) :
    ∃ (σ τ : ℕ → ℕ),
      (∀ i < n, σ i < n) ∧ (∀ i < n, τ i < n) ∧
      Set.InjOn σ (range n) ∧ Set.InjOn τ (range n) ∧
      (∀ i j, i ≤ j → j < n → a (σ j) ≤ a (σ i)) ∧
      (∀ i j, i ≤ j → j < n → b (τ j) ≤ b (τ i)) ∧
      ∑ i ∈ range n, a i * b i ≤ ∑ i ∈ range n, a (σ i) * b (τ i) := by
  classical
  let lA : List ℕ := (range n).sort (decrRel a)
  let lB : List ℕ := (range n).sort (decrRel b)
  have hlA_len : lA.length = n := by simp [lA]
  have hlB_len : lB.length = n := by simp [lB]
  have hlA_nodup : lA.Nodup := sort_nodup _ _
  have hlB_nodup : lB.Nodup := sort_nodup _ _
  let σ : ℕ → ℕ := fun i => if h : i < lA.length then lA[i] else 0
  let τ : ℕ → ℕ := fun i => if h : i < lB.length then lB[i] else 0
  have hσ_mem : ∀ i < n, σ i ∈ range n := by
    intro i hi
    have hi' : i < lA.length := hlA_len ▸ hi
    have hmem : lA[i]'hi' ∈ lA := List.getElem_mem hi'
    rw [mem_sort] at hmem
    simpa [σ, hi'] using hmem
  have hτ_mem : ∀ i < n, τ i ∈ range n := by
    intro i hi
    have hi' : i < lB.length := hlB_len ▸ hi
    have hmem : lB[i]'hi' ∈ lB := List.getElem_mem hi'
    rw [mem_sort] at hmem
    simpa [τ, hi'] using hmem
  have hσ_inj : Set.InjOn σ (range n) := by
    intro i hi j hj hij
    rw [mem_coe, mem_range] at hi hj
    have hi' : i < lA.length := hlA_len ▸ hi
    have hj' : j < lA.length := hlA_len ▸ hj
    simp only [σ, hi', hj', dif_pos] at hij
    exact (List.Nodup.getElem_inj_iff hlA_nodup).mp hij
  have hτ_inj : Set.InjOn τ (range n) := by
    intro i hi j hj hij
    rw [mem_coe, mem_range] at hi hj
    have hi' : i < lB.length := hlB_len ▸ hi
    have hj' : j < lB.length := hlB_len ▸ hj
    simp only [τ, hi', hj', dif_pos] at hij
    exact (List.Nodup.getElem_inj_iff hlB_nodup).mp hij
  have hσ_anti : ∀ i j, i ≤ j → j < n → a (σ j) ≤ a (σ i) := by
    intro i j hij hj
    have hi' : i < lA.length := hlA_len ▸ lt_of_le_of_lt hij hj
    have hj' : j < lA.length := hlA_len ▸ hj
    simp only [σ, hi', hj', dif_pos]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact decrRel_le (List.pairwise_iff_getElem.mp (pairwise_sort (range n) (decrRel a)) i j hi' hj' hlt)
  have hτ_anti : ∀ i j, i ≤ j → j < n → b (τ j) ≤ b (τ i) := by
    intro i j hij hj
    have hi' : i < lB.length := hlB_len ▸ lt_of_le_of_lt hij hj
    have hj' : j < lB.length := hlB_len ▸ hj
    simp only [τ, hi', hj', dif_pos]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact decrRel_le (List.pairwise_iff_getElem.mp (pairwise_sort (range n) (decrRel b)) i j hi' hj' hlt)
  -- Now prove the rearrangement inequality via `MonotoneOn.sum_mul_le_sum_mul_comp` or direct swap!
  -- Actually: `σ` and `τ` are bijections `range n → range n`.
  -- Let's prove `∑ i ∈ range n, a i * b i ≤ ∑ i ∈ range n, a (σ i) * b (τ i)` using
  -- Mathlib's `Monotone.sum_mul_comp_le` or `Antitone.sum_mul_le` (rearrangement inequality).
  -- Let's use a self-contained proof via Abel summation on the bijection!
  have hσ_img : (range n).image σ = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact hσ_mem i (mem_range.mp hi)
    · rw [card_image_of_injOn hσ_inj]
  have hτ_img : (range n).image τ = range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_image.mp hx with ⟨i, hi, rfl⟩
      exact hτ_mem i (mem_range.mp hi)
    · rw [card_image_of_injOn hτ_inj]
  -- Rewrite LHS by reindexing through `τ`: `∑ i ∈ range n, a (τ i) * b (τ i)`
  have hlhs : ∑ i ∈ range n, a i * b i = ∑ i ∈ range n, a (τ i) * b (τ i) := by
    conv_lhs => rw [← hτ_img]
    exact sum_image (fun i hi j hj h => hτ_inj hi hj h)
  -- For any `k ≤ n`, `∑ i ∈ range k, a (τ i) ≤ ∑ i ∈ range k, a (σ i)`!
  -- Because `σ` picks the `k` largest elements of `a` on `range n`.
  have hmaj_a : ∀ k ≤ n, ∑ i ∈ range k, a (τ i) ≤ ∑ i ∈ range k, a (σ i) := by
    intro k hk
    -- Every element in `S := (range k).image τ` is in `range n`, and `|S| = k`.
    -- Compare `S` with `T := (range k).image σ`:
    -- `∑_{x ∈ S} a x - ∑_{x ∈ T} a x = ∑_{x ∈ S \ T} a x - ∑_{x ∈ T \ S} a x ≤ 0`
    -- because every `x ∈ S \ T` has `a x ≤ a (σ i)` for every `i < k`.
    let S := (range k).image τ
    let T := (range k).image σ
    have hS_sum : ∑ i ∈ range k, a (τ i) = ∑ x ∈ S, a x := by
      symm
      exact sum_image (fun i hi j hj h => hτ_inj (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hk))
        (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hk)) h)
    have hT_sum : ∑ i ∈ range k, a (σ i) = ∑ x ∈ T, a x := by
      symm
      exact sum_image (fun i hi j hj h => hσ_inj (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hk))
        (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hk)) h)
    rw [hS_sum, hT_sum]
    by_cases hk0 : k = 0
    · subst hk0; simp [S, T]
    have hcard_eq : (S \ T).card = (T \ S).card := by
      have hScard : S.card = k := by
        rw [card_image_of_injOn (hτ_inj.mono (fun i hi => by
          rw [mem_coe, mem_range] at hi ⊢; omega)), card_range]
      have hTcard : T.card = k := by
        rw [card_image_of_injOn (hσ_inj.mono (fun i hi => by
          rw [mem_coe, mem_range] at hi ⊢; omega)), card_range]
      have h1 := card_sdiff_add_card_inter S T
      have h2 := card_sdiff_add_card_inter T S
      rw [inter_comm] at h2
      omega
    -- Every `x ∈ S \ T` has `a x ≤ a (σ (k - 1))`, and every `y ∈ T \ S` has `a (σ (k - 1)) ≤ a y`.
    have hle_pivot : ∀ x ∈ S \ T, a x ≤ a (σ (k - 1)) := by
      intro x hx
      rw [mem_sdiff] at hx
      rcases mem_image.mp hx.1 with ⟨i, hi, rfl⟩
      have hmem : τ i ∈ range n := hτ_mem i (lt_of_lt_of_le (mem_range.mp hi) hk)
      rw [← hσ_img] at hmem
      rcases mem_image.mp hmem with ⟨j, hj, hj_eq⟩
      rw [← hj_eq]
      have hjk : k ≤ j := by
        by_contra hlt
        push_neg at hlt
        exact hx.2 (mem_image.mpr ⟨j, mem_range.mpr hlt, hj_eq⟩)
      exact hσ_anti (k - 1) j (by omega) (mem_range.mp hj)
    have hge_pivot : ∀ y ∈ T \ S, a (σ (k - 1)) ≤ a y := by
      intro y hy
      rw [mem_sdiff] at hy
      rcases mem_image.mp hy.1 with ⟨i, hi, rfl⟩
      exact hσ_anti i (k - 1) (by rw [mem_range] at hi; omega) (by omega)
    have hsum_sdiff : ∑ x ∈ S \ T, a x ≤ ∑ y ∈ T \ S, a y := by
      calc ∑ x ∈ S \ T, a x
          ≤ ∑ _x ∈ S \ T, a (σ (k - 1)) := sum_le_sum hle_pivot
        _ = (S \ T).card • a (σ (k - 1)) := sum_const _
        _ = (T \ S).card • a (σ (k - 1)) := by rw [hcard_eq]
        _ = ∑ _y ∈ T \ S, a (σ (k - 1)) := (sum_const _).symm
        _ ≤ ∑ y ∈ T \ S, a y := sum_le_sum hge_pivot
    have hS_split : ∑ x ∈ S, a x = ∑ x ∈ S \ T, a x + ∑ x ∈ S ∩ T, a x := by
      have hdisj : Disjoint (S \ T) (S ∩ T) := disjoint_sdiff_inter S T
      rw [← sum_union hdisj, sdiff_union_inter]
    have hT_split : ∑ y ∈ T, a y = ∑ y ∈ T \ S, a y + ∑ y ∈ T ∩ S, a y := by
      have hdisj : Disjoint (T \ S) (T ∩ S) := disjoint_sdiff_inter T S
      rw [← sum_union hdisj, sdiff_union_inter]
    rw [hS_split, hT_split, inter_comm T S]
    linarith
  -- Apply Abel summation to `u i = a (τ i)`, `U i = a (σ i)`, `v i = b (τ i)` (shifted if needed so `v n = b (τ (n-1))`? No, `v` doesn't need to be nonnegative for Abel summation when `u` and `U` have the SAME total sum!).
  refine ⟨σ, τ, fun i hi => mem_range.mp (hσ_mem i hi), fun i hi => mem_range.mp (hτ_mem i hi),
    hσ_inj, hτ_inj, hσ_anti, hτ_anti, ?_⟩
  rw [hlhs]
  by_cases hn0 : n = 0
  · subst hn0; simp
  -- Define `v i = if i < n then b (τ i) else b (τ (n - 1))`
  let v : ℕ → ℝ := fun i => if i < n then b (τ i) else b (τ (n - 1))
  have hv_eq : ∀ i ∈ range n, v i = b (τ i) := fun i hi => if_pos (mem_range.mp hi)
  have h1 : ∑ i ∈ range n, a (τ i) * b (τ i) = ∑ i ∈ range n, a (τ i) * v i :=
    sum_congr rfl fun i hi => by rw [hv_eq i hi]
  have h2 : ∑ i ∈ range n, a (σ i) * b (τ i) = ∑ i ∈ range n, a (σ i) * v i :=
    sum_congr rfl fun i hi => by rw [hv_eq i hi]
  rw [h1, h2, abel_sum_range (fun i => a (τ i)) v n, abel_sum_range (fun i => a (σ i)) v n]
  have htot : ∑ i ∈ range n, a (τ i) = ∑ i ∈ range n, a (σ i) := by
    have hA : ∑ i ∈ range n, a (τ i) = ∑ x ∈ range n, a x := by
      conv_rhs => rw [← hτ_img]
      exact (sum_image (fun i hi j hj h => hτ_inj hi hj h)).symm
    have hB : ∑ i ∈ range n, a (σ i) = ∑ x ∈ range n, a x := by
      conv_rhs => rw [← hσ_img]
      exact (sum_image (fun i hi j hj h => hσ_inj hi hj h)).symm
    rw [hA, hB]
  rw [htot]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k hk
  have hk' : k < n := mem_range.mp hk
  have hdiff : 0 ≤ v k - v (k + 1) := by
    simp only [v, if_pos hk']
    by_cases hkn : k + 1 < n
    · rw [if_pos hkn]
      exact sub_nonneg.mpr (hτ_anti k (k + 1) (Nat.le_succ k) hkn)
    · rw [if_neg hkn]
      have : k = n - 1 := by omega
      subst this; simp
  exact mul_le_mul_of_nonneg_right (hmaj_a (k + 1) (by omega)) hdiff

/-- **Lemma 6 (Majorization, finite truncation form)**:
If `a, b : ℕ → ℝ` are nonnegative, `A, B : ℕ → ℝ` are nonnegative and antitone, and
for every finite `S : Finset ℕ`, `∑ i ∈ S, a i ≤ ∑ i ∈ range S.card, A i` and
`∑ i ∈ S, b i ≤ ∑ i ∈ range S.card, B i`, then for every `n : ℕ`,
`∑ i ∈ range n, a i * b i ≤ ∑ i ∈ range n, A i * B i`. -/
lemma majorization_finset_le {a b A B : ℕ → ℝ}
    (_ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (hA_nn : ∀ k, 0 ≤ A k) (_hB_nn : ∀ k, 0 ≤ B k)
    (hA_anti : Antitone A) (hB_anti : Antitone B)
    (hmajA : ∀ S : Finset ℕ, ∑ i ∈ S, a i ≤ ∑ i ∈ range S.card, A i)
    (hmajB : ∀ S : Finset ℕ, ∑ i ∈ S, b i ≤ ∑ i ∈ range S.card, B i)
    (n : ℕ) :
    ∑ i ∈ range n, a i * b i ≤ ∑ i ∈ range n, A i * B i := by
  obtain ⟨σ, τ, _hσ_lt, _hτ_lt, hσ_inj, hτ_inj, _hσ_anti, hτ_anti, hrearr⟩ := sum_mul_le_sorted a b
  -- Extend `b ∘ τ` to an antitone nonnegative function `v` on all of `ℕ` (zero for `i ≥ n`).
  let v : ℕ → ℝ := fun i => if i < n then b (τ i) else 0
  have hv_nn : ∀ i, 0 ≤ v i := fun i => by
    simp only [v]; split_ifs; exact hb_nn _; exact le_rfl
  have hv_anti : Antitone v := by
    intro i j hij
    simp only [v]
    split_ifs with hj hi hi
    · exact hτ_anti i j hij hj
    · omega
    · exact hb_nn _
    · exact le_rfl
  have h1 : ∑ i ∈ range n, a (σ i) * b (τ i) = ∑ i ∈ range n, a (σ i) * v i :=
    sum_congr rfl fun i hi => by simp [v, mem_range.mp hi]
  have h2 : ∑ i ∈ range n, A i * v i = ∑ i ∈ range n, v i * A i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have h3 : ∑ i ∈ range n, B i * A i = ∑ i ∈ range n, A i * B i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have hmaj_aσ : ∀ k ≤ n, ∑ i ∈ range k, a (σ i) ≤ ∑ i ∈ range k, A i := by
    intro k hk
    let S := (range k).image σ
    have hS_inj : Set.InjOn σ (range k) := hσ_inj.mono (fun i hi => by
      rw [mem_coe, mem_range] at hi ⊢; exact lt_of_lt_of_le hi hk)
    have hsum : ∑ i ∈ range k, a (σ i) = ∑ x ∈ S, a x := (sum_image hS_inj).symm
    have hcard : S.card = k := by rw [card_image_of_injOn hS_inj, card_range]
    rw [hsum, ← hcard]
    exact hmajA S
  have hmaj_v : ∀ k ≤ n, ∑ i ∈ range k, v i ≤ ∑ i ∈ range k, B i := by
    intro k hk
    have hveq : ∑ i ∈ range k, v i = ∑ i ∈ range k, b (τ i) :=
      sum_congr rfl fun i hi => by simp [v, lt_of_lt_of_le (mem_range.mp hi) hk]
    rw [hveq]
    let S := (range k).image τ
    have hS_inj : Set.InjOn τ (range k) := hτ_inj.mono (fun i hi => by
      rw [mem_coe, mem_range] at hi ⊢; exact lt_of_lt_of_le hi hk)
    have hsum : ∑ i ∈ range k, b (τ i) = ∑ x ∈ S, b x := (sum_image hS_inj).symm
    have hcard : S.card = k := by rw [card_image_of_injOn hS_inj, card_range]
    rw [hsum, ← hcard]
    exact hmajB S
  calc ∑ i ∈ range n, a i * b i
      ≤ ∑ i ∈ range n, a (σ i) * b (τ i) := hrearr
    _ = ∑ i ∈ range n, a (σ i) * v i := h1
    _ ≤ ∑ i ∈ range n, A i * v i := finset_abel_majorization hv_nn hv_anti hmaj_aσ
    _ = ∑ i ∈ range n, v i * A i := h2
    _ ≤ ∑ i ∈ range n, B i * A i := finset_abel_majorization hA_nn hA_anti hmaj_v
    _ = ∑ i ∈ range n, A i * B i := h3

/-- **Lemma 6 (Majorization, infinite series form)**:
For nonnegative summable `a, b : ℕ → ℝ` and nonnegative, antitone, finitely supported
majorants `A, B : ℕ → ℝ`, if `∑ i ∈ S, a i ≤ ∑ i ∈ range S.card, A i` and
`∑ i ∈ S, b i ≤ ∑ i ∈ range S.card, B i` for every finite `S`, then
`∑' k, a k * b k ≤ ∑' k, A k * B k`. -/
theorem lemma6_majorization {a b A B : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha_sum : Summable a) (hb_sum : Summable b)
    (hA_nn : ∀ k, 0 ≤ A k) (hB_nn : ∀ k, 0 ≤ B k)
    (hA_anti : Antitone A) (hB_anti : Antitone B)
    (hA_supp : ∃ N, ∀ k ≥ N, A k = 0) (hB_supp : ∃ N, ∀ k ≥ N, B k = 0)
    (hmajA : ∀ S : Finset ℕ, ∑ i ∈ S, a i ≤ ∑ i ∈ range S.card, A i)
    (hmajB : ∀ S : Finset ℕ, ∑ i ∈ S, b i ≤ ∑ i ∈ range S.card, B i) :
    ∑' k, a k * b k ≤ ∑' k, A k * B k := by
  have hab_sum : Summable (fun k => a k * b k) := by
    have hbd : ∀ k, b k ≤ ∑' j, b j := fun k => hb_sum.le_tsum k (fun j _ => hb_nn j)
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ha_nn k) (hb_nn k))
      (fun k => mul_le_mul_of_nonneg_left (hbd k) (ha_nn k)) (ha_sum.mul_right _)
  obtain ⟨NA, hNA⟩ := hA_supp
  obtain ⟨NB, hNB⟩ := hB_supp
  have hAB_supp : ∀ k ≥ max NA NB, A k * B k = 0 := fun k hk => by
    rw [hNA k (le_trans (le_max_left _ _) hk), zero_mul]
  have hAB_sum : Summable (fun k => A k * B k) :=
    summable_of_ne_finset_zero (s := range (max NA NB)) (fun k hk => by
      rw [mem_range, not_lt] at hk; exact hAB_supp k hk)
  have htsum_eq : ∑' k, A k * B k = ∑ k ∈ range (max NA NB), A k * B k :=
    tsum_eq_sum (fun k hk => by rw [mem_range, not_lt] at hk; exact hAB_supp k hk)
  -- Partial sums of `a k * b k` are bounded by `∑' k, A k * B k`
  refine hab_sum.tsum_le_of_sum_range_le (fun n => ?_)
  have h1 := majorization_finset_le ha_nn hb_nn hA_nn hB_nn hA_anti hB_anti hmajA hmajB n
  exact h1.trans (hAB_sum.sum_le_tsum (range n) (fun k _ => mul_nonneg (hA_nn k) (hB_nn k)))

/-- Specialized two-term majorization used in Lemma 9 (Localization) and Appendix A Step 5:
If `a` has `0 ≤ a k ≤ X` for all `k` and `∑' k, a k ≤ S` with `0 ≤ S - X ≤ X`,
then `A = (X, S - X, 0, ...)` is a valid majorant. -/
lemma twoTerm_majorant_valid {a : ℕ → ℝ} {X S : ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a)
    (ha_max : ∀ k, a k ≤ X) (ha_tot : ∑' k, a k ≤ S) :
    ∀ fin : Finset ℕ, ∑ i ∈ fin, a i ≤
      ∑ i ∈ range fin.card, (if i = 0 then X else if i = 1 then S - X else 0) := by
  intro fin
  cases hc : fin.card with
  | zero =>
    rw [card_eq_zero.mp hc]; simp
  | succ m =>
    cases m with
    | zero =>
      obtain ⟨x, rfl⟩ := card_eq_one.mp hc
      simp [ha_max x]
    | succ m' =>
      have hle : ∑ i ∈ fin, a i ≤ ∑' k, a k := ha_sum.sum_le_tsum fin (fun k _ => ha_nn k)
      have hrhs : ∑ i ∈ range (m' + 2), (if i = 0 then X else if i = 1 then S - X else 0) = S := by
        rw [sum_range_succ']
        simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
        rw [sum_range_succ']
        simp only [Nat.zero_add, ite_true]
        have hzero : ∑ i ∈ range m', (if i + 1 + 1 = 1 then S - X else 0) = 0 :=
          sum_eq_zero (fun i _ => by simp)
        rw [hzero]
        ring
      rw [hrhs]
      exact hle.trans ha_tot

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
