import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.DMatchingProb
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Collision

/-!
# Pseudorandom `d`-Matching Overlap Bound (Lemma 7)

Formalizes Lemma 7 of the manuscript (Appendix C, Part 2):
There exist universal constants `K₂ ≥ K₁`, `c₁ > 0`, and `C > 0` such that for every `k ≥ K₂`
and every feasible `α` with `h(k) ≤ F ≤ 100 √k` and `g ≥ C √(√k log k)`, setting `d = ⌊c₁ g⌋ ≥ 1`,
there exists a `d`-regular bipartite multigraph `G` (union of `d` perfect matchings) whose uniform
edge law `P_G` has uniform marginals `p = q = u_k` and satisfies
  `L(P_G) ≤ F`  and  `‖D(P_G)‖_F² ≤ 4 / (k d)`.

Uses the probabilistic existence theorem `exists_pseudorandom_d_matching` from `DMatchingProb.lean`
together with the deterministic 9-pair vertex-class charging analysis (heavy / medium / tiny),
implemented purely with finite sums (`finite_layer_cake_sum` from `Collision.lean`, elementary
extreme-point maximization on `[0, 1/16]^k`, and greedy linear maximization on `[0, 1]^k`).
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Elementary Deterministic Helpers: Finite Layer-Cake, Extreme Points, Greedy Maximization -/

/-- Build a monotone breakpoint array `v : Fin (k + 1) → ℝ` with `v 0 = 0`, `v (last) ≤ M`,
    containing every value `x i` for `i ∈ S` (when `0 ≤ x i ≤ M`). -/
private lemma exists_breakpoints {k : ℕ} (S : Finset (Fin k)) (x : Fin k → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ M) :
    ∃ v : Fin (k + 1) → ℝ, v 0 = 0 ∧ Monotone v ∧ v (Fin.last k) ≤ M ∧
      (∀ i ∈ S, ∃ r : Fin (k + 1), v r = x i) := by
  classical
  -- Sort the k values `y i := if i ∈ S then x i else 0` in increasing order, and prepend 0!
  let y : Fin k → ℝ := fun i => if i ∈ S then x i else 0
  have hy_bd (i : Fin k) : 0 ≤ y i ∧ y i ≤ M := by
    dsimp [y]; split_ifs with hi
    · exact hx i hi
    · exact ⟨le_rfl, hM⟩
  let σ : Equiv.Perm (Fin k) := Tuple.sort y
  let v : Fin (k + 1) → ℝ := fun r =>
    if h : r.1 = 0 then 0 else y (σ ⟨r.1 - 1, by have := r.2; omega⟩)
  refine ⟨v, by simp [v], ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.1 = 0
    · simp only [v, ha, ↓reduceDIte]
      by_cases hb : b.1 = 0
      · simp [hb]
      · simp only [hb, ↓reduceDIte]; exact (hy_bd _).1
    · have hb : b.1 ≠ 0 := by omega
      simp only [v, ha, hb, ↓reduceDIte]
      have hle : (⟨a.1 - 1, by have := a.2; omega⟩ : Fin k) ≤ ⟨b.1 - 1, by have := b.2; omega⟩ := by
        change a.1 - 1 ≤ b.1 - 1; omega
      exact Tuple.monotone_sort y hle
  · by_cases hk0 : k = 0
    · subst hk0; simp [v, hM]
    · simp only [v, Fin.val_last, hk0, ↓reduceDIte]; exact (hy_bd _).2
  · intro i hi
    let r0 : Fin k := σ.symm i
    refine ⟨⟨r0.1 + 1, by omega⟩, ?_⟩
    simp only [v, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    have hfin : (⟨r0.1, r0.2⟩ : Fin k) = r0 := rfl
    rw [hfin]; simp [r0, y, hi]

/-- Elementary extreme-point lemma for maximizing a convex function `f` over the capped simplex
    `{x : Fin k → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ c) ∧ ∑ i, x i ≤ s}`:
    There exists a feasible `x*` with `f x ≤ f x*` and at most ONE coordinate strictly in `(0, c)`. -/
private lemma exists_extreme_capped_simplex {k : ℕ} {c s : ℝ} (hc : 0 < c)
    (f : (Fin k → ℝ) → ℝ)
    (hconv : ∀ (x y : Fin k → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * f x + t * f y)
    (x₀ : Fin k → ℝ) (hx₀_bd : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ c) (hx₀_sum : ∑ i, x₀ i ≤ s) :
    ∃ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ c) ∧ ∑ i, x i ≤ s ∧ f x₀ ≤ f x ∧
      (Finset.univ.filter fun i : Fin k => 0 < x i ∧ x i < c).card ≤ 1 := by
  classical
  -- Strong induction on m = |{i | 0 < x i ∧ x i < c}|
  suffices h : ∀ (m : ℕ) (x : Fin k → ℝ),
      (Finset.univ.filter fun i : Fin k => 0 < x i ∧ x i < c).card ≤ m →
      (∀ i, 0 ≤ x i ∧ x i ≤ c) → ∑ i, x i ≤ s →
      ∃ x' : Fin k → ℝ, (∀ i, 0 ≤ x' i ∧ x' i ≤ c) ∧ ∑ i, x' i ≤ s ∧ f x ≤ f x' ∧
        (Finset.univ.filter fun i : Fin k => 0 < x' i ∧ x' i < c).card ≤ 1 by
    exact h k x₀ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)) hx₀_bd hx₀_sum
  intro m
  induction m with
  | zero =>
    intro x hm hbd hsum
    exact ⟨x, hbd, hsum, le_rfl, hm.trans (Nat.zero_le 1)⟩
  | succ m ih =>
    intro x hm hbd hsum
    let Mid := Finset.univ.filter fun i : Fin k => 0 < x i ∧ x i < c
    by_cases hle1 : Mid.card ≤ 1
    · exact ⟨x, hbd, hsum, le_rfl, hle1⟩
    · -- At least 2 elements u ≠ v in Mid!
      have h2 : 1 < Mid.card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      -- Step sizes δ₁ = min(c - x u, x v) > 0 (moving +u, -v) and δ₂ = min(x u, c - x v) > 0 (moving -u, +v)
      set δ₁ : ℝ := min (c - x u) (x v)
      set δ₂ : ℝ := min (x u) (c - x v)
      have hδ₁ : 0 < δ₁ := lt_min (by linarith) hv'.1
      have hδ₂ : 0 < δ₂ := lt_min hu'.1 (by linarith)
      let x1 : Fin k → ℝ := fun i => if i = u then x u + δ₁ else if i = v then x v - δ₁ else x i
      let x2 : Fin k → ℝ := fun i => if i = u then x u - δ₂ else if i = v then x v + δ₂ else x i
      -- x is a convex combination of x1 and x2 with t = δ₁ / (δ₁ + δ₂) ∈ (0, 1)
      set t : ℝ := δ₁ / (δ₁ + δ₂)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hx_eq : x = fun i => (1 - t) * x1 i + t * x2 i := by
        funext i
        have hden : δ₁ + δ₂ ≠ 0 := by linarith
        by_cases hiu : i = u
        · subst hiu; simp only [x1, x2, ↓reduceIte, t]; field_simp [hden]; ring
        · by_cases hiv : i = v
          · subst hiv; simp only [x1, x2, hiu, ↓reduceIte, t]; field_simp [hden]; ring
          · simp only [x1, x2, hiu, hiv, ↓reduceIte]; ring
      have hconv_x : f x ≤ (1 - t) * f x1 + t * f x2 := by
        have := hconv x1 x2 t ht0 ht1; rwa [← hx_eq] at this
      have hmax : f x ≤ f x1 ∨ f x ≤ f x2 := by
        by_cases h12 : f x1 ≤ f x2
        · right; nlinarith
        · left; nlinarith
      -- Both x1 and x2 are feasible and have strictly smaller Mid.card (≤ m)!
      have hbd1 : ∀ i, 0 ≤ x1 i ∧ x1 i ≤ c := fun i => by
        dsimp [x1]; split_ifs with hiu hiv
        · exact ⟨by linarith, by linarith [min_le_left (c - x u) (x v)]⟩
        · exact ⟨by linarith [min_le_right (c - x u) (x v)], by linarith⟩
        · exact hbd i
      have hsum1 : ∑ i, x1 i ≤ s := by
        have heq : ∑ i, x1 i = ∑ i, x i := by
          have hsub : ∀ i, x1 i - x i = (if i = u then δ₁ else 0) + (if i = v then -δ₁ else 0) := fun i => by
            dsimp [x1]; by_cases hiu : i = u
            · subst hiu; simp [huv]
            · by_cases hiv : i = v
              · subst hiv; simp [hiu]
              · simp [hiu, hiv]
          have h0 : ∑ i, (x1 i - x i) = 0 := by
            simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          rw [Finset.sum_sub_distrib] at h0; linarith
        linarith
      have hcard1 : (Finset.univ.filter fun i : Fin k => 0 < x1 i ∧ x1 i < c).card ≤ m := by
        have hsub : (Finset.univ.filter fun i : Fin k => 0 < x1 i ∧ x1 i < c) ⊂ Mid := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, fun heq => ?_⟩
          · have hi' := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hiu : i = u
            · subst hiu; exact hu'
            · by_cases hiv : i = v
              · subst hiv; exact hv'
              · simpa [x1, hiu, hiv] using hi'
          · rcases le_total (c - x u) (x v) with hle | hle
            · have hxu : x1 u = c := by
                simp only [x1, ↓reduceIte, δ₁, min_eq_left hle]; ring
              have hu1 : u ∈ Finset.univ.filter fun i : Fin k => 0 < x1 i ∧ x1 i < c := heq ▸ hu
              linarith [(Finset.mem_filter.mp hu1).2.2]
            · have hxv : x1 v = 0 := by
                simp only [x1, huv.symm, ↓reduceIte, δ₁, min_eq_right hle]; ring
              have hv1 : v ∈ Finset.univ.filter fun i : Fin k => 0 < x1 i ∧ x1 i < c := heq ▸ hv
              linarith [(Finset.mem_filter.mp hv1).2.1]
        have hlt := Finset.card_lt_card hsub; exact Nat.le_of_lt_succ (hlt.trans_le hm)
      have hbd2 : ∀ i, 0 ≤ x2 i ∧ x2 i ≤ c := fun i => by
        dsimp [x2]; split_ifs with hiu hiv
        · exact ⟨by linarith [min_le_left (x u) (c - x v)], by linarith⟩
        · exact ⟨by linarith, by linarith [min_le_right (x u) (c - x v)]⟩
        · exact hbd i
      have hsum2 : ∑ i, x2 i ≤ s := by
        have heq : ∑ i, x2 i = ∑ i, x i := by
          have hsub : ∀ i, x2 i - x i = (if i = u then -δ₂ else 0) + (if i = v then δ₂ else 0) := fun i => by
            dsimp [x2]; by_cases hiu : i = u
            · subst hiu; simp [huv]
            · by_cases hiv : i = v
              · subst hiv; simp [hiu]
              · simp [hiu, hiv]
          have h0 : ∑ i, (x2 i - x i) = 0 := by
            simp only [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          rw [Finset.sum_sub_distrib] at h0; linarith
        linarith
      have hcard2 : (Finset.univ.filter fun i : Fin k => 0 < x2 i ∧ x2 i < c).card ≤ m := by
        have hsub : (Finset.univ.filter fun i : Fin k => 0 < x2 i ∧ x2 i < c) ⊂ Mid := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, fun heq => ?_⟩
          · have hi' := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases hiu : i = u
            · subst hiu; exact hu'
            · by_cases hiv : i = v
              · subst hiv; exact hv'
              · simpa [x2, hiu, hiv] using hi'
          · rcases le_total (x u) (c - x v) with hle | hle
            · have hxu : x2 u = 0 := by
                simp only [x2, ↓reduceIte, δ₂, min_eq_left hle]; ring
              have hu2 : u ∈ Finset.univ.filter fun i : Fin k => 0 < x2 i ∧ x2 i < c := heq ▸ hu
              linarith [(Finset.mem_filter.mp hu2).2.1]
            · have hxv : x2 v = c := by
                simp only [x2, huv.symm, ↓reduceIte, δ₂, min_eq_right hle]; ring
              have hv2 : v ∈ Finset.univ.filter fun i : Fin k => 0 < x2 i ∧ x2 i < c := heq ▸ hv
              linarith [(Finset.mem_filter.mp hv2).2.2]
        have hlt := Finset.card_lt_card hsub; exact Nat.le_of_lt_succ (hlt.trans_le hm)
      rcases hmax with h1 | h2
      · obtain ⟨x', h1', h2', h3', h4'⟩ := ih x1 hcard1 hbd1 hsum1
        exact ⟨x', h1', h2', h1.trans h3', h4'⟩
      · obtain ⟨x', h1', h2', h3', h4'⟩ := ih x2 hcard2 hbd2 hsum2
        exact ⟨x', h1', h2', h2.trans h3', h4'⟩

/-- Greedy linear-maximization lemma on `[0, 1]^k` with sum `≤ M`:
    For nonnegative `w : Fin k → ℝ` and `z : Fin k → ℝ` with `0 ≤ z i ≤ 1`, `∑ z i ≤ M`,
    there exist `A₀, A₁ : Finset (Fin k)` and `θ ∈ [0, 1]` with
    `A₀.card ≤ ⌊M⌋₊`, `A₁.card ≤ ⌈M⌉₊`, and
    `∑ i, z i * w i ≤ (1 - θ) * (∑ i ∈ A₀, w i) + θ * (∑ i ∈ A₁, w i)`. -/
private lemma linear_max_unit_cube {k : ℕ} (w z : Fin k → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hz_bd : ∀ i, 0 ≤ z i ∧ z i ≤ 1) (hz_sum : ∑ i, z i ≤ M) :
    ∃ (A₀ A₁ : Finset (Fin k)) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      A₀.card ≤ Nat.floor M ∧ A₁.card ≤ Nat.ceil M ∧
      ∑ i, z i * w i ≤ (1 - θ) * (∑ i ∈ A₀, w i) + θ * (∑ i ∈ A₁, w i) := by
  classical
  -- Apply exists_extreme_capped_simplex to the linear (hence convex!) function f(x) = ∑ x i * w i
  let f : (Fin k → ℝ) → ℝ := fun x => ∑ i : Fin k, x i * w i
  have hconv : ∀ (x y : Fin k → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * f x + t * f y := fun x y t _ _ => by
    dsimp [f]
    have h1 : ∑ i : Fin k, ((1 - t) * x i + t * y i) * w i =
        (1 - t) * (∑ i, x i * w i) + t * (∑ i, y i * w i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring)
    linarith
  obtain ⟨x, hx_bd, hx_sum, hfx, hx_mid⟩ :=
    exists_extreme_capped_simplex (by norm_num : (0 : ℝ) < 1) f hconv z hz_bd hz_sum
  let A0 : Finset (Fin k) := Finset.univ.filter fun i => x i = 1
  let Mid : Finset (Fin k) := Finset.univ.filter fun i => 0 < x i ∧ x i < 1
  have hA0_card : A0.card ≤ Nat.floor M := by
    refine Nat.le_floor ?_
    calc (A0.card : ℝ) = ∑ i ∈ A0, x i := by
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin k, x i := Finset.sum_le_univ_sum_of_nonneg fun i => (hx_bd i).1
      _ ≤ M := hx_sum
  by_cases hMe : Mid = ∅
  · refine ⟨A0, A0, 0, le_rfl, by norm_num, hA0_card, hA0_card.trans (Nat.floor_le_ceil M), ?_⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    refine hfx.trans_eq ?_
    dsimp [f]
    rw [← Finset.sum_subset (Finset.subset_univ A0)]
    · refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
    · intro i _ hiA0
      have hne1 : x i ≠ 1 := fun h => hiA0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hlt1 : x i < 1 := lt_of_le_of_ne (hx_bd i).2 hne1
      have hle0 : x i ≤ 0 := by
        by_contra hpos; push Not at hpos
        have : i ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt1⟩
        rw [hMe] at this; exact Finset.notMem_empty i this
      have h0 : x i = 0 := le_antisymm hle0 (hx_bd i).1
      rw [h0, zero_mul]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hMe
    have hMid_eq : Mid = {i₀} := by
      have hc1 : Mid.card = 1 := le_antisymm hx_mid (Finset.card_pos.mpr ⟨i₀, hi₀⟩)
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
      have : i₀ = j := Finset.mem_singleton.mp (hj ▸ hi₀)
      subst this; exact hj
    have hi₀_notA0 : i₀ ∉ A0 := by
      intro h; linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hi₀).2.2]
    let A1 : Finset (Fin k) := insert i₀ A0
    have hA1_card : A1.card ≤ Nat.ceil M := by
      rw [Finset.card_insert_of_notMem hi₀_notA0]
      have hlt : (A0.card : ℝ) < M := by
        have hdisj : Disjoint A0 {i₀} := Finset.disjoint_singleton_right.mpr hi₀_notA0
        have h1 : (A0.card : ℝ) + x i₀ = ∑ i ∈ A0 ∪ {i₀}, x i := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton]
          congr 1
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ i ∈ A0 ∪ {i₀}, x i ≤ ∑ i : Fin k, x i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => (hx_bd i).1
        linarith [(Finset.mem_filter.mp hi₀).2.1]
      have hlt_ceil : (A0.card : ℝ) < (Nat.ceil M : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil M)
      have : A0.card < Nat.ceil M := by exact_mod_cast hlt_ceil
      omega
    refine ⟨A0, A1, x i₀, (hx_bd i₀).1, (hx_bd i₀).2, hA0_card, hA1_card, ?_⟩
    refine hfx.trans_eq ?_
    dsimp [f]
    have hfx_eq : ∑ i : Fin k, x i * w i = (∑ i ∈ A0, w i) + x i₀ * w i₀ := by
      rw [← Finset.sum_subset (Finset.subset_univ A1)]
      · rw [Finset.sum_insert hi₀_notA0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, one_mul]
      · intro i _ hiA1
        have hne_i0 : i ≠ i₀ := fun h => hiA1 (h ▸ Finset.mem_insert_self i₀ A0)
        have hne1 : x i ≠ 1 := fun h => hiA1 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hlt1 : x i < 1 := lt_of_le_of_ne (hx_bd i).2 hne1
        have hle0 : x i ≤ 0 := by
          by_contra hpos; push Not at hpos
          have : i ∈ Mid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hlt1⟩
          rw [hMid_eq, Finset.mem_singleton] at this
          exact hne_i0 this
        rw [le_antisymm hle0 (hx_bd i).1, zero_mul]
    rw [hfx_eq, Finset.sum_insert hi₀_notA0]; ring

/-! ### Deterministic 9-Pair Charging Analysis for Pseudorandom `d`-Matchings -/

/-- Pairwise scaled overlap contribution on `A × B`: `∑_{i ∈ A} ∑_{j ∈ B} (A_G)_{ij} min(1, d X_i Y_j)`. -/
private def pairContrib {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k))
    (X Y : Fin k → ℝ) (A B : Finset (Fin k)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)

private lemma pairContrib_transpose {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k))
    (X Y : Fin k → ℝ) (A B : Finset (Fin k)) :
    pairContrib (transposeMatch ω) Y X B A = pairContrib ω X Y A B := by
  unfold pairContrib
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [edgeMult_transpose]; congr 2; ring

private lemma pairContrib_le_edgeCount {k d : ℕ} (ω : Fin d → Equiv.Perm (Fin k))
    (X Y : Fin k → ℝ) (A B : Finset (Fin k)) :
    pairContrib ω X Y A B ≤ (edgeCount ω A B : ℝ) := by
  unfold pairContrib edgeCount
  push_cast
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
      ≤ (edgeMult ω i j : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    _ = (edgeMult ω i j : ℝ) := mul_one _

/-- Helper: `min 1 (u * v) ≤ u / 2 + v / 2` for `u, v ≥ 0` (via AM-GM and `min 1 t ≤ √t`). -/
private lemma min_one_mul_le_half_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min 1 (u * v) ≤ u / 2 + v / 2 := by
  have h1 : min 1 (u * v) ≤ Real.sqrt (u * v) := by
    by_cases huv : u * v ≤ 1
    · calc min 1 (u * v) = u * v := min_eq_right huv
        _ ≤ Real.sqrt (u * v) := by
            have hsq : (u * v) ^ 2 ≤ u * v := by nlinarith [mul_nonneg hu hv]
            have h := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (mul_nonneg hu hv)] at h
    · push Not at huv
      calc min 1 (u * v) = 1 := min_eq_left huv.le
        _ = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt huv.le
  have h2 : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    have hsq : (Real.sqrt u - Real.sqrt v) ^ 2 ≥ 0 := sq_nonneg _
    rw [Real.sqrt_mul hu]
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- Helper: partition `Finset.univ` into `H`, `M`, `T` for a vector `X : Fin k → ℝ` when `1024 ≤ d`. -/
private lemma sum_partition_HMT {k d : ℕ} (hd : 1024 ≤ d) (X : Fin k → ℝ) (f : Fin k → ℝ) :
    let H := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
    let M := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / 16
    let T := Finset.univ.filter fun i : Fin k => X i ≤ 64 / (d : ℝ)
    ∑ i : Fin k, f i = (∑ i ∈ H, f i) + (∑ i ∈ M, f i) + (∑ i ∈ T, f i) := by
  classical
  intro H M T
  have h64_le : 64 / (d : ℝ) ≤ 1 / 16 := by
    have hd1 : (1024 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hHM : Disjoint H M := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.2]
  have hHMT : Disjoint (H ∪ M) T := Finset.disjoint_left.mpr fun i h1 h2 => by
    have hT := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hH | hM
    · linarith [(Finset.mem_filter.mp hH).2, h64_le]
    · linarith [(Finset.mem_filter.mp hM).2.1]
  have hunion : (H ∪ M) ∪ T = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true, H, M, T, Finset.mem_filter, true_and]
    by_cases h1 : (1 / 16 : ℝ) < X i
    · exact Or.inl (Or.inl h1)
    · push Not at h1
      by_cases h2 : 64 / (d : ℝ) < X i
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · push Not at h2; exact Or.inr h2
  rw [← hunion, Finset.sum_union hHMT, Finset.sum_union hHM]

/-- Helper: cardinality bound `|H| ≤ 16 √k` for `H = {i | 1/16 < X i}`. -/
private lemma card_heavy_le {k : ℕ} (X : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) :
    ((Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i).card : ℝ) ≤ 16 * Real.sqrt (k : ℝ) := by
  let H := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
  have h1 : (H.card : ℝ) * (1 / 16 : ℝ) ≤ ∑ i ∈ H, X i := by
    calc (H.card : ℝ) * (1 / 16 : ℝ) = ∑ _i ∈ H, (1 / 16 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ H, X i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
  have h2 : ∑ i ∈ H, X i ≤ ∑ i : Fin k, X i := Finset.sum_le_univ_sum_of_nonneg hX_nn
  linarith

/-- Item 1: `H_X × H_Y` bounded via (P1). -/
private lemma charge_HH {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1 ≤ d)
    (ω : Fin d → Equiv.Perm (Fin k)) (hPR : IsPseudorandom K_PR ω)
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) (hY_sum : ∑ j, Y j = Real.sqrt (k : ℝ)) :
    let HX := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
    let HY := Finset.univ.filter fun j : Fin k => (1 / 16 : ℝ) < Y j
    pairContrib ω X Y HX HY ≤
      256 * K_PR * (d : ℝ) ^ 2 + 32 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
  classical
  intro HX HY
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hne : HX.Nonempty ∧ HY.Nonempty
  · have hP1 := hPR.1 HX HY hne.1 hne.2
    have hHX := card_heavy_le X hX_nn hX_sum
    have hHY := card_heavy_le Y hY_nn hY_sum
    have hprod : (d : ℝ) * (HX.card : ℝ) * (HY.card : ℝ) / (k : ℝ) ≤ 256 * (d : ℝ) ^ 2 := by
      rw [div_le_iff₀ hkR]
      have h1 : (HX.card : ℝ) * (HY.card : ℝ) ≤ (16 * Real.sqrt (k : ℝ)) * (16 * Real.sqrt (k : ℝ)) :=
        mul_le_mul hHX hHY (Nat.cast_nonneg _) (by positivity)
      have h2 : (16 * Real.sqrt (k : ℝ)) * (16 * Real.sqrt (k : ℝ)) = 256 * (k : ℝ) := by
        have := Real.mul_self_sqrt hkR.le; nlinarith
      have h3 : (d : ℝ) * ((HX.card : ℝ) * (HY.card : ℝ)) ≤ (d : ℝ) * (256 * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
      nlinarith [show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]
    have hsum : ((HX.card : ℝ) + (HY.card : ℝ)) * Real.log (k : ℝ) ≤
        32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_right (add_le_add hHX hHY) hlogk
      linarith
    calc pairContrib ω X Y HX HY
        ≤ (edgeCount ω HX HY : ℝ) := pairContrib_le_edgeCount ω X Y HX HY
      _ ≤ K_PR * ((d : ℝ) * (HX.card : ℝ) * (HY.card : ℝ) / (k : ℝ) +
            ((HX.card : ℝ) + (HY.card : ℝ)) * Real.log (k : ℝ)) := hP1
      _ ≤ K_PR * (256 * (d : ℝ) ^ 2 + 32 * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hprod hsum) hK
      _ = 256 * K_PR * (d : ℝ) ^ 2 + 32 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by ring
  · have h0 : pairContrib ω X Y HX HY = 0 := by
      rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
      rcases hne with h1 | h1 <;> simp [pairContrib, h1]
    rw [h0]; positivity

/-- Item 2 (one-sided): `H_X × (M_Y ∪ T_Y)` charged to `H_X`, `M_Y` (quarter budget), and `T_Y ∩ N(H_X)`. -/
private lemma charge_H_MT {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1024 ≤ d)
    (ω : Fin d → Equiv.Perm (Fin k)) (hPR : IsPseudorandom K_PR ω)
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) :
    let HX := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
    let MY := Finset.univ.filter fun j : Fin k => 64 / (d : ℝ) < Y j ∧ Y j ≤ 1 / 16
    let TY := Finset.univ.filter fun j : Fin k => Y j ≤ 64 / (d : ℝ)
    pairContrib ω X Y HX (MY ∪ TY) ≤
      K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) +
      (∑ i ∈ HX, ((d : ℝ) / 2) * X i) +
      (∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) / 2) * Y j) +
      (∑ j ∈ MY, ((d : ℝ) / 4) * Y j) := by
  classical
  intro HX MY TY
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  by_cases hHXe : HX = ∅
  · rw [hHXe]
    have h0 : pairContrib ω X Y ∅ (MY ∪ TY) = 0 := by simp [pairContrib]
    rw [h0]
    have h1 : 0 ≤ K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by positivity
    have h2 : 0 ≤ ∑ j ∈ TY ∩ neighborhood ω ∅, ((d : ℝ) / 2) * Y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hY_nn j)
    have h3 : 0 ≤ ∑ j ∈ MY, ((d : ℝ) / 4) * Y j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hY_nn j)
    simp only [Finset.sum_empty, add_zero]; linarith
  · have hHX_ne : HX.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHXe
    have hHX_card : (HX.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := by
      linarith [card_heavy_le X hX_nn hX_sum, Real.sqrt_nonneg (k : ℝ)]
    have hP2a := hPR.2.1 HX hHX_ne hHX_card
    -- For each j ∈ neighborhood ω HX, pick a witness i0 j ∈ HX with edgeMult ω (i0 j) j ≥ 1
    have hwit : ∀ j ∈ neighborhood ω HX, ∃ i ∈ HX, 1 ≤ edgeMult ω i j := by
      intro j hj
      obtain ⟨i, hi, r, hr⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨i, hi, Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩⟩
    choose i0 hi0_mem hi0_edge using hwit
    -- Swap sums in pairContrib to sum over j ∈ MY ∪ TY first
    have hswap : pairContrib ω X Y HX (MY ∪ TY) =
        ∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX,
          ∑ i ∈ HX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) := by
      unfold pairContrib
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset Finset.inter_subset_left]
      intro j hj hjN
      refine Finset.sum_eq_zero fun i hi => ?_
      have h0 : edgeMult ω i j = 0 := by
        by_contra hne
        obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have : j ∈ neighborhood ω HX := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, i, hi, r, (Finset.mem_filter.mp hr).2⟩
        exact hjN (Finset.mem_inter.mpr ⟨hj, this⟩)
      simp [h0]
    -- For each j ∈ N(HX), retain 1 edge from i0 j and put the rest into excess (∑_{i ∈ HX} A_{ij} - 1)
    have hper_j (j : Fin k) (hjN : j ∈ neighborhood ω HX) :
        ∑ i ∈ HX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
          min 1 ((d : ℝ) * X (i0 j hjN) * Y j) + ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) := by
      have hi0 := hi0_mem j hjN
      have he0 : (1 : ℝ) ≤ (edgeMult ω (i0 j hjN) j : ℝ) := by exact_mod_cast hi0_edge j hjN
      have hterm (i : Fin k) (hi : i ∈ HX) :
          (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
            (if i = i0 j hjN then min 1 ((d : ℝ) * X (i0 j hjN) * Y j) - 1 else 0) +
              (edgeMult ω i j : ℝ) := by
        by_cases heq : i = i0 j hjN
        · subst heq
          simp only [↓reduceIte]
          have hle1 : min 1 ((d : ℝ) * X (i0 j hjN) * Y j) ≤ 1 := min_le_left _ _
          nlinarith
        · simp only [heq, ↓reduceIte, zero_add]
          calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
              ≤ (edgeMult ω i j : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
            _ = (edgeMult ω i j : ℝ) := mul_one _
      calc ∑ i ∈ HX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
          ≤ ∑ i ∈ HX, ((if i = i0 j hjN then min 1 ((d : ℝ) * X (i0 j hjN) * Y j) - 1 else 0) +
              (edgeMult ω i j : ℝ)) := Finset.sum_le_sum hterm
        _ = (min 1 ((d : ℝ) * X (i0 j hjN) * Y j) - 1) + ∑ i ∈ HX, (edgeMult ω i j : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' HX (i0 j hjN), if_pos hi0]
        _ = min 1 ((d : ℝ) * X (i0 j hjN) * Y j) + ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) := by ring
    -- Split (MY ∪ TY) ∩ N(HX) into disjoint (MY ∩ N(HX)) and (TY ∩ N(HX))
    have hdisj_MT : Disjoint MY TY := Finset.disjoint_left.mpr fun j h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2]
    have hdisj_N : Disjoint (MY ∩ neighborhood ω HX) (TY ∩ neighborhood ω HX) :=
      Finset.disjoint_left.mpr fun j h1 h2 =>
        Finset.disjoint_left.mp hdisj_MT (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    have hunion_N : (MY ∪ TY) ∩ neighborhood ω HX =
        (MY ∩ neighborhood ω HX) ∪ (TY ∩ neighborhood ω HX) := Finset.union_inter_distrib_right _ _ _
    -- Bound excess sum over N(HX)
    have hexcess : ∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX, ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) ≤
        K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
      have hsub : ∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX, ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) ≤
          ∑ j ∈ neighborhood ω HX, ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j hjN _ => ?_
        have h1 : (1 : ℝ) ≤ (edgeMult ω (i0 j hjN) j : ℝ) := by exact_mod_cast hi0_edge j hjN
        have h2 : (edgeMult ω (i0 j hjN) j : ℝ) ≤ ∑ i ∈ HX, (edgeMult ω i j : ℝ) :=
          Finset.single_le_sum (f := fun i => (edgeMult ω i j : ℝ)) (fun i _ => Nat.cast_nonneg _) (hi0_mem j hjN)
        linarith
      have heq_ex : ∑ j ∈ neighborhood ω HX, ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1) =
          ((d * HX.card - (neighborhood ω HX).card : ℕ) : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (neighborhood_card_le ω HX), Nat.cast_mul]
        congr 1
        rw [Finset.sum_comm]
        have hcol (i : Fin k) (hi : i ∈ HX) :
            ∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ) = (d : ℝ) := by
          have hsub_u : ∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ) =
              ∑ j : Fin k, (edgeMult ω i j : ℝ) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjN => ?_
            have h0 : edgeMult ω i j = 0 := by
              by_contra hne
              obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
              exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, r, (Finset.mem_filter.mp hr).2⟩)
            simp [h0]
          rw [hsub_u]; exact_mod_cast sum_edgeMult_col ω i
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact (hsub.trans_eq heq_ex).trans hP2a
    -- Bound retained terms on MY ∩ N(HX)
    have hMY_bd : ∑ j ∈ (MY ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) ≤
        ∑ j ∈ MY, ((d : ℝ) / 4) * Y j := by
      have h1 : ∑ j ∈ (MY ∩ neighborhood ω HX).attach,
            min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) ≤
          ∑ j ∈ (MY ∩ neighborhood ω HX).attach, ((d : ℝ) / 4) * Y j.1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hjMY := (Finset.mem_inter.mp j.2).1
        have hYgt : 64 / (d : ℝ) < Y j.1 := (Finset.mem_filter.mp hjMY).2.1
        have h64 : (64 : ℝ) < (d : ℝ) * Y j.1 := by
          rwa [div_lt_iff₀ hd_pos, mul_comm] at hYgt
        exact (min_le_left _ _).trans (by linarith)
      calc _ ≤ ∑ j ∈ (MY ∩ neighborhood ω HX).attach, ((d : ℝ) / 4) * Y j.1 := h1
        _ = ∑ j ∈ MY ∩ neighborhood ω HX, ((d : ℝ) / 4) * Y j :=
            Finset.sum_attach (MY ∩ neighborhood ω HX) (fun j => ((d : ℝ) / 4) * Y j)
        _ ≤ ∑ j ∈ MY, ((d : ℝ) / 4) * Y j :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun j _ _ =>
              mul_nonneg (by positivity) (hY_nn j)
    -- Bound retained terms on TY ∩ N(HX) via AM-GM
    have hTY_bd : ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) ≤
        (∑ i ∈ HX, ((d : ℝ) / 2) * X i) + (∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) / 2) * Y j) := by
      have h1 : ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
            min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) ≤
          ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
            (X (i0 j.1 (Finset.mem_inter.mp j.2).2) / 2 + ((d : ℝ) * Y j.1) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have heq : (d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1 =
            X (i0 j.1 (Finset.mem_inter.mp j.2).2) * ((d : ℝ) * Y j.1) := by ring
        rw [heq]
        exact min_one_mul_le_half_add (hX_nn _) (mul_nonneg hd_pos.le (hY_nn _))
      rw [Finset.sum_add_distrib] at h1
      have hYpart : ∑ j ∈ (TY ∩ neighborhood ω HX).attach, ((d : ℝ) * Y j.1) / 2 =
          ∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) / 2) * Y j := by
        calc ∑ j ∈ (TY ∩ neighborhood ω HX).attach, ((d : ℝ) * Y j.1) / 2
            = ∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) * Y j) / 2 :=
              Finset.sum_attach _ (fun j => ((d : ℝ) * Y j) / 2)
          _ = ∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) / 2) * Y j :=
              Finset.sum_congr rfl fun j _ => by ring
      have hXpart : ∑ j ∈ (TY ∩ neighborhood ω HX).attach, X (i0 j.1 (Finset.mem_inter.mp j.2).2) / 2 ≤
          ∑ i ∈ HX, ((d : ℝ) / 2) * X i := by
        -- Group by i ∈ HX: each i is chosen for at most d values of j (since edgeMult ω i j ≥ 1)
        have hgroup : ∑ j ∈ (TY ∩ neighborhood ω HX).attach, X (i0 j.1 (Finset.mem_inter.mp j.2).2) / 2 =
            ∑ i ∈ HX, ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
              if i0 j.1 (Finset.mem_inter.mp j.2).2 = i then X i / 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (i0 j.1 (Finset.mem_inter.mp j.2).2)]
          · simp
          · intro i _ hne; exact if_neg hne.symm
          · intro h; exact absurd (hi0_mem j.1 (Finset.mem_inter.mp j.2).2) h
        rw [hgroup]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcnt_le : ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
              (if i0 j.1 (Finset.mem_inter.mp j.2).2 = i then (1 : ℝ) else 0) ≤ (d : ℝ) := by
          calc ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
                (if i0 j.1 (Finset.mem_inter.mp j.2).2 = i then (1 : ℝ) else 0)
              ≤ ∑ j ∈ (TY ∩ neighborhood ω HX).attach, (edgeMult ω i j.1 : ℝ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs with heq
                · rw [← heq]; exact_mod_cast hi0_edge j.1 (Finset.mem_inter.mp j.2).2
                · exact Nat.cast_nonneg _
            _ = ∑ j ∈ TY ∩ neighborhood ω HX, (edgeMult ω i j : ℝ) :=
                Finset.sum_attach _ (fun j => (edgeMult ω i j : ℝ))
            _ ≤ ∑ j : Fin k, (edgeMult ω i j : ℝ) :=
                Finset.sum_le_univ_sum_of_nonneg fun j => Nat.cast_nonneg _
            _ = (d : ℝ) := by exact_mod_cast sum_edgeMult_col ω i
        have hrew : ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
              (if i0 j.1 (Finset.mem_inter.mp j.2).2 = i then X i / 2 else 0) =
            (∑ j ∈ (TY ∩ neighborhood ω HX).attach,
              (if i0 j.1 (Finset.mem_inter.mp j.2).2 = i then (1 : ℝ) else 0)) * (X i / 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hrew]
        calc _ ≤ (d : ℝ) * (X i / 2) := mul_le_mul_of_nonneg_right hcnt_le (by linarith [hX_nn i])
          _ = ((d : ℝ) / 2) * X i := by ring
      linarith
    -- Combine all pieces!
    rw [hswap]
    have hstep1 : ∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX,
          ∑ i ∈ HX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
        (∑ j ∈ ((MY ∪ TY) ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1)) +
        (∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX, ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1)) := by
      rw [← Finset.sum_attach ((MY ∪ TY) ∩ neighborhood ω HX)
        (fun j => ∑ i ∈ HX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j))]
      rw [← Finset.sum_attach ((MY ∪ TY) ∩ neighborhood ω HX)
        (fun j => ((∑ i ∈ HX, (edgeMult ω i j : ℝ)) - 1))]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hper_j j.1 (Finset.mem_inter.mp j.2).2
    have hsplit_ret : ∑ j ∈ ((MY ∪ TY) ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) =
        (∑ j ∈ (MY ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1)) +
        (∑ j ∈ (TY ∩ neighborhood ω HX).attach,
          min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1)) := by
      let g : Fin k → ℝ := fun j =>
        if h : j ∈ neighborhood ω HX then min 1 ((d : ℝ) * X (i0 j h) * Y j) else 0
      have hg1 : ∑ j ∈ ((MY ∪ TY) ∩ neighborhood ω HX).attach,
            min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) =
          ∑ j ∈ (MY ∪ TY) ∩ neighborhood ω HX, g j := by
        rw [← Finset.sum_attach ((MY ∪ TY) ∩ neighborhood ω HX) g]
        refine Finset.sum_congr rfl fun j _ => by simp [g, (Finset.mem_inter.mp j.2).2]
      have hg2 : ∑ j ∈ (MY ∩ neighborhood ω HX).attach,
            min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) =
          ∑ j ∈ MY ∩ neighborhood ω HX, g j := by
        rw [← Finset.sum_attach (MY ∩ neighborhood ω HX) g]
        refine Finset.sum_congr rfl fun j _ => by simp [g, (Finset.mem_inter.mp j.2).2]
      have hg3 : ∑ j ∈ (TY ∩ neighborhood ω HX).attach,
            min 1 ((d : ℝ) * X (i0 j.1 (Finset.mem_inter.mp j.2).2) * Y j.1) =
          ∑ j ∈ TY ∩ neighborhood ω HX, g j := by
        rw [← Finset.sum_attach (TY ∩ neighborhood ω HX) g]
        refine Finset.sum_congr rfl fun j _ => by simp [g, (Finset.mem_inter.mp j.2).2]
      rw [hg1, hg2, hg3, hunion_N, Finset.sum_union hdisj_N]
    linarith

/-- Item 3: `T_X × T_Y` bounded via double finite layer-cake + (P1). -/
private lemma charge_TT {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1 ≤ d)
    (ω : Fin d → Equiv.Perm (Fin k)) (hPR : IsPseudorandom K_PR ω)
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) (hY_sum : ∑ j, Y j = Real.sqrt (k : ℝ)) :
    let TX := Finset.univ.filter fun i : Fin k => X i ≤ 64 / (d : ℝ)
    let TY := Finset.univ.filter fun j : Fin k => Y j ≤ 64 / (d : ℝ)
    pairContrib ω X Y TX TY ≤
      K_PR * (d : ℝ) ^ 2 + 128 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
  classical
  intro TX TY
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  -- First bound min(1, d X_i Y_j) ≤ d X_i Y_j
  have hle_mul : pairContrib ω X Y TX TY ≤
      (d : ℝ) * ∑ i ∈ TX, ∑ j ∈ TY, (edgeMult ω i j : ℝ) * X i * Y j := by
    unfold pairContrib
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
        ≤ (edgeMult ω i j : ℝ) * ((d : ℝ) * X i * Y j) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ = (d : ℝ) * ((edgeMult ω i j : ℝ) * X i * Y j) := by ring
  -- Breakpoints for X on TX and Y on TY (both in [0, 64/d])
  obtain ⟨u, hu0, hu_mono, hu_last, hu_mem⟩ :=
    exists_breakpoints TX X (by positivity : (0 : ℝ) ≤ 64 / (d : ℝ))
      (fun i hi => ⟨hX_nn i, (Finset.mem_filter.mp hi).2⟩)
  obtain ⟨v, hv0, hv_mono, hv_last, hv_mem⟩ :=
    exists_breakpoints TY Y (by positivity : (0 : ℝ) ≤ 64 / (d : ℝ))
      (fun j hj => ⟨hY_nn j, (Finset.mem_filter.mp hj).2⟩)
  -- Express X i and Y j via layer-cake indicators
  have hX_lc (i : Fin k) (hi : i ∈ TX) :
      X i = ∑ a : Fin k, (u a.succ - u a.castSucc) * (if u a.succ ≤ X i then (1 : ℝ) else 0) := by
    have h1 := finite_layer_cake_sum ({i} : Finset (Fin k)) X
      (t := 64 / (d : ℝ)) (fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact ⟨hX_nn i, (Finset.mem_filter.mp hi).2⟩)
      u hu0 hu_mono (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hu_mem i hi)
    rw [Finset.sum_singleton] at h1
    refine h1.trans (Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : u a.succ ≤ X i <;> simp [Finset.filter_singleton, h]
  have hY_lc (j : Fin k) (hj : j ∈ TY) :
      Y j = ∑ b : Fin k, (v b.succ - v b.castSucc) * (if v b.succ ≤ Y j then (1 : ℝ) else 0) := by
    have h1 := finite_layer_cake_sum ({j} : Finset (Fin k)) Y
      (t := 64 / (d : ℝ)) (fun y hy => by
        rw [Finset.mem_singleton.mp hy]; exact ⟨hY_nn j, (Finset.mem_filter.mp hj).2⟩)
      v hv0 hv_mono (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hv_mem j hj)
    rw [Finset.sum_singleton] at h1
    refine h1.trans (Finset.sum_congr rfl fun b _ => ?_)
    by_cases h : v b.succ ≤ Y j <;> simp [Finset.filter_singleton, h]
  let Aset : Fin k → Finset (Fin k) := fun a => TX.filter fun i => u a.succ ≤ X i
  let Bset : Fin k → Finset (Fin k) := fun b => TY.filter fun j => v b.succ ≤ Y j
  have hdouble : ∑ i ∈ TX, ∑ j ∈ TY, (edgeMult ω i j : ℝ) * X i * Y j =
      ∑ a : Fin k, ∑ b : Fin k, (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
        (edgeCount ω (Aset a) (Bset b) : ℝ) := by
    have h1 : ∑ i ∈ TX, ∑ j ∈ TY, (edgeMult ω i j : ℝ) * X i * Y j =
        ∑ i ∈ TX, ∑ j ∈ TY, ∑ a : Fin k, ∑ b : Fin k,
          (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
            ((edgeMult ω i j : ℝ) * (if u a.succ ≤ X i then (1 : ℝ) else 0) *
              (if v b.succ ≤ Y j then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      conv_lhs => rw [hX_lc i hi, hY_lc j hj]
      calc (edgeMult ω i j : ℝ) *
              (∑ a : Fin k, (u a.succ - u a.castSucc) * (if u a.succ ≤ X i then (1 : ℝ) else 0)) *
              (∑ b : Fin k, (v b.succ - v b.castSucc) * (if v b.succ ≤ Y j then (1 : ℝ) else 0))
          = (∑ a : Fin k, (edgeMult ω i j : ℝ) *
              ((u a.succ - u a.castSucc) * (if u a.succ ≤ X i then (1 : ℝ) else 0))) *
              (∑ b : Fin k, (v b.succ - v b.castSucc) * (if v b.succ ≤ Y j then (1 : ℝ) else 0)) := by
            congr 1; rw [Finset.mul_sum]
        _ = ∑ a : Fin k, ∑ b : Fin k,
              (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
                ((edgeMult ω i j : ℝ) * (if u a.succ ≤ X i then (1 : ℝ) else 0) *
                  (if v b.succ ≤ Y j then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    -- Swap sums: (i, j, a, b) -> (a, b, i, j)
    trans (∑ a : Fin k, ∑ b : Fin k, ∑ i ∈ TX, ∑ j ∈ TY,
        (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
          ((edgeMult ω i j : ℝ) * (if u a.succ ≤ X i then (1 : ℝ) else 0) *
            (if v b.succ ≤ Y j then (1 : ℝ) else 0)))
    · calc _ = ∑ i ∈ TX, ∑ a : Fin k, ∑ j ∈ TY, ∑ b : Fin k, _ :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin k, ∑ i ∈ TX, ∑ j ∈ TY, ∑ b : Fin k, _ := Finset.sum_comm
        _ = ∑ a : Fin k, ∑ i ∈ TX, ∑ b : Fin k, ∑ j ∈ TY, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin k, ∑ b : Fin k, ∑ i ∈ TX, ∑ j ∈ TY, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [← Finset.mul_sum]
      congr 1
      unfold edgeCount
      dsimp only [Aset, Bset]
      push_cast
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : u a.succ ≤ X i
      · simp only [hi, ↓reduceIte, mul_one]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : v b.succ ≤ Y j <;> simp [hj]
      · simp [hi]
  -- Apply (P1) to each (Aset a, Bset b)
  have hP1_ab (a b : Fin k) :
      (edgeCount ω (Aset a) (Bset b) : ℝ) ≤
        K_PR * ((d : ℝ) * ((Aset a).card : ℝ) * ((Bset b).card : ℝ) / (k : ℝ) +
          (((Aset a).card : ℝ) + ((Bset b).card : ℝ)) * Real.log (k : ℝ)) := by
    by_cases hne : (Aset a).Nonempty ∧ (Bset b).Nonempty
    · exact hPR.1 (Aset a) (Bset b) hne.1 hne.2
    · have h0 : edgeCount ω (Aset a) (Bset b) = 0 := by
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
        rcases hne with h1 | h1 <;> simp [edgeCount, h1]
      rw [h0, Nat.cast_zero]; positivity
  -- Telescope helpers
  have hdu_nn (a : Fin k) : 0 ≤ u a.succ - u a.castSucc :=
    sub_nonneg.mpr (hu_mono (Fin.castSucc_le_succ a))
  have hdv_nn (b : Fin k) : 0 ≤ v b.succ - v b.castSucc :=
    sub_nonneg.mpr (hv_mono (Fin.castSucc_le_succ b))
  have htele (m : ℕ) (w : Fin (m + 1) → ℝ) :
      ∑ r : Fin m, (w r.succ - w r.castSucc) = w (Fin.last m) - w 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ r : Fin m, (w r.castSucc.succ - w r.castSucc.castSucc) = w (Fin.last m).castSucc - w 0 :=
        ih (fun j : Fin (m + 1) => w j.castSucc)
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [h1, hlast]; ring
  have hsum_du : ∑ a : Fin k, (u a.succ - u a.castSucc) ≤ 64 / (d : ℝ) := by
    rw [htele k u, hu0, sub_zero]; exact hu_last
  have hsum_dv : ∑ b : Fin k, (v b.succ - v b.castSucc) ≤ 64 / (d : ℝ) := by
    rw [htele k v, hv0, sub_zero]; exact hv_last
  have hsum_duA : ∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h1 := finite_layer_cake_sum TX X (t := 64 / (d : ℝ))
      (fun i hi => ⟨hX_nn i, (Finset.mem_filter.mp hi).2⟩) u hu0 hu_mono hu_mem
    rw [← h1]
    exact (Finset.sum_le_univ_sum_of_nonneg hX_nn).trans_eq hX_sum
  have hsum_dvB : ∑ b : Fin k, (v b.succ - v b.castSucc) * ((Bset b).card : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h1 := finite_layer_cake_sum TY Y (t := 64 / (d : ℝ))
      (fun j hj => ⟨hY_nn j, (Finset.mem_filter.mp hj).2⟩) v hv0 hv_mono hv_mem
    rw [← h1]
    exact (Finset.sum_le_univ_sum_of_nonneg hY_nn).trans_eq hY_sum
  -- Combine into the final bound
  have hsum_bound : ∑ a : Fin k, ∑ b : Fin k,
        (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
          (edgeCount ω (Aset a) (Bset b) : ℝ) ≤
      K_PR * (d : ℝ) + 128 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) := by
    have h1 : ∑ a : Fin k, ∑ b : Fin k,
          (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
            (edgeCount ω (Aset a) (Bset b) : ℝ) ≤
        ∑ a : Fin k, ∑ b : Fin k,
          ((K_PR * (d : ℝ) / (k : ℝ)) *
              ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
              ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) +
            (K_PR * Real.log (k : ℝ)) *
              ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) * (v b.succ - v b.castSucc) +
            (K_PR * Real.log (k : ℝ)) *
              (u a.succ - u a.castSucc) * ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ))) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (hP1_ab a b) (mul_nonneg (hdu_nn a) (hdv_nn b))
      refine hmul.trans_eq (by ring)
    refine h1.trans ?_
    simp_rw [Finset.sum_add_distrib]
    have ht1 : ∑ a : Fin k, ∑ b : Fin k,
          (K_PR * (d : ℝ) / (k : ℝ)) *
            ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
            ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) ≤ K_PR * (d : ℝ) := by
      have hfac : ∑ a : Fin k, ∑ b : Fin k,
            (K_PR * (d : ℝ) / (k : ℝ)) *
              ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
              ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) =
          (K_PR * (d : ℝ) / (k : ℝ)) *
            (∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
            (∑ b : Fin k, (v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; rw [← Finset.mul_sum]
      rw [hfac]
      have hprod : (∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
            (∑ b : Fin k, (v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) ≤ (k : ℝ) := by
        calc _ ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
              mul_le_mul hsum_duA hsum_dvB
                (Finset.sum_nonneg fun b _ => mul_nonneg (hdv_nn b) (Nat.cast_nonneg _))
                (Real.sqrt_nonneg _)
          _ = (k : ℝ) := Real.mul_self_sqrt hkR.le
      calc (K_PR * (d : ℝ) / (k : ℝ)) * _ * _
          = (K_PR * (d : ℝ) / (k : ℝ)) * ((∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
              (∑ b : Fin k, (v b.succ - v b.castSucc) * ((Bset b).card : ℝ))) := by ring
        _ ≤ (K_PR * (d : ℝ) / (k : ℝ)) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = K_PR * (d : ℝ) := div_mul_cancel₀ _ hkR.ne'
    have ht2 : ∑ a : Fin k, ∑ b : Fin k,
          (K_PR * Real.log (k : ℝ)) *
            ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) * (v b.succ - v b.castSucc) ≤
        64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) := by
      have hfac : ∑ a : Fin k, ∑ b : Fin k,
            (K_PR * Real.log (k : ℝ)) *
              ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) * (v b.succ - v b.castSucc) =
          (K_PR * Real.log (k : ℝ)) *
            ((∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) *
              (∑ b : Fin k, (v b.succ - v b.castSucc))) := by
        symm; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac]
      have hprod := mul_le_mul hsum_duA hsum_dv (Finset.sum_nonneg fun b _ => hdv_nn b) (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg hK hlogk)
      linarith [show (K_PR * Real.log (k : ℝ)) * (Real.sqrt (k : ℝ) * (64 / (d : ℝ))) =
        64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) by ring]
    have ht3 : ∑ a : Fin k, ∑ b : Fin k,
          (K_PR * Real.log (k : ℝ)) *
            (u a.succ - u a.castSucc) * ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) ≤
        64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) := by
      have hfac : ∑ a : Fin k, ∑ b : Fin k,
            (K_PR * Real.log (k : ℝ)) *
              (u a.succ - u a.castSucc) * ((v b.succ - v b.castSucc) * ((Bset b).card : ℝ)) =
          (K_PR * Real.log (k : ℝ)) *
            ((∑ a : Fin k, (u a.succ - u a.castSucc)) *
              (∑ b : Fin k, (v b.succ - v b.castSucc) * ((Bset b).card : ℝ))) := by
        symm; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac]
      have hprod := mul_le_mul hsum_du hsum_dvB
        (Finset.sum_nonneg fun b _ => mul_nonneg (hdv_nn b) (Nat.cast_nonneg _)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg hK hlogk)
      linarith [show (K_PR * Real.log (k : ℝ)) * ((64 / (d : ℝ)) * Real.sqrt (k : ℝ)) =
        64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) by ring]
    calc _ ≤ K_PR * (d : ℝ) +
          64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) +
          64 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = K_PR * (d : ℝ) + 128 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ) := by ring
  calc pairContrib ω X Y TX TY
      ≤ (d : ℝ) * ∑ i ∈ TX, ∑ j ∈ TY, (edgeMult ω i j : ℝ) * X i * Y j := hle_mul
    _ = (d : ℝ) * ∑ a : Fin k, ∑ b : Fin k, (u a.succ - u a.castSucc) * (v b.succ - v b.castSucc) *
          (edgeCount ω (Aset a) (Bset b) : ℝ) := by rw [hdouble]
    _ ≤ (d : ℝ) * (K_PR * (d : ℝ) + 128 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound hd_pos.le
    _ = K_PR * (d : ℝ) ^ 2 + 128 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
        field_simp [hd_pos.ne']

/-- Item 4 (one-sided): `M_X × T_Y` split into `T_Y1 = T_Y ∩ N(H_X)` (via layer-cake + (P2b))
    and `T_Y2 = T_Y \ N(H_X)` (charged to `T_Y2` budget + extreme point on `[0, 1/16]^k` + (P2a)). -/
private lemma charge_MT {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1024 ≤ d)
    (ω : Fin d → Equiv.Perm (Fin k)) (hPR : IsPseudorandom K_PR ω)
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) :
    let HX := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
    let MX := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / 16
    let TY := Finset.univ.filter fun j : Fin k => Y j ≤ 64 / (d : ℝ)
    pairContrib ω X Y MX TY ≤
      (∑ j ∈ TY \ neighborhood ω HX, ((d : ℝ) / 2) * Y j) +
      68 * K_PR * (d : ℝ) ^ 2 + 72 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
  classical
  intro HX MX TY
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have : (1 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.sq_sqrt hkR.le, Real.sqrt_nonneg (k : ℝ)]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  let TY1 := TY ∩ neighborhood ω HX
  let TY2 := TY \ neighborhood ω HX
  have hsplit : pairContrib ω X Y MX TY =
      pairContrib ω X Y MX TY1 + pairContrib ω X Y MX TY2 := by
    unfold pairContrib
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdisj : Disjoint TY1 TY2 := Finset.disjoint_left.mpr fun j h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : TY1 ∪ TY2 = TY := by
      ext j; simp only [Finset.mem_union, TY1, TY2, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  -- Subcase 4a: MX × TY1 via single layer-cake on MX + (P2b)
  have h4a : pairContrib ω X Y MX TY1 ≤
      64 * K_PR * (d : ℝ) ^ 2 + 68 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
    by_cases hHXe : HX = ∅
    · have hTY1e : TY1 = ∅ := by
        ext j; simp [TY1, neighborhood, hHXe]
      rw [hTY1e]; simp only [pairContrib, Finset.sum_empty, Finset.sum_const_zero]; positivity
    · have hHX_ne : HX.Nonempty := Finset.nonempty_iff_ne_empty.mpr hHXe
      have hHX_card : (HX.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := by
        linarith [card_heavy_le X hX_nn hX_sum, Real.sqrt_nonneg (k : ℝ)]
      have hstep1 : pairContrib ω X Y MX TY1 ≤
          64 * ∑ i ∈ MX, X i * (∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ)) := by
        unfold pairContrib
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_assoc, Finset.mul_sum]
        have hsub : ∑ j ∈ TY1, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
            ∑ j ∈ TY1, 64 * X i * (edgeMult ω i j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hYle : Y j ≤ 64 / (d : ℝ) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
          have hdY : (d : ℝ) * Y j ≤ 64 := by rwa [le_div_iff₀ hd_pos, mul_comm] at hYle
          calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
              ≤ (edgeMult ω i j : ℝ) * ((d : ℝ) * X i * Y j) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
            _ = ((d : ℝ) * Y j) * (X i * (edgeMult ω i j : ℝ)) := by ring
            _ ≤ 64 * (X i * (edgeMult ω i j : ℝ)) :=
                mul_le_mul_of_nonneg_right hdY (mul_nonneg (hX_nn i) (Nat.cast_nonneg _))
            _ = 64 * X i * (edgeMult ω i j : ℝ) := by ring
        exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun j _ _ => mul_nonneg (mul_nonneg (by norm_num) (hX_nn i)) (Nat.cast_nonneg _))
      obtain ⟨u, hu0, hu_mono, hu_last, hu_mem⟩ :=
        exists_breakpoints MX X (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (fun i hi => ⟨hX_nn i, (Finset.mem_filter.mp hi).2.2⟩)
      have hX_lc (i : Fin k) (hi : i ∈ MX) :
          X i = ∑ a : Fin k, (u a.succ - u a.castSucc) * (if u a.succ ≤ X i then (1 : ℝ) else 0) := by
        have h1 := finite_layer_cake_sum ({i} : Finset (Fin k)) X
          (t := 1 / 16) (fun x hx => by
            rw [Finset.mem_singleton.mp hx]; exact ⟨hX_nn i, (Finset.mem_filter.mp hi).2.2⟩)
          u hu0 hu_mono (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hu_mem i hi)
        rw [Finset.sum_singleton] at h1
        refine h1.trans (Finset.sum_congr rfl fun a _ => ?_)
        by_cases h : u a.succ ≤ X i <;> simp [Finset.filter_singleton, h]
      let Aset : Fin k → Finset (Fin k) := fun a => MX.filter fun i => u a.succ ≤ X i
      have hlc_eq : ∑ i ∈ MX, X i * (∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ)) =
          ∑ a : Fin k, (u a.succ - u a.castSucc) * (edgeCount ω (Aset a) (neighborhood ω HX) : ℝ) := by
        have h1 : ∑ i ∈ MX, X i * (∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ)) =
            ∑ i ∈ MX, ∑ a : Fin k, (u a.succ - u a.castSucc) *
              ((if u a.succ ≤ X i then (1 : ℝ) else 0) * ∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          conv_lhs => rw [hX_lc i hi]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]; congr 1
        unfold edgeCount; dsimp only [Aset]; push_cast
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : u a.succ ≤ X i
        · simp [hi]
        · simp [hi]
      have hP2b_a (a : Fin k) :
          (edgeCount ω (Aset a) (neighborhood ω HX) : ℝ) ≤
            K_PR * ((d : ℝ) ^ 2 * ((Aset a).card : ℝ) / Real.sqrt (k : ℝ) +
              (Real.sqrt (k : ℝ) + ((Aset a).card : ℝ)) * Real.log (k : ℝ)) := by
        have hdisj : Disjoint HX (Aset a) := Finset.disjoint_left.mpr fun i h1 h2 => by
          have hH := (Finset.mem_filter.mp h1).2
          have hM := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
          linarith
        exact hPR.2.2.1 HX (Aset a) hHX_ne hHX_card hdisj
      have hdu_nn (a : Fin k) : 0 ≤ u a.succ - u a.castSucc :=
        sub_nonneg.mpr (hu_mono (Fin.castSucc_le_succ a))
      have htele : ∑ a : Fin k, (u a.succ - u a.castSucc) = u (Fin.last k) - u 0 := by
        have ht : ∀ (m : ℕ) (w : Fin (m + 1) → ℝ),
            ∑ r : Fin m, (w r.succ - w r.castSucc) = w (Fin.last m) - w 0 := by
          intro m; induction m with
          | zero => intro w; simp
          | succ m ih =>
            intro w; rw [Fin.sum_univ_castSucc]
            have h1 : ∑ r : Fin m, (w r.castSucc.succ - w r.castSucc.castSucc) = w (Fin.last m).castSucc - w 0 :=
              ih (fun j : Fin (m + 1) => w j.castSucc)
            have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
            rw [h1, hlast]; ring
        exact ht k u
      have hsum_du : ∑ a : Fin k, (u a.succ - u a.castSucc) ≤ 1 / 16 := by
        rw [htele, hu0, sub_zero]; exact hu_last
      have hsum_duA : ∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ) ≤ Real.sqrt (k : ℝ) := by
        have h1 := finite_layer_cake_sum MX X (t := 1 / 16)
          (fun i hi => ⟨hX_nn i, (Finset.mem_filter.mp hi).2.2⟩) u hu0 hu_mono hu_mem
        rw [← h1]
        exact (Finset.sum_le_univ_sum_of_nonneg hX_nn).trans_eq hX_sum
      have hsum_bd : ∑ a : Fin k, (u a.succ - u a.castSucc) *
            (edgeCount ω (Aset a) (neighborhood ω HX) : ℝ) ≤
          K_PR * (d : ℝ) ^ 2 + (17 / 16 : ℝ) * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
        have h1 : ∑ a : Fin k, (u a.succ - u a.castSucc) *
              (edgeCount ω (Aset a) (neighborhood ω HX) : ℝ) ≤
            ∑ a : Fin k,
              ((K_PR * (d : ℝ) ^ 2 / Real.sqrt (k : ℝ)) *
                  ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) +
                (K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) * (u a.succ - u a.castSucc) +
                (K_PR * Real.log (k : ℝ)) * ((u a.succ - u a.castSucc) * ((Aset a).card : ℝ))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hmul := mul_le_mul_of_nonneg_left (hP2b_a a) (hdu_nn a)
          refine hmul.trans_eq (by ring)
        refine h1.trans ?_
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have ht1 : (K_PR * (d : ℝ) ^ 2 / Real.sqrt (k : ℝ)) *
              (∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) ≤
            K_PR * (d : ℝ) ^ 2 := by
          calc _ ≤ (K_PR * (d : ℝ) ^ 2 / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
                mul_le_mul_of_nonneg_left hsum_duA (by positivity)
            _ = K_PR * (d : ℝ) ^ 2 := div_mul_cancel₀ _ hs_pos.ne'
        have ht2 : (K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) *
              (∑ a : Fin k, (u a.succ - u a.castSucc)) ≤
            (1 / 16 : ℝ) * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsum_du (by positivity : 0 ≤ K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ))
          linarith
        have ht3 : (K_PR * Real.log (k : ℝ)) *
              (∑ a : Fin k, (u a.succ - u a.castSucc) * ((Aset a).card : ℝ)) ≤
            K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsum_duA (mul_nonneg hK hlogk)
          linarith
        linarith
      calc pairContrib ω X Y MX TY1
          ≤ 64 * ∑ i ∈ MX, X i * (∑ j ∈ neighborhood ω HX, (edgeMult ω i j : ℝ)) := hstep1
        _ = 64 * ∑ a : Fin k, (u a.succ - u a.castSucc) *
              (edgeCount ω (Aset a) (neighborhood ω HX) : ℝ) := by rw [hlc_eq]
        _ ≤ 64 * (K_PR * (d : ℝ) ^ 2 + (17 / 16 : ℝ) * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
        _ = 64 * K_PR * (d : ℝ) ^ 2 + 68 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by ring
  -- Subcase 4b: MX × TY2 via budget + convex extreme-point maximization on [0, 1/16]^k + (P2a)
  have h4b : pairContrib ω X Y MX TY2 ≤
      (∑ j ∈ TY2, ((d : ℝ) / 2) * Y j) +
      4 * K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
    let x₀ : Fin k → ℝ := fun i => if i ∈ MX then X i else 0
    let f : (Fin k → ℝ) → ℝ := fun x =>
      ∑ j : Fin k, max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x i) - 1 / 2)
    have hstep1 : pairContrib ω X Y MX TY2 ≤
        (∑ j ∈ TY2, ((d : ℝ) / 2) * Y j) + 64 * f x₀ := by
      unfold pairContrib
      rw [Finset.sum_comm]
      have hper_j (j : Fin k) (hj : j ∈ TY2) :
          ∑ i ∈ MX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
            ((d : ℝ) / 2) * Y j +
            64 * max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) := by
        have hYle : Y j ≤ 64 / (d : ℝ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        have hdY : (d : ℝ) * Y j ≤ 64 := by rwa [le_div_iff₀ hd_pos, mul_comm] at hYle
        have hsum_x0 : ∑ i ∈ MX, (edgeMult ω i j : ℝ) * X i =
            ∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i := by
          rw [← Finset.sum_subset (Finset.subset_univ MX)]
          · refine Finset.sum_congr rfl fun i hi => by simp [x₀, hi]
          · intro i _ hi; simp [x₀, hi]
        have h1 : ∑ i ∈ MX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
            ((d : ℝ) * Y j) * (∑ i ∈ MX, (edgeMult ω i j : ℝ) * X i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
              ≤ (edgeMult ω i j : ℝ) * ((d : ℝ) * X i * Y j) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
            _ = (d : ℝ) * Y j * ((edgeMult ω i j : ℝ) * X i) := by ring
        rw [hsum_x0] at h1
        have hsplit_max : ∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i ≤
            1 / 2 + max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) := by
          linarith [le_max_right (0 : ℝ) ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2)]
        have h2 : ((d : ℝ) * Y j) * (∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) ≤
            ((d : ℝ) / 2) * Y j +
              ((d : ℝ) * Y j) * max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) := by
          have := mul_le_mul_of_nonneg_left hsplit_max (mul_nonneg hd_pos.le (hY_nn j))
          linarith
        have h3 : ((d : ℝ) * Y j) * max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) ≤
            64 * max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) :=
          mul_le_mul_of_nonneg_right hdY (le_max_left _ _)
        linarith
      calc ∑ j ∈ TY2, ∑ i ∈ MX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
          ≤ ∑ j ∈ TY2, (((d : ℝ) / 2) * Y j +
              64 * max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2)) :=
            Finset.sum_le_sum hper_j
        _ = (∑ j ∈ TY2, ((d : ℝ) / 2) * Y j) +
              64 * ∑ j ∈ TY2, max 0 ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x₀ i) - 1 / 2) := by
            rw [Finset.sum_add_distrib]; congr 1; rw [Finset.mul_sum]
        _ ≤ (∑ j ∈ TY2, ((d : ℝ) / 2) * Y j) + 64 * f x₀ := by
            gcongr
            exact Finset.sum_le_univ_sum_of_nonneg fun j => le_max_left _ _
    have hconv : ∀ (x y : Fin k → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
        f (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * f x + t * f y := fun x y t ht0 ht1 => by
      dsimp [f]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hlin : (∑ i : Fin k, (edgeMult ω i j : ℝ) * ((1 - t) * x i + t * y i)) - 1 / 2 =
          (1 - t) * ((∑ i : Fin k, (edgeMult ω i j : ℝ) * x i) - 1 / 2) +
            t * ((∑ i : Fin k, (edgeMult ω i j : ℝ) * y i) - 1 / 2) := by
        have hexp : ∑ i : Fin k, (edgeMult ω i j : ℝ) * ((1 - t) * x i + t * y i) =
            (1 - t) * (∑ i : Fin k, (edgeMult ω i j : ℝ) * x i) +
              t * (∑ i : Fin k, (edgeMult ω i j : ℝ) * y i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp]; ring
      rw [hlin]
      apply max_le
      · exact add_nonneg (mul_nonneg (by linarith) (le_max_left _ _))
          (mul_nonneg ht0 (le_max_left _ _))
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    have hx0_bd : ∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1 / 16 := fun i => by
      dsimp [x₀]; split_ifs with hi
      · exact ⟨hX_nn i, (Finset.mem_filter.mp hi).2.2⟩
      · exact ⟨le_rfl, by norm_num⟩
    have hx0_sum : ∑ i : Fin k, x₀ i ≤ Real.sqrt (k : ℝ) := by
      calc ∑ i : Fin k, x₀ i ≤ ∑ i : Fin k, X i := Finset.sum_le_sum fun i _ => by
            dsimp [x₀]; split_ifs; exact le_rfl; exact hX_nn i
        _ = Real.sqrt (k : ℝ) := hX_sum
    obtain ⟨xs, hxs_bd, hxs_sum, hf_le, hxs_mid⟩ :=
      exists_extreme_capped_simplex (by norm_num : (0 : ℝ) < 1 / 16) f hconv x₀ hx0_bd hx0_sum
    let Astar := Finset.univ.filter fun i : Fin k => (0 : ℝ) < xs i
    have hAstar_card : (Astar.card : ℝ) ≤ 32 * Real.sqrt (k : ℝ) := by
      let Full := Finset.univ.filter fun i : Fin k => xs i = 1 / 16
      let Mid := Finset.univ.filter fun i : Fin k => 0 < xs i ∧ xs i < 1 / 16
      have hsub : Astar ⊆ Full ∪ Mid := fun i hi => by
        have hpos := (Finset.mem_filter.mp hi).2
        by_cases heq : xs i = 1 / 16
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpos, lt_of_le_of_ne (hxs_bd i).2 heq⟩)
      have hFull : (Full.card : ℝ) * (1 / 16 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        calc (Full.card : ℝ) * (1 / 16 : ℝ) = ∑ i ∈ Full, xs i := by
              rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2,
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i : Fin k, xs i := Finset.sum_le_univ_sum_of_nonneg fun i => (hxs_bd i).1
          _ ≤ Real.sqrt (k : ℝ) := hxs_sum
      have hcard_le : Astar.card ≤ Full.card + Mid.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le Full Mid)
      have hcardR : (Astar.card : ℝ) ≤ (Full.card : ℝ) + (Mid.card : ℝ) := by exact_mod_cast hcard_le
      have hMidR : (Mid.card : ℝ) ≤ 1 := by exact_mod_cast hxs_mid
      linarith
    -- Bound f xs ≤ (1/16) * (d |A*| - |N(A*)|)
    have hfxs_le : f xs ≤ (1 / 16 : ℝ) * K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by
      by_cases hAe : Astar = ∅
      · have hxs0 : ∀ i, xs i = 0 := fun i => by
          by_contra hne
          have hpos : 0 < xs i := lt_of_le_of_ne (hxs_bd i).1 (Ne.symm hne)
          have : i ∈ Astar := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          rw [hAe] at this; exact Finset.notMem_empty i this
        have hf0 : f xs = 0 := by
          dsimp [f]; refine Finset.sum_eq_zero fun j _ => ?_
          simp [hxs0]
        rw [hf0]; positivity
      · have hAne : Astar.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
        have hP2a := hPR.2.1 Astar hAne hAstar_card
        have hsum_le : f xs ≤ (1 / 16 : ℝ) *
            ∑ j ∈ neighborhood ω Astar, ((∑ i ∈ Astar, (edgeMult ω i j : ℝ)) - 1) := by
          dsimp [f]
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.subset_univ (neighborhood ω Astar))]
          · refine Finset.sum_le_sum fun j hjN => ?_
            have hlin : ∑ i : Fin k, (edgeMult ω i j : ℝ) * xs i ≤
                (1 / 16 : ℝ) * ∑ i ∈ Astar, (edgeMult ω i j : ℝ) := by
              rw [Finset.mul_sum]
              rw [← Finset.sum_subset (Finset.subset_univ Astar)]
              · refine Finset.sum_le_sum fun i _ => by
                  nlinarith [(hxs_bd i).2, Nat.cast_nonneg (α := ℝ) (edgeMult ω i j)]
              · intro i _ hiA
                have h0 : xs i = 0 := by
                  by_contra hne
                  have hpos : 0 < xs i := lt_of_le_of_ne (hxs_bd i).1 (Ne.symm hne)
                  exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
                simp [h0]
            obtain ⟨i0, hi0, r0, hr0⟩ := (Finset.mem_filter.mp hjN).2
            have hc1 : (1 : ℝ) ≤ ∑ i ∈ Astar, (edgeMult ω i j : ℝ) := by
              have h1 : (1 : ℝ) ≤ (edgeMult ω i0 j : ℝ) := by
                exact_mod_cast Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ r0, hr0⟩⟩
              exact h1.trans (Finset.single_le_sum (f := fun i => (edgeMult ω i j : ℝ)) (fun i _ => Nat.cast_nonneg _) hi0)
            apply max_le
            · linarith
            · linarith
          · intro j _ hjN
            have h0 : ∑ i : Fin k, (edgeMult ω i j : ℝ) * xs i = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hiA : i ∈ Astar
              · have he0 : edgeMult ω i j = 0 := by
                  by_contra hne
                  obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
                  exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hiA, r, (Finset.mem_filter.mp hr).2⟩)
                simp [he0]
              · have hxs0 : xs i = 0 := by
                  by_contra hne
                  exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hxs_bd i).1 (Ne.symm hne)⟩)
                simp [hxs0]
            rw [h0]; norm_num
        have heq_ex : ∑ j ∈ neighborhood ω Astar, ((∑ i ∈ Astar, (edgeMult ω i j : ℝ)) - 1) =
            ((d * Astar.card - (neighborhood ω Astar).card : ℕ) : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub (neighborhood_card_le ω Astar), Nat.cast_mul]
          congr 1
          rw [Finset.sum_comm]
          have hcol (i : Fin k) (hi : i ∈ Astar) :
              ∑ j ∈ neighborhood ω Astar, (edgeMult ω i j : ℝ) = (d : ℝ) := by
            have hsub_u : ∑ j ∈ neighborhood ω Astar, (edgeMult ω i j : ℝ) =
                ∑ j : Fin k, (edgeMult ω i j : ℝ) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjN => ?_
              have h0 : edgeMult ω i j = 0 := by
                by_contra hne
                obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
                exact hjN (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, r, (Finset.mem_filter.mp hr).2⟩)
              simp [h0]
            rw [hsub_u]; exact_mod_cast sum_edgeMult_col ω i
          rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [heq_ex] at hsum_le
        calc f xs ≤ (1 / 16 : ℝ) * ((d * Astar.card - (neighborhood ω Astar).card : ℕ) : ℝ) := hsum_le
          _ ≤ (1 / 16 : ℝ) * (K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hP2a (by norm_num)
          _ = (1 / 16 : ℝ) * K_PR * ((d : ℝ) ^ 2 + Real.sqrt (k : ℝ) * Real.log (k : ℝ)) := by ring
    linarith
  linarith

/-- Item 5b (one-sided): `M_X × M_Y^{lo}` bounded via dyadic shells + `linear_max_unit_cube` + (P3). -/
private lemma charge_M_Mlo {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1024 ≤ d)
    (hsqd_64 : (64 : ℝ) ≤ Real.sqrt (d : ℝ))
    (hsqd_log : 40 * K_PR * Real.log (k : ℝ) ≤ Real.sqrt (d : ℝ))
    (ω : Fin d → Equiv.Perm (Fin k)) (hPR : IsPseudorandom K_PR ω)
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) :
    let MX := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / 16
    let MY_lo := Finset.univ.filter fun j : Fin k => 64 / (d : ℝ) < Y j ∧ Y j ≤ 1 / Real.sqrt (d : ℝ)
    pairContrib ω X Y MX MY_lo ≤
      ((d : ℝ) / 8) * (∑ j ∈ MY_lo, Y j) +
      4 * K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * (∑ i ∈ MX, X i) +
      K_PR * (d : ℝ) ^ 2 := by
  classical
  intro MX MY_lo
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  set SX : ℝ := ∑ i ∈ MX, X i
  have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun i _ => hX_nn i
  have hSX_le : SX ≤ Real.sqrt (k : ℝ) := (Finset.sum_le_univ_sum_of_nonneg hX_nn).trans_eq hX_sum
  -- Dyadic shell index set Rset = {r ∈ range d | 64 ≤ 2^r ≤ √d}
  let Rset : Finset ℕ := (Finset.range d).filter fun r =>
    (64 : ℝ) ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r ≤ Real.sqrt (d : ℝ)
  let Bshell : ℕ → Finset (Fin k) := fun r =>
    MY_lo.filter fun j => (2 : ℝ) ^ r ≤ (d : ℝ) * Y j ∧ (d : ℝ) * Y j < (2 : ℝ) ^ (r + 1)
  -- Every j ∈ MY_lo belongs to Bshell r for some r ∈ Rset
  have hcover : MY_lo ⊆ Rset.biUnion Bshell := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hdY_gt : (64 : ℝ) < (d : ℝ) * Y j := by
      have := hj'.1; rwa [div_lt_iff₀ hd_pos, mul_comm] at this
    have hdY_le : (d : ℝ) * Y j ≤ Real.sqrt (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hj'.2 hd_pos.le
      have h2 : (d : ℝ) * (1 / Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) := by
        rw [mul_one_div, div_eq_iff hsqd_pos.ne']; exact (Real.mul_self_sqrt hd_pos.le).symm
      linarith
    set m : ℕ := Nat.floor ((d : ℝ) * Y j)
    have hm64 : 64 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_le : (m : ℝ) ≤ (d : ℝ) * Y j := Nat.floor_le (by linarith)
    have hlt_m1 : (d : ℝ) * Y j < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    set r : ℕ := Nat.log 2 m
    have hr_lo : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hr_hi : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have hr6 : 6 ≤ r := by
      have h6 : 2 ^ 6 ≤ m := by omega
      exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) h6
    have hr64 : (64 : ℝ) ≤ (2 : ℝ) ^ r := by
      have h1 : 64 ≤ 2 ^ r := (show 64 = 2 ^ 6 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hr6
      exact_mod_cast h1
    have hr_sqd : (2 : ℝ) ^ r ≤ Real.sqrt (d : ℝ) :=
      (show ((2 : ℝ) ^ r) ≤ (m : ℝ) by exact_mod_cast hr_lo).trans (hm_le.trans hdY_le)
    have hr_lt_d : r < d := by
      have h1 : (r : ℝ) < (2 : ℝ) ^ r := by
        have := Nat.lt_two_pow_self (n := r); exact_mod_cast this
      have h2 : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        nlinarith [Real.sq_sqrt hd_pos.le, Real.sqrt_nonneg (d : ℝ)]
      have h3 : (r : ℝ) < (d : ℝ) := h1.trans_le (hr_sqd.trans h2)
      exact_mod_cast h3
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt_d, hr64, hr_sqd⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hj, ?_, ?_⟩
    · exact (show ((2 : ℝ) ^ r) ≤ (m : ℝ) by exact_mod_cast hr_lo).trans hm_le
    · have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hr_hi
      linarith
  have hdisj_B : (Rset : Set ℕ).PairwiseDisjoint Bshell := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (2 : ℝ) ^ (r₁ + 1) ≤ (2 : ℝ) ^ r₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt
      linarith
    · have hle : (2 : ℝ) ^ (r₂ + 1) ≤ (2 : ℝ) ^ r₁ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt
      linarith
  -- Split pairContrib over dyadic shells
  have hsum_shells : pairContrib ω X Y MX MY_lo ≤
      ∑ r ∈ Rset, pairContrib ω X Y MX (Bshell r) := by
    unfold pairContrib
    rw [Finset.sum_comm]
    have hsub_le : ∑ j ∈ MY_lo, ∑ i ∈ MX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) ≤
        ∑ j ∈ Rset.biUnion Bshell, ∑ i ∈ MX, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun j _ _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (le_min (by norm_num) (by positivity [hX_nn i, hY_nn j]))
    rw [Finset.sum_biUnion hdisj_B] at hsub_le
    refine hsub_le.trans_eq (Finset.sum_congr rfl fun r _ => Finset.sum_comm)
  -- Bound each shell r ∈ Rset using linear_max_unit_cube + (P3)
  have hper_r (r : ℕ) (hr : r ∈ Rset) :
      pairContrib ω X Y MX (Bshell r) ≤
        ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8 +
        K_PR * (2 + 2 * (2 : ℝ) ^ r * SX) * Real.log (k : ℝ) +
        K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r := by
    have hr' := (Finset.mem_filter.mp hr).2
    set u : ℝ := (2 : ℝ) ^ r
    have hu_pos : 0 < u := by positivity
    let z : Fin k → ℝ := fun i => if i ∈ MX then min 1 (2 * u * X i) else 0
    let w : Fin k → ℝ := fun i => ∑ j ∈ Bshell r, (edgeMult ω i j : ℝ)
    have h1 : pairContrib ω X Y MX (Bshell r) ≤ ∑ i : Fin k, z i * w i := by
      unfold pairContrib
      rw [← Finset.sum_subset (Finset.subset_univ MX)]
      · refine Finset.sum_le_sum fun i hi => ?_
        dsimp [z, w]; rw [if_pos hi, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hdY_lt : (d : ℝ) * Y j < 2 * u := by
          have := (Finset.mem_filter.mp hj).2.2
          rw [pow_succ'] at this; exact this
        have hmin_le : min 1 ((d : ℝ) * X i * Y j) ≤ min 1 (2 * u * X i) := by
          apply le_min (min_le_left _ _)
          exact (min_le_right _ _).trans (by nlinarith [hX_nn i])
        calc (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)
            ≤ (edgeMult ω i j : ℝ) * min 1 (2 * u * X i) :=
              mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
          _ = min 1 (2 * u * X i) * (edgeMult ω i j : ℝ) := mul_comm _ _
      · intro i _ hi; simp [z, hi]
    have hz_bd : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i => by
      dsimp [z]; split_ifs with hi
      · exact ⟨le_min (by norm_num) (by positivity [hX_nn i]), min_le_left _ _⟩
      · exact ⟨le_rfl, by norm_num⟩
    have hz_sum : ∑ i : Fin k, z i ≤ 2 * u * SX := by
      rw [← Finset.sum_subset (Finset.subset_univ MX)]
      · calc ∑ i ∈ MX, z i ≤ ∑ i ∈ MX, (2 * u * X i) :=
              Finset.sum_le_sum fun i hi => by dsimp [z]; rw [if_pos hi]; exact min_le_right _ _
          _ = 2 * u * SX := by rw [← Finset.mul_sum]
      · intro i _ hi; simp [z, hi]
    have hw_nn : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    obtain ⟨A0, A1, θ, hθ0, hθ1, hA0_card, hA1_card, hlin_bd⟩ :=
      linear_max_unit_cube w z (by positivity : 0 ≤ 2 * u * SX) hw_nn hz_bd hz_sum
    have hP3_set (A : Finset (Fin k)) (hA_le : A.card ≤ Nat.ceil (2 * u * SX)) :
        ∑ i ∈ A, w i ≤
          (u * ((Bshell r).card : ℝ)) / 8 +
          K_PR * (2 + 2 * u * SX) * Real.log (k : ℝ) +
          K_PR * (d : ℝ) ^ 2 / u := by
      have heq_ec : ∑ i ∈ A, w i = (edgeCount ω A (Bshell r) : ℝ) := by
        unfold edgeCount; push_cast; rfl
      rw [heq_ec]
      by_cases hAe : A = ∅
      · rw [hAe]; simp only [edgeCount, Finset.sum_empty, Nat.cast_zero]; positivity
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
        have hA_ub : (A.card : ℝ) ≤ (Nat.ceil (2 * u * Real.sqrt (k : ℝ)) : ℝ) := by
          have h1 : Nat.ceil (2 * u * SX) ≤ Nat.ceil (2 * u * Real.sqrt (k : ℝ)) :=
            Nat.ceil_mono (mul_le_mul_of_nonneg_left hSX_le (by positivity))
          exact_mod_cast hA_le.trans h1
        have hP3 := hPR.2.2.2 r hr'.1 hr'.2 A (Bshell r) hAne hA_ub
        have hA_real : (A.card : ℝ) ≤ 2 * u * SX + 1 := by
          have h1 : (A.card : ℝ) ≤ (Nat.ceil (2 * u * SX) : ℝ) := by exact_mod_cast hA_le
          have h2 : (Nat.ceil (2 * u * SX) : ℝ) < 2 * u * SX + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          linarith
        have hlog_le : K_PR * (1 + (A.card : ℝ)) * Real.log (k : ℝ) ≤
            K_PR * (2 + 2 * u * SX) * Real.log (k : ℝ) := by
          have h1 : 1 + (A.card : ℝ) ≤ 2 + 2 * u * SX := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hK
          exact mul_le_mul_of_nonneg_right h2 hlogk
        linarith
    have h0 := hP3_set A0 (hA0_card.trans (Nat.floor_le_ceil _))
    have h1' := hP3_set A1 hA1_card
    have hcomb : (1 - θ) * (∑ i ∈ A0, w i) + θ * (∑ i ∈ A1, w i) ≤
        (u * ((Bshell r).card : ℝ)) / 8 +
        K_PR * (2 + 2 * u * SX) * Real.log (k : ℝ) +
        K_PR * (d : ℝ) ^ 2 / u := by
      have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hθ1)
      have hb := mul_le_mul_of_nonneg_left h1' hθ0
      linarith
    exact h1.trans (hlin_bd.trans hcomb)
  -- Sum hper_r over r ∈ Rset!
  have hsum_all : ∑ r ∈ Rset, pairContrib ω X Y MX (Bshell r) ≤
      (∑ r ∈ Rset, ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8) +
      (2 * K_PR * Real.log (k : ℝ)) * (Rset.card : ℝ) +
      (2 * K_PR * Real.log (k : ℝ) * SX) * (∑ r ∈ Rset, (2 : ℝ) ^ r) +
      (K_PR * (d : ℝ) ^ 2) * (∑ r ∈ Rset, ((2 : ℝ) ^ r)⁻¹) := by
    have h1 : ∑ r ∈ Rset, pairContrib ω X Y MX (Bshell r) ≤
        ∑ r ∈ Rset, (((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8 +
          (2 * K_PR * Real.log (k : ℝ)) +
          (2 * K_PR * Real.log (k : ℝ) * SX) * (2 : ℝ) ^ r +
          (K_PR * (d : ℝ) ^ 2) * ((2 : ℝ) ^ r)⁻¹) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hpr := hper_r r hr
      have hdiv : K_PR * (d : ℝ) ^ 2 / (2 : ℝ) ^ r = (K_PR * (d : ℝ) ^ 2) * ((2 : ℝ) ^ r)⁻¹ :=
        div_eq_mul_inv _ _
      linarith [hpr, hdiv]
    refine h1.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Bound the 4 geometric/shell sums
  have ht1 : ∑ r ∈ Rset, ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8 ≤
      ((d : ℝ) / 8) * (∑ j ∈ MY_lo, Y j) := by
    have hper (r : ℕ) : ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8 ≤
        ∑ j ∈ Bshell r, ((d : ℝ) / 8) * Y j := by
      calc ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8
          = ∑ _j ∈ Bshell r, ((2 : ℝ) ^ r / 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ Bshell r, ((d : ℝ) / 8) * Y j :=
            Finset.sum_le_sum fun j hj => by linarith [(Finset.mem_filter.mp hj).2.1]
    calc ∑ r ∈ Rset, ((2 : ℝ) ^ r * ((Bshell r).card : ℝ)) / 8
        ≤ ∑ r ∈ Rset, ∑ j ∈ Bshell r, ((d : ℝ) / 8) * Y j := Finset.sum_le_sum fun r _ => hper r
      _ = ∑ j ∈ Rset.biUnion Bshell, ((d : ℝ) / 8) * Y j := (Finset.sum_biUnion hdisj_B).symm
      _ ≤ ∑ j ∈ MY_lo, ((d : ℝ) / 8) * Y j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => mul_nonneg (by positivity) (hY_nn j)
          intro j hj
          obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.mp hj
          exact (Finset.mem_filter.mp hjr).1
      _ = ((d : ℝ) / 8) * (∑ j ∈ MY_lo, Y j) := by rw [← Finset.mul_sum]
  -- Let Rmax = Nat.log 2 ⌊√d⌋; then every r ∈ Rset has 6 ≤ r ≤ Rmax
  set Rmax : ℕ := Nat.log 2 (Nat.floor (Real.sqrt (d : ℝ)))
  have hR_sub : ∀ r ∈ Rset, 6 ≤ r ∧ r ≤ Rmax := fun r hr => by
    have hr' := (Finset.mem_filter.mp hr).2
    have h6 : 6 ≤ r := by
      have h64 : 2 ^ 6 ≤ 2 ^ r := by
        have : (2 ^ 6 : ℝ) ≤ (2 : ℝ) ^ r := by norm_num; exact hr'.1
        exact_mod_cast this
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h64
    have hle : r ≤ Rmax := by
      have h2r : 2 ^ r ≤ Nat.floor (Real.sqrt (d : ℝ)) := Nat.le_floor (by exact_mod_cast hr'.2)
      exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2r
    exact ⟨h6, hle⟩
  have h2Rmax : (2 : ℝ) ^ Rmax ≤ Real.sqrt (d : ℝ) := by
    have hfl_pos : 0 < Nat.floor (Real.sqrt (d : ℝ)) := by
      have : 64 ≤ Nat.floor (Real.sqrt (d : ℝ)) := Nat.le_floor hsqd_64
      omega
    have h1 : 2 ^ Rmax ≤ Nat.floor (Real.sqrt (d : ℝ)) := Nat.pow_log_le_self 2 hfl_pos.ne'
    exact (show ((2 : ℝ) ^ Rmax) ≤ (Nat.floor (Real.sqrt (d : ℝ)) : ℝ) by exact_mod_cast h1).trans
      (Nat.floor_le hsqd_pos.le)
  have ht3 : ∑ r ∈ Rset, (2 : ℝ) ^ r ≤ 2 * Real.sqrt (d : ℝ) := by
    have hsub : Rset ⊆ Finset.range (Rmax + 1) := fun r hr =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hR_sub r hr).2)
    calc ∑ r ∈ Rset, (2 : ℝ) ^ r
        ≤ ∑ r ∈ Finset.range (Rmax + 1), (2 : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (2 : ℝ) ^ (Rmax + 1) - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (Rmax + 1); linarith
      _ ≤ 2 * Real.sqrt (d : ℝ) := by rw [pow_succ]; linarith
  have ht2 : (Rset.card : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h1 : (Rset.card : ℝ) * 64 ≤ ∑ r ∈ Rset, (2 : ℝ) ^ r := by
      calc (Rset.card : ℝ) * 64 = ∑ _r ∈ Rset, (64 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ Rset, (2 : ℝ) ^ r := Finset.sum_le_sum fun r hr => (Finset.mem_filter.mp hr).2.1
    linarith [ht3]
  have ht4 : ∑ r ∈ Rset, ((2 : ℝ) ^ r)⁻¹ ≤ 1 / 32 := by
    have hsub : Rset ⊆ Finset.Ico 6 (Rmax + 1) := fun r hr =>
      Finset.mem_Ico.mpr ⟨(hR_sub r hr).1, Nat.lt_succ_of_le (hR_sub r hr).2⟩
    have hgeo : ∀ m : ℕ, ∑ r ∈ Finset.Ico 6 (6 + m), ((2 : ℝ) ^ r)⁻¹ ≤ 1 / 32 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        -- Actually just prove ∑_{i=0}^{m-1} (1/2)^i ≤ 2 directly!
        have hrew : ∑ r ∈ Finset.Ico 6 (6 + (m + 1)), ((2 : ℝ) ^ r)⁻¹ =
            (1 / 64 : ℝ) * ∑ i ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ i) := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add, mul_inv, ← inv_pow, ← inv_pow, ← one_div]
          norm_num
        rw [hrew]
        have hgs := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (m + 1)
        have hle2 : ∑ i ∈ Finset.range (m + 1), ((1 / 2 : ℝ) ^ i) ≤ 2 := by
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
          have hrew2 : ((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
          linarith [hgs, hrew2]
        linarith
    by_cases h6 : 6 ≤ Rmax + 1
    · have heq : Rmax + 1 = 6 + (Rmax + 1 - 6) := by omega
      calc ∑ r ∈ Rset, ((2 : ℝ) ^ r)⁻¹
          ≤ ∑ r ∈ Finset.Ico 6 (Rmax + 1), ((2 : ℝ) ^ r)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ r ∈ Finset.Ico 6 (6 + (Rmax + 1 - 6)), ((2 : ℝ) ^ r)⁻¹ := by rw [← heq]
        _ ≤ 1 / 32 := hgeo (Rmax + 1 - 6)
    · have hRe : Rset = ∅ := by
        ext r; simp only [Finset.notMem_empty, iff_false]
        intro hr; have := hR_sub r hr; omega
      rw [hRe, Finset.sum_empty]; norm_num
  -- Combine all 4 terms!
  have hterm2_bd : (2 * K_PR * Real.log (k : ℝ)) * (Rset.card : ℝ) ≤ (d : ℝ) / 20 := by
    have h1 : (2 * K_PR * Real.log (k : ℝ)) * (Rset.card : ℝ) ≤
        (2 * K_PR * Real.log (k : ℝ)) * Real.sqrt (d : ℝ) :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    have h2 : (2 * K_PR * Real.log (k : ℝ)) * Real.sqrt (d : ℝ) ≤
        (Real.sqrt (d : ℝ) / 20) * Real.sqrt (d : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hsqd_pos.le
    have h3 : (Real.sqrt (d : ℝ) / 20) * Real.sqrt (d : ℝ) = (d : ℝ) / 20 := by
      have := Real.mul_self_sqrt hd_pos.le; linarith
    linarith
  have hterm3_bd : (2 * K_PR * Real.log (k : ℝ) * SX) * (∑ r ∈ Rset, (2 : ℝ) ^ r) ≤
      4 * K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * SX := by
    have := mul_le_mul_of_nonneg_left ht3 (by positivity : 0 ≤ 2 * K_PR * Real.log (k : ℝ) * SX)
    linarith
  have hterm4_bd : (K_PR * (d : ℝ) ^ 2) * (∑ r ∈ Rset, ((2 : ℝ) ^ r)⁻¹) ≤
      (1 / 32 : ℝ) * K_PR * (d : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left ht4 (by positivity : 0 ≤ K_PR * (d : ℝ) ^ 2)
    linarith
  have hd_le_Kd2 : (d : ℝ) / 20 + (1 / 32 : ℝ) * K_PR * (d : ℝ) ^ 2 ≤ K_PR * (d : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ K_PR := by dsimp [K_PR]; norm_num
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith [show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]
  linarith

/-- Item 5: `M_X × M_Y` bounded by `(d/4) S_X + (d/4) S_Y + 3 K_PR d²`. -/
private lemma charge_MM {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1024 ≤ d)
    (hsqd_64 : (64 : ℝ) ≤ Real.sqrt (d : ℝ))
    (hsqd_log : 40 * K_PR * Real.log (k : ℝ) ≤ Real.sqrt (d : ℝ))
    (ω : Fin d → Equiv.Perm (Fin k))
    (hPR : IsPseudorandom K_PR ω) (hPRT : IsPseudorandom K_PR (transposeMatch ω))
    (X Y : Fin k → ℝ) (hX_nn : ∀ i, 0 ≤ X i) (hY_nn : ∀ j, 0 ≤ Y j)
    (hX_sum : ∑ i, X i = Real.sqrt (k : ℝ)) (hY_sum : ∑ j, Y j = Real.sqrt (k : ℝ)) :
    let MX := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / 16
    let MY := Finset.univ.filter fun j : Fin k => 64 / (d : ℝ) < Y j ∧ Y j ≤ 1 / 16
    pairContrib ω X Y MX MY ≤
      ((d : ℝ) / 4) * (∑ i ∈ MX, X i) + ((d : ℝ) / 4) * (∑ j ∈ MY, Y j) + 3 * K_PR * (d : ℝ) ^ 2 := by
  classical
  intro MX MY
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  set SX : ℝ := ∑ i ∈ MX, X i
  set SY : ℝ := ∑ j ∈ MY, Y j
  have hSX_nn : 0 ≤ SX := Finset.sum_nonneg fun i _ => hX_nn i
  have hSY_nn : 0 ≤ SY := Finset.sum_nonneg fun j _ => hY_nn j
  have hSX_le : SX ≤ Real.sqrt (k : ℝ) := (Finset.sum_le_univ_sum_of_nonneg hX_nn).trans_eq hX_sum
  have hSY_le : SY ≤ Real.sqrt (k : ℝ) := (Finset.sum_le_univ_sum_of_nonneg hY_nn).trans_eq hY_sum
  let MX_hi := MX.filter fun i => 1 / Real.sqrt (d : ℝ) < X i
  let MX_lo := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / Real.sqrt (d : ℝ)
  let MY_hi := MY.filter fun j => 1 / Real.sqrt (d : ℝ) < Y j
  let MY_lo := Finset.univ.filter fun j : Fin k => 64 / (d : ℝ) < Y j ∧ Y j ≤ 1 / Real.sqrt (d : ℝ)
  have hlo_sub_X : MX_lo ⊆ MX := fun i hi => by
    have h := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans ?_⟩
    rw [div_le_div_iff₀ hsqd_pos (by norm_num)]; linarith
  have hlo_sub_Y : MY_lo ⊆ MY := fun j hj => by
    have h := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans ?_⟩
    rw [div_le_div_iff₀ hsqd_pos (by norm_num)]; linarith
  have hsplit_MM : pairContrib ω X Y MX MY ≤
      pairContrib ω X Y MX_hi MY_hi + pairContrib ω X Y MX MY_lo + pairContrib ω X Y MX_lo MY := by
    have hMY_part : MY = MY_hi ∪ MY_lo := by
      ext j; simp only [Finset.mem_union, MY_hi, MY_lo, MY, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hgt : 1 / Real.sqrt (d : ℝ) < Y j
        · exact Or.inl ⟨⟨h1, h2⟩, hgt⟩
        · push Not at hgt; exact Or.inr ⟨h1, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h1, h2⟩)
        · exact h
        · refine ⟨h1, h2.trans ?_⟩; rw [div_le_div_iff₀ hsqd_pos (by norm_num)]; linarith
    have hMX_part : MX = MX_hi ∪ MX_lo := by
      ext i; simp only [Finset.mem_union, MX_hi, MX_lo, MX, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hgt : 1 / Real.sqrt (d : ℝ) < X i
        · exact Or.inl ⟨⟨h1, h2⟩, hgt⟩
        · push Not at hgt; exact Or.inr ⟨h1, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h1, h2⟩)
        · exact h
        · refine ⟨h1, h2.trans ?_⟩; rw [div_le_div_iff₀ hsqd_pos (by norm_num)]; linarith
    have hdisj_Y : Disjoint MY_hi MY_lo := Finset.disjoint_left.mpr fun j h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.2]
    have hdisj_X : Disjoint MX_hi MX_lo := Finset.disjoint_left.mpr fun i h1 h2 => by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.2]
    have heq1 : pairContrib ω X Y MX MY = pairContrib ω X Y MX MY_hi + pairContrib ω X Y MX MY_lo := by
      unfold pairContrib; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_union hdisj_Y, ← hMY_part]
    have heq2 : pairContrib ω X Y MX MY_hi =
        pairContrib ω X Y MX_hi MY_hi + pairContrib ω X Y MX_lo MY_hi := by
      unfold pairContrib; rw [← Finset.sum_union hdisj_X, ← hMX_part]
    have hle3 : pairContrib ω X Y MX_lo MY_hi ≤ pairContrib ω X Y MX_lo MY := by
      unfold pairContrib
      refine Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (le_min (by norm_num) (by positivity [hX_nn i, hY_nn j]))
    linarith
  -- Subcase 5a: MX_hi × MY_hi via (P1)
  have h5a : pairContrib ω X Y MX_hi MY_hi ≤
      K_PR * (d : ℝ) ^ 2 + K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * (SX + SY) := by
    by_cases hne : MX_hi.Nonempty ∧ MY_hi.Nonempty
    · have hP1 := hPR.1 MX_hi MY_hi hne.1 hne.2
      have hXhi_card : (MX_hi.card : ℝ) ≤ Real.sqrt (d : ℝ) * SX := by
        have h1 : (MX_hi.card : ℝ) * (1 / Real.sqrt (d : ℝ)) ≤ ∑ i ∈ MX_hi, X i := by
          calc (MX_hi.card : ℝ) * (1 / Real.sqrt (d : ℝ)) = ∑ _i ∈ MX_hi, (1 / Real.sqrt (d : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ MX_hi, X i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
        have h2 : ∑ i ∈ MX_hi, X i ≤ SX :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hX_nn i
        have h3 : (MX_hi.card : ℝ) / Real.sqrt (d : ℝ) ≤ SX := by rw [div_eq_mul_one_div]; linarith
        rwa [div_le_iff₀ hsqd_pos, mul_comm] at h3
      have hYhi_card : (MY_hi.card : ℝ) ≤ Real.sqrt (d : ℝ) * SY := by
        have h1 : (MY_hi.card : ℝ) * (1 / Real.sqrt (d : ℝ)) ≤ ∑ j ∈ MY_hi, Y j := by
          calc (MY_hi.card : ℝ) * (1 / Real.sqrt (d : ℝ)) = ∑ _j ∈ MY_hi, (1 / Real.sqrt (d : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ MY_hi, Y j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
        have h2 : ∑ j ∈ MY_hi, Y j ≤ SY :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hY_nn j
        have h3 : (MY_hi.card : ℝ) / Real.sqrt (d : ℝ) ≤ SY := by rw [div_eq_mul_one_div]; linarith
        rwa [div_le_iff₀ hsqd_pos, mul_comm] at h3
      have hprod : (d : ℝ) * (MX_hi.card : ℝ) * (MY_hi.card : ℝ) / (k : ℝ) ≤ (d : ℝ) ^ 2 := by
        rw [div_le_iff₀ hkR]
        have h1 : (MX_hi.card : ℝ) * (MY_hi.card : ℝ) ≤ (Real.sqrt (d : ℝ) * SX) * (Real.sqrt (d : ℝ) * SY) :=
          mul_le_mul hXhi_card hYhi_card (Nat.cast_nonneg _) (by positivity)
        have h2 : (Real.sqrt (d : ℝ) * SX) * (Real.sqrt (d : ℝ) * SY) = (d : ℝ) * (SX * SY) := by
          calc (Real.sqrt (d : ℝ) * SX) * (Real.sqrt (d : ℝ) * SY)
              = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (SX * SY) := by ring
            _ = (d : ℝ) * (SX * SY) := by rw [Real.mul_self_sqrt hd_pos.le]
        have h3 : SX * SY ≤ (k : ℝ) := by
          calc SX * SY ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
                mul_le_mul hSX_le hSY_le hSY_nn (Real.sqrt_nonneg _)
            _ = (k : ℝ) := Real.mul_self_sqrt hkR.le
        have h4 : (d : ℝ) * ((MX_hi.card : ℝ) * (MY_hi.card : ℝ)) ≤ (d : ℝ) * ((d : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 hd_pos.le)) hd_pos.le
        linarith
      have hsum : ((MX_hi.card : ℝ) + (MY_hi.card : ℝ)) * Real.log (k : ℝ) ≤
          Real.sqrt (d : ℝ) * Real.log (k : ℝ) * (SX + SY) := by
        have := mul_le_mul_of_nonneg_right (add_le_add hXhi_card hYhi_card) hlogk
        linarith
      calc pairContrib ω X Y MX_hi MY_hi
          ≤ (edgeCount ω MX_hi MY_hi : ℝ) := pairContrib_le_edgeCount ω X Y MX_hi MY_hi
        _ ≤ K_PR * ((d : ℝ) * (MX_hi.card : ℝ) * (MY_hi.card : ℝ) / (k : ℝ) +
              ((MX_hi.card : ℝ) + (MY_hi.card : ℝ)) * Real.log (k : ℝ)) := hP1
        _ ≤ K_PR * ((d : ℝ) ^ 2 + Real.sqrt (d : ℝ) * Real.log (k : ℝ) * (SX + SY)) :=
            mul_le_mul_of_nonneg_left (add_le_add hprod hsum) hK
        _ = K_PR * (d : ℝ) ^ 2 + K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * (SX + SY) := by ring
    · have h0 : pairContrib ω X Y MX_hi MY_hi = 0 := by
        rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hne
        rcases hne with h1 | h1 <;> simp [pairContrib, h1]
      rw [h0]; positivity
  -- Subcase 5b: MX × MY_lo
  have h5b := charge_M_Mlo hk hd hsqd_64 hsqd_log ω hPR X Y hX_nn hY_nn hX_sum
  have hYlo_le : ∑ j ∈ MY_lo, Y j ≤ SY :=
    Finset.sum_le_sum_of_subset_of_nonneg hlo_sub_Y fun j _ _ => hY_nn j
  -- Subcase 5c: MX_lo × MY via transpose
  have h5c_raw := charge_M_Mlo hk hd hsqd_64 hsqd_log (transposeMatch ω) hPRT Y X hY_nn hX_nn hY_sum
  dsimp only at h5c_raw; rw [pairContrib_transpose] at h5c_raw
  have hXlo_le : ∑ i ∈ MX_lo, X i ≤ SX :=
    Finset.sum_le_sum_of_subset_of_nonneg hlo_sub_X fun i _ _ => hX_nn i
  -- Absorb 5 * K_PR * √d * log k ≤ d / 8 using 40 * K_PR * log k ≤ √d
  have habs : 5 * K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) ≤ (d : ℝ) / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hsqd_log hsqd_pos.le
    have h2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    linarith
  have hSX_abs : 5 * K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * SX ≤ ((d : ℝ) / 8) * SX :=
    mul_le_mul_of_nonneg_right habs hSX_nn
  have hSY_abs : 5 * K_PR * Real.sqrt (d : ℝ) * Real.log (k : ℝ) * SY ≤ ((d : ℝ) / 8) * SY :=
    mul_le_mul_of_nonneg_right habs hSY_nn
  nlinarith [hsplit_MM, h5a, h5b, h5c_raw, hYlo_le, hXlo_le, hSX_abs, hSY_abs]

/-- **Deterministic 9-Pair Charging Bound** (Appendix C, Part 2):
    For `k ≥ 10^10`, `d ≥ 1` with `√d ≥ max(64, 40 K_PR log k)`, and any `ω` such that both
    `ω` and `transposeMatch ω` satisfy `IsPseudorandom K_PR`, for ALL `a, b ∈ Δ_k`:
      `d * k * prodOverlap (matchingDist hk hd ω) a b ≤ d * √k + 400 * K_PR * d² + 320 * K_PR * √k * log k`. -/
theorem nine_pair_charging_bound {k d : ℕ} (hk : 10000000000 ≤ k) (hd : 1 ≤ d)
    (hsqd_64 : (64 : ℝ) ≤ Real.sqrt (d : ℝ))
    (hsqd_log : 40 * K_PR * Real.log (k : ℝ) ≤ Real.sqrt (d : ℝ))
    (ω : Fin d → Equiv.Perm (Fin k))
    (hPR : IsPseudorandom K_PR ω) (hPRT : IsPseudorandom K_PR (transposeMatch ω))
    (a b : ProbDist (Fin k)) :
    (d : ℝ) * ((k : ℝ) * prodOverlap (matchingDist (by omega) hd ω) a b) ≤
      (d : ℝ) * Real.sqrt (k : ℝ) + 400 * K_PR * (d : ℝ) ^ 2 +
        320 * K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
  classical
  have hk_pos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1024 : 1024 ≤ d := by
    have h1 : (4096 : ℝ) ≤ (d : ℝ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) hsqd_64 2
      rw [Real.sq_sqrt hd_pos.le] at this; linarith
    have : 4096 ≤ d := by exact_mod_cast h1
    omega
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hK : 0 ≤ K_PR := by dsimp [K_PR]; norm_num
  let X : Fin k → ℝ := fun i => Real.sqrt (k : ℝ) * a.pmf i
  let Y : Fin k → ℝ := fun j => Real.sqrt (k : ℝ) * b.pmf j
  have hX_nn : ∀ i, 0 ≤ X i := fun i => mul_nonneg (Real.sqrt_nonneg _) (a.nonneg i)
  have hY_nn : ∀ j, 0 ≤ Y j := fun j => mul_nonneg (Real.sqrt_nonneg _) (b.nonneg j)
  have hX_sum : ∑ i, X i = Real.sqrt (k : ℝ) := by
    dsimp [X]; rw [← Finset.mul_sum, a.sum_one, mul_one]
  have hY_sum : ∑ j, Y j = Real.sqrt (k : ℝ) := by
    dsimp [Y]; rw [← Finset.mul_sum, b.sum_one, mul_one]
  -- Reduce d * k * prodOverlap to pairContrib ω X Y univ univ
  have hred : (d : ℝ) * ((k : ℝ) * prodOverlap (matchingDist hk_pos hd ω) a b) ≤
      pairContrib ω X Y Finset.univ Finset.univ := by
    unfold prodOverlap pairContrib
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hkd : (0 : ℝ) < (k : ℝ) * (d : ℝ) := mul_pos hkR hd_pos
    have hprod_eq : (d : ℝ) * ((k : ℝ) * ((a.prod b).pmf (i, j))) = (d : ℝ) * X i * Y j := by
      show (d : ℝ) * ((k : ℝ) * (a.pmf i * b.pmf j)) =
        (d : ℝ) * (Real.sqrt (k : ℝ) * a.pmf i) * (Real.sqrt (k : ℝ) * b.pmf j)
      calc (d : ℝ) * ((k : ℝ) * (a.pmf i * b.pmf j))
          = (d : ℝ) * ((Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (a.pmf i * b.pmf j)) := by
            rw [Real.mul_self_sqrt hkR.le]
        _ = (d : ℝ) * (Real.sqrt (k : ℝ) * a.pmf i) * (Real.sqrt (k : ℝ) * b.pmf j) := by ring
    have hmul_min : (d : ℝ) * ((k : ℝ) * min ((matchingDist hk_pos hd ω).pmf (i, j)) ((a.prod b).pmf (i, j))) =
        min (edgeMult ω i j : ℝ) ((d : ℝ) * X i * Y j) := by
      rw [mul_min_of_nonneg _ _ hkR.le, mul_min_of_nonneg _ _ hd_pos.le, hprod_eq]
      congr 1
      show (d : ℝ) * ((k : ℝ) * ((edgeMult ω i j : ℝ) / ((k : ℝ) * (d : ℝ)))) = (edgeMult ω i j : ℝ)
      field_simp [hkR.ne', hd_pos.ne']
    rw [hmul_min]
    by_cases hm0 : edgeMult ω i j = 0
    · simp [hm0]
    · have hm1 : (1 : ℝ) ≤ (edgeMult ω i j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      refine min_le_min (by linarith) ?_
      have hnn : 0 ≤ (d : ℝ) * X i * Y j := by positivity [hX_nn i, hY_nn j]
      nlinarith
  -- Partition Finset.univ × Finset.univ into the 9 pairs of {H, M, T} × {H, M, T}
  let HX := Finset.univ.filter fun i : Fin k => (1 / 16 : ℝ) < X i
  let MX := Finset.univ.filter fun i : Fin k => 64 / (d : ℝ) < X i ∧ X i ≤ 1 / 16
  let TX := Finset.univ.filter fun i : Fin k => X i ≤ 64 / (d : ℝ)
  let HY := Finset.univ.filter fun j : Fin k => (1 / 16 : ℝ) < Y j
  let MY := Finset.univ.filter fun j : Fin k => 64 / (d : ℝ) < Y j ∧ Y j ≤ 1 / 16
  let TY := Finset.univ.filter fun j : Fin k => Y j ≤ 64 / (d : ℝ)
  have hdisj_MT_Y : Disjoint MY TY := Finset.disjoint_left.mpr fun j h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2]
  have hdisj_MT_X : Disjoint MX TX := Finset.disjoint_left.mpr fun i h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2]
  have h9 : pairContrib ω X Y Finset.univ Finset.univ =
      pairContrib ω X Y HX HY +
      pairContrib ω X Y HX (MY ∪ TY) +
      pairContrib ω X Y (MX ∪ TX) HY +
      pairContrib ω X Y TX TY +
      pairContrib ω X Y MX TY +
      pairContrib ω X Y TX MY +
      pairContrib ω X Y MX MY := by
    have hrow (A : Finset (Fin k)) :
        pairContrib ω X Y A Finset.univ =
          pairContrib ω X Y A HY + pairContrib ω X Y A MY + pairContrib ω X Y A TY := by
      unfold pairContrib
      have h1 : ∀ i ∈ A, ∑ j : Fin k, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j) =
          (∑ j ∈ HY, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)) +
          (∑ j ∈ MY, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)) +
          (∑ j ∈ TY, (edgeMult ω i j : ℝ) * min 1 ((d : ℝ) * X i * Y j)) := fun i _ =>
        sum_partition_HMT hd1024 Y _
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcol : pairContrib ω X Y Finset.univ Finset.univ =
        pairContrib ω X Y HX Finset.univ + pairContrib ω X Y MX Finset.univ +
        pairContrib ω X Y TX Finset.univ := by
      unfold pairContrib
      exact sum_partition_HMT hd1024 X _
    have hU1 : pairContrib ω X Y HX (MY ∪ TY) = pairContrib ω X Y HX MY + pairContrib ω X Y HX TY := by
      unfold pairContrib; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_union hdisj_MT_Y
    have hU2 : pairContrib ω X Y (MX ∪ TX) HY = pairContrib ω X Y MX HY + pairContrib ω X Y TX HY := by
      unfold pairContrib; exact Finset.sum_union hdisj_MT_X
    rw [hcol, hrow HX, hrow MX, hrow TX, hU1, hU2]; ring
  -- Apply Items 1–5 (and transposes)
  have h1 := charge_HH hk hd ω hPR X Y hX_nn hY_nn hX_sum hY_sum
  have h2a := charge_H_MT hk hd1024 ω hPR X Y hX_nn hY_nn hX_sum
  have h2b := charge_H_MT hk hd1024 (transposeMatch ω) hPRT Y X hY_nn hX_nn hY_sum
  dsimp only at h2b; rw [pairContrib_transpose] at h2b
  have h3 := charge_TT hk hd ω hPR X Y hX_nn hY_nn hX_sum hY_sum
  have h4a := charge_MT hk hd1024 ω hPR X Y hX_nn hY_nn hX_sum
  have h4b := charge_MT hk hd1024 (transposeMatch ω) hPRT Y X hY_nn hX_nn hY_sum
  dsimp only at h4b; rw [pairContrib_transpose] at h4b
  have h5 := charge_MM hk hd1024 hsqd_64 hsqd_log ω hPR hPRT X Y hX_nn hY_nn hX_sum hY_sum
  -- Combine budgets on X and Y
  have hTY_sum : (∑ j ∈ TY ∩ neighborhood ω HX, ((d : ℝ) / 2) * Y j) +
      (∑ j ∈ TY \ neighborhood ω HX, ((d : ℝ) / 2) * Y j) = ∑ j ∈ TY, ((d : ℝ) / 2) * Y j := by
    have hdisj : Disjoint (TY ∩ neighborhood ω HX) (TY \ neighborhood ω HX) :=
      Finset.disjoint_left.mpr fun j h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (TY ∩ neighborhood ω HX) ∪ (TY \ neighborhood ω HX) = TY := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hTX_sum : (∑ i ∈ TX ∩ neighborhood (transposeMatch ω) HY, ((d : ℝ) / 2) * X i) +
      (∑ i ∈ TX \ neighborhood (transposeMatch ω) HY, ((d : ℝ) / 2) * X i) =
      ∑ i ∈ TX, ((d : ℝ) / 2) * X i := by
    have hdisj : Disjoint (TX ∩ neighborhood (transposeMatch ω) HY) (TX \ neighborhood (transposeMatch ω) HY) :=
      Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : (TX ∩ neighborhood (transposeMatch ω) HY) ∪ (TX \ neighborhood (transposeMatch ω) HY) = TX := by
      ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hMX_sum : (∑ i ∈ MX, ((d : ℝ) / 4) * X i) + ((d : ℝ) / 4) * (∑ i ∈ MX, X i) =
      ∑ i ∈ MX, ((d : ℝ) / 2) * X i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMY_sum : (∑ j ∈ MY, ((d : ℝ) / 4) * Y j) + ((d : ℝ) / 4) * (∑ j ∈ MY, Y j) =
      ∑ j ∈ MY, ((d : ℝ) / 2) * Y j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hX_tot : (∑ i ∈ HX, ((d : ℝ) / 2) * X i) + (∑ i ∈ MX, ((d : ℝ) / 2) * X i) +
      (∑ i ∈ TX, ((d : ℝ) / 2) * X i) = ((d : ℝ) / 2) * Real.sqrt (k : ℝ) := by
    rw [← sum_partition_HMT hd1024 X, ← Finset.mul_sum, hX_sum]
  have hY_tot : (∑ j ∈ HY, ((d : ℝ) / 2) * Y j) + (∑ j ∈ MY, ((d : ℝ) / 2) * Y j) +
      (∑ j ∈ TY, ((d : ℝ) / 2) * Y j) = ((d : ℝ) / 2) * Real.sqrt (k : ℝ) := by
    rw [← sum_partition_HMT hd1024 Y, ← Finset.mul_sum, hY_sum]
  have hex_nn1 : 0 ≤ K_PR * (d : ℝ) ^ 2 := by positivity
  have hex_nn2 : 0 ≤ K_PR * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by positivity
  linarith [hred, h9, h1, h2a, h2b, h3, h4a, h4b, h5, hTY_sum, hTX_sum, hMX_sum, hMY_sum, hX_tot, hY_tot]

set_option maxHeartbeats 800000 in
/-- **Lemma 7 (Pseudorandom `d`-Matching Overlap Bound)**:
    There exist universal constants `K₂ ≥ 10^10`, `c₁ > 0`, and `C > 0` such that for every `k ≥ K₂`
    and every `α` with `h(k) ≤ F ≤ 100 √k` and `g ≥ C √(√k log k)`, setting `d := ⌊c₁ g⌋`,
    we have `1 ≤ d` and there exists a `d`-matching `ω : Fin d → Equiv.Perm (Fin k)` whose uniform
    edge distribution `P_G := matchingDist hk hd ω` has uniform marginals `p = q = u_k` and satisfies
      `scaledOverlap P_G ≤ F`  (hence `AlternativeK k α P_G`)  and  `frobeniusSqK P_G ≤ 4 / (k * d)`. -/
theorem pseudorandom_d_matching :
    ∃ (K₂ : ℕ) (c₁ C : ℝ) (_hK2 : 10000000000 ≤ K₂), 0 < c₁ ∧ 0 < C ∧
      ∀ {k : ℕ} {α : ℝ} (hk : K₂ ≤ k),
        hParam k ≤ FParam k α → FParam k α ≤ 100 * Real.sqrt (k : ℝ) →
        C * Real.sqrt (Real.sqrt (k : ℝ) * Real.log (k : ℝ)) ≤ gParam k α →
        let d := Nat.floor (c₁ * gParam k α)
        ∃ (hd : 1 ≤ d) (ω : Fin d → Equiv.Perm (Fin k)),
          (∀ i : Fin k, (matchingDist (by omega) hd ω).fst.pmf i = 1 / (k : ℝ)) ∧
          (∀ j : Fin k, (matchingDist (by omega) hd ω).snd.pmf j = 1 / (k : ℝ)) ∧
          scaledOverlap (matchingDist (by omega) hd ω) ≤ FParam k α ∧
          AlternativeK k α (matchingDist (by omega) hd ω) ∧
          frobeniusSqK (matchingDist (by omega) hd ω) ≤ 4 / ((k : ℝ) * (d : ℝ)) := by
  refine ⟨10 ^ 243, 1 / (10 ^ 9 : ℝ), (10 ^ 9 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  intro k α hk _hF_lo hF_hi hg_lo
  set c₁ : ℝ := 1 / (10 ^ 9 : ℝ)
  set C : ℝ := (10 ^ 9 : ℝ)
  set F : ℝ := FParam k α
  set g : ℝ := gParam k α
  set s : ℝ := Real.sqrt (k : ℝ)
  set d : ℕ := Nat.floor (c₁ * g)
  have hk10 : 10000000000 ≤ k := le_trans (by norm_num : 10000000000 ≤ 10 ^ 243) hk
  have hk_pos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hkR
  have hc1_pos : 0 < c₁ := by norm_num [c₁]
  have hC_pos : 0 < C := by norm_num [C]
  have hlogk_ge20 : (20 : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 : Real.exp 20 ≤ (k : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have he20 : Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      have h320 : (3 : ℝ) ^ 20 ≤ (k : ℝ) := by exact_mod_cast (show 3 ^ 20 ≤ k by omega)
      calc Real.exp 20 = (Real.exp 1) ^ 20 := he20
        _ ≤ (3 : ℝ) ^ 20 := pow_le_pow_left₀ (by positivity) he1 20
        _ ≤ (k : ℝ) := h320
    exact (Real.le_log_iff_exp_le hkR).mpr h1
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  -- Elementary growth bound via r = √(√(√k)): r^4 = s, r^8 = k, log k = 8 log r ≤ 8 r, r ≥ 2 * 10^30
  set r2 : ℝ := Real.sqrt s
  set r : ℝ := Real.sqrt r2
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr hs_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr2_sq : r2 ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  have hr4 : r ^ 4 = s := by nlinarith [hr_sq, hr2_sq]
  have hr8 : r ^ 8 = (k : ℝ) := by
    have hs_sq : s ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
    nlinarith [hr4, hs_sq]
  have hr_ge : (2 * 10 ^ 30 : ℝ) ≤ r := by
    have h1 : (2 * 10 ^ 30 : ℝ) ^ 8 ≤ (k : ℝ) := by
      have hnat : (2 * 10 ^ 30 : ℕ) ^ 8 ≤ 10 ^ 243 := by norm_num
      exact_mod_cast hnat.trans hk
    have h2 : (2 * 10 ^ 30 : ℝ) ^ 8 ≤ r ^ 8 := by linarith [hr8]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hr_pos.le (by norm_num : 8 ≠ 0)
    linarith
  have hlogk_le_8r : Real.log (k : ℝ) ≤ 8 * r := by
    have h1 : Real.log (k : ℝ) = 8 * Real.log r := by
      rw [← hr8, Real.log_pow]; ring
    have h2 : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    linarith
  have hs_ge_log3 : (2 * 10 ^ 27 : ℝ) * (Real.log (k : ℝ)) ^ 3 ≤ s := by
    have h1 : (Real.log (k : ℝ)) ^ 3 ≤ 512 * r ^ 3 := by
      have := pow_le_pow_left₀ hlogk_pos.le hlogk_le_8r 3
      linarith [show (8 * r) ^ 3 = 512 * r ^ 3 by ring]
    have h2 : (2 * 10 ^ 27 : ℝ) * (512 * r ^ 3) ≤ r ^ 4 := by
      have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
      have : (2 * 10 ^ 27 : ℝ) * 512 ≤ r := by linarith [hr_ge]
      nlinarith [show r ^ 4 = r * r ^ 3 by ring]
    nlinarith [hr4]
  have hsq_slog_ge : (4 * 10 ^ 13 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ Real.sqrt (s * Real.log (k : ℝ)) := by
    have h1 : ((4 * 10 ^ 13 : ℝ) * (Real.log (k : ℝ)) ^ 2) ^ 2 ≤ s * Real.log (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hs_ge_log3 hlogk_pos.le
      nlinarith [show ((4 * 10 ^ 13 : ℝ) * (Real.log (k : ℝ)) ^ 2) ^ 2 =
        1.6 * 10 ^ 27 * ((Real.log (k : ℝ)) ^ 3 * Real.log (k : ℝ)) by ring]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  -- Notice c₁ * C = 1, so c₁ * g ≥ √(s * log k) ≥ 4 * 10^13 * (log k)^2 ≥ 10^16
  have hc1g_ge : Real.sqrt (s * Real.log (k : ℝ)) ≤ c₁ * g := by
    have h1 := mul_le_mul_of_nonneg_left hg_lo hc1_pos.le
    have h2 : c₁ * (C * Real.sqrt (s * Real.log (k : ℝ))) = Real.sqrt (s * Real.log (k : ℝ)) := by
      dsimp only [c₁, C]; ring
    linarith
  have hc1g_big : (4 * 10 ^ 13 : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤ c₁ * g :=
    hsq_slog_ge.trans hc1g_ge
  have hc1g_ge2 : (2 : ℝ) ≤ c₁ * g := by nlinarith [hlogk_ge20]
  have hd : 1 ≤ d := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ c₁ * g by push_cast; linarith [hc1g_ge2])
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_le_c1g : (d : ℝ) ≤ c₁ * g := Nat.floor_le (by linarith [hc1g_ge2])
  have hd_ge_half : (c₁ * g) / 2 ≤ (d : ℝ) := by
    have hlt : c₁ * g < (d : ℝ) + 1 := Nat.lt_floor_add_one (c₁ * g)
    have hx := hc1g_ge2
    generalize c₁ * g = x at hx hlt ⊢
    linarith
  -- Check d ≤ √k / (9600 * e)
  have hg_le_100s : g ≤ 100 * s := by
    have hg_eq : g = 1 + max (F - s) 0 := rfl
    have h1 : max (F - s) 0 ≤ 99 * s := max_le (by linarith [hF_hi]) (by positivity)
    have hs1 : (1 : ℝ) ≤ s := by
      have : (1 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [Real.sq_sqrt hkR.le, hs_pos]
    linarith
  have hd_ub : (d : ℝ) ≤ s / (9600 * Real.exp 1) := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h1 : c₁ * g ≤ 100 * c₁ * s := by
      have := mul_le_mul_of_nonneg_left hg_le_100s hc1_pos.le; linarith
    have h2 : 100 * c₁ * s ≤ s / (9600 * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      have hconst : 100 * c₁ * (9600 * Real.exp 1) ≤ 1 := by
        have : 100 * c₁ * (9600 * 3) ≤ 1 := by norm_num [c₁]
        nlinarith [hc1_pos, he3]
      nlinarith [hs_pos]
    exact hd_le_c1g.trans (h1.trans h2)
  -- Check √d ≥ 40 * K_PR * log k and √d ≥ 64
  have hsqd_log : 40 * K_PR * Real.log (k : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h1 : (40 * K_PR * Real.log (k : ℝ)) ^ 2 ≤ (d : ℝ) := by
      have hK : K_PR = 100000 := rfl
      rw [hK]; nlinarith [hd_ge_half, hc1g_big]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by dsimp [K_PR]; positivity)] at h2
  have hsqd_64 : (64 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have : (64 : ℝ) ≤ 40 * K_PR * Real.log (k : ℝ) := by dsimp [K_PR]; nlinarith [hlogk_ge20]
    linarith
  -- Invoke Part 1 (exists_pseudorandom_d_matching)
  obtain ⟨ω, hPR, hPRT, hfrob_nat⟩ := exists_pseudorandom_d_matching hk10 hd hd_ub
  -- Helper: pointwise overlap bound for all a, b
  have hg2 : (2 : ℝ) ≤ g := by
    have h1 : c₁ * g = g / (10 ^ 9 : ℝ) := by dsimp only [c₁]; ring
    have h2 : (2 : ℝ) ≤ g / (10 ^ 9 : ℝ) := hc1g_ge2.trans_eq h1
    linarith only [h2]
  have hF_eq : s + g - 1 = F := by
    have hg_eq : g = 1 + max (F - s) 0 := rfl
    have hpos : 0 < F - s := by
      by_contra hle; push Not at hle
      rw [max_eq_right hle] at hg_eq; linarith only [hg_eq, hg2]
    rw [max_eq_left hpos.le] at hg_eq; linarith only [hg_eq]
  have hov_all (a b : ProbDist (Fin k)) :
      (k : ℝ) * prodOverlap (matchingDist hk_pos hd ω) a b ≤ F := by
    have h9 := nine_pair_charging_bound hk10 hd hsqd_64 hsqd_log ω hPR hPRT a b
    have hterm1 : 400 * K_PR * (d : ℝ) ≤ g / 4 := by
      have h1 : 400 * K_PR * c₁ = 4 / 100 := by norm_num [K_PR, c₁]
      have h2 := mul_le_mul_of_nonneg_left hd_le_c1g (by dsimp [K_PR]; norm_num : (0 : ℝ) ≤ 400 * K_PR)
      have h3 : 400 * K_PR * (c₁ * g) = (4 / 100 : ℝ) * g := by rw [← mul_assoc, h1]
      have h4 : 400 * K_PR * (d : ℝ) ≤ (4 / 100 : ℝ) * g := h2.trans_eq h3
      linarith only [h4, hg2]
    have hterm2 : 320 * K_PR * s * Real.log (k : ℝ) ≤ (d : ℝ) * (g / 4) := by
      have hg_sq : C ^ 2 * (s * Real.log (k : ℝ)) ≤ g ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hg_lo 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1; exact h1
      have hdg : (c₁ / 2) * g ^ 2 ≤ (d : ℝ) * g := by
        have h1 := mul_le_mul_of_nonneg_right hd_ge_half (by linarith : 0 ≤ g)
        linarith [show (c₁ * g) / 2 * g = (c₁ / 2) * g ^ 2 by ring]
      have hconst : 320 * K_PR ≤ (c₁ / 8) * C ^ 2 := by norm_num [K_PR, c₁, C]
      have h1 := mul_le_mul_of_nonneg_right hconst (mul_nonneg hs_pos.le hlogk_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ c₁ / 8)
      linarith [show (c₁ / 8) * (C ^ 2 * (s * Real.log (k : ℝ))) =
        ((c₁ / 8) * C ^ 2) * (s * Real.log (k : ℝ)) by ring,
        show (c₁ / 8) * g ^ 2 = (1 / 4 : ℝ) * ((c₁ / 2) * g ^ 2) by ring]
    have hterm1_d : 400 * K_PR * (d : ℝ) ^ 2 ≤ (d : ℝ) * (g / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hterm1 hd_pos.le
      linarith [show (d : ℝ) * (400 * K_PR * (d : ℝ)) = 400 * K_PR * (d : ℝ) ^ 2 by ring]
    have hdiv_le : (d : ℝ) * ((k : ℝ) * prodOverlap (matchingDist hk_pos hd ω) a b) ≤
        (d : ℝ) * (s + g / 2) := by
      linarith [h9, hterm1_d, hterm2, show (d : ℝ) * (s + g / 2) = (d : ℝ) * s + (d : ℝ) * (g / 4) + (d : ℝ) * (g / 4) by ring]
    have hle_sg : (k : ℝ) * prodOverlap (matchingDist hk_pos hd ω) a b ≤ s + g / 2 :=
      le_of_mul_le_mul_left hdiv_le hd_pos
    linarith [hF_eq]
  refine ⟨hd, ω, matchingDist_fst hk_pos hd ω, matchingDist_snd hk_pos hd ω, ?_, ?_, ?_⟩
  · -- scaledOverlap (matchingDist hk_pos hd ω) ≤ F
    unfold scaledOverlap
    have htv_ge : 1 - F / (k : ℝ) ≤ tvToProd (matchingDist hk_pos hd ω) := by
      unfold tvToProd
      refine le_csInf ?_ ?_
      · exact ⟨tvDistance (matchingDist hk_pos hd ω) ((matchingDist hk_pos hd ω).fst.prod (matchingDist hk_pos hd ω).snd),
          (matchingDist hk_pos hd ω).fst, (matchingDist hk_pos hd ω).snd, rfl⟩
      · rintro r ⟨a, b, rfl⟩
        have htv_ov : tvDistance (matchingDist hk_pos hd ω) (a.prod b) =
            1 - prodOverlap (matchingDist hk_pos hd ω) a b :=
          tvDistance_eq_one_sub_prodOverlap (matchingDist hk_pos hd ω) a b
        have h1 : prodOverlap (matchingDist hk_pos hd ω) a b ≤ F / (k : ℝ) := by
          rw [le_div_iff₀ hkR, mul_comm]; exact hov_all a b
        linarith
    have hmul := mul_le_mul_of_nonneg_left (show 1 - tvToProd (matchingDist hk_pos hd ω) ≤ F / (k : ℝ) by linarith) hkR.le
    have hcancel : (k : ℝ) * (F / (k : ℝ)) = F := mul_div_cancel₀ F hkR.ne'
    linarith
  · -- AlternativeK k α (matchingDist hk_pos hd ω)
    intro a b
    have hov_le : prodOverlap (matchingDist hk_pos hd ω) a b ≤ 1 - α := by
      have : (k : ℝ) * prodOverlap (matchingDist hk_pos hd ω) a b ≤ (k : ℝ) * (1 - α) := hov_all a b
      exact le_of_mul_le_mul_left this hkR
    rw [tvDistance_eq_one_sub_prodOverlap]; linarith
  · -- frobeniusSqK (matchingDist hk_pos hd ω) ≤ 4 / (k * d)
    refine (frobeniusSqK_matchingDist_le hk_pos hd ω).trans ?_
    have hfrobR : ∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j : ℝ) ^ 2 ≤ 4 * (k : ℝ) * (d : ℝ) := by
      exact_mod_cast hfrob_nat
    calc (∑ i : Fin k, ∑ j : Fin k, (edgeMult ω i j : ℝ) ^ 2) / ((k : ℝ) * (d : ℝ)) ^ 2
        ≤ (4 * (k : ℝ) * (d : ℝ)) / ((k : ℝ) * (d : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hfrobR (by positivity)
      _ = 4 / ((k : ℝ) * (d : ℝ)) := by field_simp [hkR.ne', hd_pos.ne']

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
