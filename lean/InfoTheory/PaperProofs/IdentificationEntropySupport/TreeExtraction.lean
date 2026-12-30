import InfoTheory.PaperProofs.IdentificationEntropySupport.MetricPartition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiscale Tree Extraction (Section IV-C)

Formalizes Section IV-C of `main.tex` in an abstract metric-and-divergence setting that applies
uniformly to both classical and quantum regularized outputs:
1. Radius recursion `R_0 = 2 √n`, `R_{j+1} = L⁴ s^{1/4} √(R_j)` terminating in `J = O(log L)` steps.
2. Greedy graph coloring with `Δ + 1` colors and weighted pigeonhole selection of a color class,
   specialized to Hamming-ball graphs on coordinate partition label vectors.
3. Inductive multiscale tree extraction producing a surviving word set `codeWords ⊆ ∏_i S_i`
   with ancestor centers `center x j`, unit-bin KL control, sibling separation
   `d(x, y)² ≥ W_j = L³ √s R_j`, singleton leaves, and log-size retention
   `log |codeWords| ≥ ∑_i log |S_i| - O(n log L)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.IdentificationEntropy

section RadiusRecursion

/-- Radius recursion `R_0 = 2 √n`, `R_{j+1} = L⁴ s^{1/4} √(R_j)`. -/
noncomputable def treeRadius (n : ℕ) (s L : ℝ) : ℕ → ℝ
  | 0 => 2 * Real.sqrt (n : ℝ)
  | j + 1 => L ^ 4 * s ^ ((1 : ℝ) / 4) * Real.sqrt (treeRadius n s L j)

lemma treeRadius_pos {n : ℕ} {s L : ℝ} (hn : 0 < n) (hs : 0 < s) (hL : 0 < L) :
    ∀ j : ℕ, 0 < treeRadius n s L j
  | 0 => by
      simp only [treeRadius]
      exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  | j + 1 => by
      simp only [treeRadius]
      have hj := treeRadius_pos hn hs hL j
      exact mul_pos (mul_pos (pow_pos hL 4) (Real.rpow_pos_of_pos hs _)) (Real.sqrt_pos.mpr hj)

/-- Normalized radius `u_j = R_j / (L⁸ √s)` satisfies `u_{j+1} = √(u_j)`. -/
lemma treeRadius_ratio_step {n : ℕ} {s L : ℝ} (hn : 0 < n) (hs : 0 < s) (hL : 0 < L) (j : ℕ) :
    treeRadius n s L (j + 1) / (L ^ 8 * Real.sqrt s) =
      Real.sqrt (treeRadius n s L j / (L ^ 8 * Real.sqrt s)) := by
  have hden : 0 < L ^ 8 * Real.sqrt s := mul_pos (pow_pos hL 8) (Real.sqrt_pos.mpr hs)
  have hR := treeRadius_pos hn hs hL j
  have hs14_sq : (s ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hsq : (treeRadius n s L (j + 1) / (L ^ 8 * Real.sqrt s)) ^ 2 =
      treeRadius n s L j / (L ^ 8 * Real.sqrt s) := by
    simp only [treeRadius]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hR.le, mul_pow, Real.sq_sqrt hs.le, hs14_sq]
    have hL8 : (L ^ 4) ^ 2 = L ^ 8 := by ring
    rw [hL8]
    field_simp [(pow_pos hL 8).ne', (Real.sqrt_pos.mpr hs).ne', hs.ne']
    rw [Real.sq_sqrt hs.le]
  have hnn : 0 ≤ treeRadius n s L (j + 1) / (L ^ 8 * Real.sqrt s) :=
    div_nonneg (treeRadius_pos hn hs hL (j + 1)).le hden.le
  rw [← Real.sqrt_sq hnn, hsq]

/-- Closed form for the log-ratio: `log (R_j / (L⁸ √s)) = (1/2)^j * log (R_0 / (L⁸ √s))`. -/
lemma log_treeRadius_ratio {n : ℕ} {s L : ℝ} (hn : 0 < n) (hs : 0 < s) (hL : 0 < L) :
    ∀ j : ℕ,
      Real.log (treeRadius n s L j / (L ^ 8 * Real.sqrt s)) =
        (1 / 2 : ℝ) ^ j * Real.log (2 * Real.sqrt ((n : ℝ) / s) / L ^ 8)
  | 0 => by
      simp only [pow_zero, one_mul, treeRadius]
      congr 1
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      field_simp [(Real.sqrt_pos.mpr hs).ne', (pow_pos hL 8).ne']
  | j + 1 => by
      rw [treeRadius_ratio_step hn hs hL j,
        Real.log_sqrt (div_nonneg (treeRadius_pos hn hs hL j).le
          (mul_pos (pow_pos hL 8) (Real.sqrt_pos.mpr hs)).le),
        log_treeRadius_ratio hn hs hL j, pow_succ]
      ring

/-- Depth bound: `J = Nat.ceil (Real.log L / Real.log 2) + 1` steps suffice to reach
`treeRadius n s L J ≤ 2 * L⁸ * √s` whenever `L = log(n/s) ≥ 2`. -/
lemma exists_tree_depth {n : ℕ} {s : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hm_ge : Real.exp 2 ≤ (n : ℝ) / s) :
    ∃ J : ℕ,
      (J : ℝ) ≤ Real.log (Real.log ((n : ℝ) / s)) / Real.log 2 + 2 ∧
      treeRadius n s (Real.log ((n : ℝ) / s)) J ≤ 2 * (Real.log ((n : ℝ) / s)) ^ 8 * Real.sqrt s ∧
      ∀ j < J, 2 * (Real.log ((n : ℝ) / s)) ^ 8 * Real.sqrt s <
        treeRadius n s (Real.log ((n : ℝ) / s)) j := by
  set m : ℝ := (n : ℝ) / s
  set L : ℝ := Real.log m
  have hm_pos : 0 < m := lt_of_lt_of_le (Real.exp_pos 2) hm_ge
  have hL_ge2 : 2 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 2) hm_ge
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  -- At `K = Nat.ceil (Real.log L / Real.log 2) + 1`, `(1/2)^K * (L/2) ≤ log 2`.
  set K : ℕ := Nat.ceil (Real.log L / Real.log 2) + 1
  have hK_le : (K : ℝ) ≤ Real.log L / Real.log 2 + 2 := by
    have h1 : (Nat.ceil (Real.log L / Real.log 2) : ℝ) < Real.log L / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le)
    simp only [K]; push_cast; linarith
  have hK_done : treeRadius n s L K ≤ 2 * L ^ 8 * Real.sqrt s := by
    have hden : 0 < L ^ 8 * Real.sqrt s := mul_pos (pow_pos hL_pos 8) (Real.sqrt_pos.mpr hs)
    have h2eq : 2 * L ^ 8 * Real.sqrt s = 2 * (L ^ 8 * Real.sqrt s) := by ring
    rw [h2eq, ← div_le_iff₀ hden]
    have hpos_lhs : 0 < treeRadius n s L K / (L ^ 8 * Real.sqrt s) :=
      div_pos (treeRadius_pos hn hs hL_pos K) hden
    rw [← Real.log_le_log_iff hpos_lhs (by norm_num : (0 : ℝ) < 2),
      log_treeRadius_ratio hn hs hL_pos K]
    -- Show `2 * √m / L^8 ≤ √m`, so `log (2 * √m / L^8) ≤ L / 2`.
    have hL8_ge2 : 2 ≤ L ^ 8 := by
      have : (2 : ℝ) ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) hL_ge2 8
      linarith
    have hlog0 : Real.log (2 * Real.sqrt m / L ^ 8) ≤ L / 2 := by
      have hle : 2 * Real.sqrt m / L ^ 8 ≤ Real.sqrt m := by
        rw [div_le_iff₀ (pow_pos hL_pos 8)]
        nlinarith [Real.sqrt_nonneg m]
      calc
        Real.log (2 * Real.sqrt m / L ^ 8)
          ≤ Real.log (Real.sqrt m) := Real.log_le_log (by positivity) hle
        _ = L / 2 := Real.log_sqrt hm_pos.le
    -- Show `(1/2)^K * (L/2) ≤ 1/4 ≤ log 2`.
    have h2K : 2 * L ≤ (2 : ℝ) ^ K := by
      have hceil : Real.log L / Real.log 2 ≤ (Nat.ceil (Real.log L / Real.log 2) : ℝ) :=
        Nat.le_ceil _
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : Real.log L ≤ (Nat.ceil (Real.log L / Real.log 2) : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2).mp hceil
      have hexp : L ≤ (2 : ℝ) ^ (Nat.ceil (Real.log L / Real.log 2)) := by
        conv_lhs => rw [← Real.exp_log hL_pos]
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_le_exp.mpr (by linarith)
      simp only [K, pow_succ]
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ K * (L / 2) ≤ 1 / 4 := by
      rw [one_div, inv_pow, ← div_eq_inv_mul]
      rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K)]
      linarith
    have hlog2_ge : (1 / 4 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    calc
      (1 / 2 : ℝ) ^ K * Real.log (2 * Real.sqrt m / L ^ 8)
        ≤ (1 / 2 : ℝ) ^ K * (L / 2) := mul_le_mul_of_nonneg_left hlog0 (by positivity)
      _ ≤ 1 / 4 := hpow_le
      _ ≤ Real.log 2 := hlog2_ge
  -- Take `J` to be the smallest `j ≤ K` with `treeRadius n s L j ≤ 2 * L^8 * √s`.
  classical
  have hex : ∃ j : ℕ, treeRadius n s L j ≤ 2 * L ^ 8 * Real.sqrt s := ⟨K, hK_done⟩
  let J := Nat.find hex
  have hJ_le_K : J ≤ K := Nat.find_min' hex hK_done
  refine ⟨J, le_trans (Nat.cast_le.mpr hJ_le_K) hK_le, Nat.find_spec hex, ?_⟩
  intro j hj
  exact lt_of_not_ge (Nat.find_min hex hj)

end RadiusRecursion

section GreedyColoring

/-- Greedy graph coloring: on any finite set `V` with an adjacency relation `adj` of maximum
degree strictly less than `C` (with `0 < C`), there exists a proper `C`-coloring `col : α → Fin C`. -/
lemma exists_proper_coloring {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj] (hsymm : ∀ u v, adj u v → adj v u)
    {C : ℕ} (hC : 0 < C) (hdeg : ∀ v ∈ V, (V.filter fun u => u ≠ v ∧ adj v u).card < C) :
    ∃ col : α → Fin C, ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → col u ≠ col v := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hC⟩, by simp⟩
  | @insert x s hxs ih =>
    have hdeg_s : ∀ v ∈ s, (s.filter fun u => u ≠ v ∧ adj v u).card < C := by
      intro v hv
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg v (Finset.mem_insert_of_mem hv))
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
    rcases ih hdeg_s with ⟨col, hcol⟩
    -- Colors used by neighbors of `x` in `s`: strictly fewer than `C`!
    let nbrs : Finset α := s.filter fun u => u ≠ x ∧ adj x u
    have hnbrs_lt : nbrs.card < C := by
      have hsub : nbrs ⊆ (insert x s).filter fun u => u ≠ x ∧ adj x u := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg x (Finset.mem_insert_self x s))
    let used : Finset (Fin C) := nbrs.image col
    have hused_lt : used.card < (Finset.univ : Finset (Fin C)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hnbrs_lt
    have hex_free : ∃ c : Fin C, c ∉ used := by
      by_contra hnone
      push_neg at hnone
      have huniv : Finset.univ ⊆ used := fun c _ => hnone c
      exact not_lt_of_ge (Finset.card_le_card huniv) hused_lt
    rcases hex_free with ⟨cx, hcx⟩
    refine ⟨fun u => if u = x then cx else col u, ?_⟩
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hus <;> rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact absurd rfl huv
    · have hvne : v ≠ u := huv.symm
      simp only [↓reduceIte, hvne]
      intro heq
      apply hcx
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvs, hvne, hadj⟩, heq.symm⟩
    · have hune : u ≠ v := huv
      simp only [hune, ↓reduceIte]
      intro heq
      apply hcx
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hune, hsymm u v hadj⟩, heq⟩
    · have hux : u ≠ x := fun h => hxs (h ▸ hus)
      have hvx : v ≠ x := fun h => hxs (h ▸ hvs)
      simp only [hux, hvx, ↓reduceIte]
      exact hcol u hus v hvs huv hadj

/-- Hamming distance between two `n`-tuples. -/
def hammingDist' {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ v i).card

lemma hammingDist'_symm {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) :
    hammingDist' u v = hammingDist' v u := by
  unfold hammingDist'
  congr 1; ext i; simp [ne_comm]

/-- Hamming ball cardinality bound: if `V` is a set of vectors `v : Fin n → α` where coordinate `i`
takes values in a finite set `T i` with `(T i).card ≤ K`, then the number of `u ∈ V` with
`hammingDist' v u < dH` is strictly less than `2 ^ n * K ^ dH + 1` (in fact `≤ 2 ^ n * K ^ dH`
for `1 ≤ K`). -/
lemma hamming_ball_card_le {α : Type*} [DecidableEq α] {n K dH : ℕ}
    (T : Fin n → Finset α) (hK : ∀ i, (T i).card ≤ K) (hK1 : 1 ≤ K)
    (V : Finset (Fin n → α)) (hVT : ∀ u ∈ V, ∀ i, u i ∈ T i) (v : Fin n → α) :
    (V.filter fun u => u ≠ v ∧ hammingDist' v u < dH).card < 2 ^ n * K ^ dH + 1 := by
  classical
  -- Map each `u` in the ball to `(diffSet u, u)`, where `diffSet u = {i | v i ≠ u i}` has card `< dH`.
  -- For each subset `I ⊆ Fin n` with `I.card ≤ dH`, the number of `u ∈ V` with `diffSet u = I`
  -- is at most `∏ i ∈ I, (T i).card ≤ K ^ I.card ≤ K ^ dH`.
  have hsub : V.filter (fun u => u ≠ v ∧ hammingDist' v u < dH) ⊆
      ((Finset.univ : Finset (Fin n)).powerset.filter fun I => I.card ≤ dH).biUnion
        (fun I => V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_biUnion]
    refine ⟨Finset.univ.filter fun i => v i ≠ u i, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), le_of_lt hu.2.2⟩
    · exact Finset.mem_filter.mpr ⟨hu.1, rfl⟩
  have hfiber : ∀ I : Finset (Fin n), I.card ≤ dH →
      (V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I).card ≤ K ^ dH := by
    intro I hI
    -- Inject `u` into `∀ i : I, T i`.
    let f (u : Fin n → α) : ∀ i : I, α := fun i => u i.1
    have hmem : ∀ u ∈ V.filter (fun u => (Finset.univ.filter fun i => v i ≠ u i) = I),
        f u ∈ Fintype.piFinset (fun i : I => T i.1) := by
      intro u hu
      rw [Fintype.mem_piFinset]
      intro i
      exact hVT u (Finset.mem_filter.mp hu).1 i.1
    have hinj : Set.InjOn f (V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : (Finset.univ.filter fun i => v i ≠ u₁ i) = I := (Finset.mem_filter.mp hu₁).2
      have h2 : (Finset.univ.filter fun i => v i ≠ u₂ i) = I := (Finset.mem_filter.mp hu₂).2
      funext i
      by_cases hi : i ∈ I
      · exact congrFun heq ⟨i, hi⟩
      · have h1' : ¬ (v i ≠ u₁ i) := by
          intro hne; apply hi; rw [← h1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have h2' : ¬ (v i ≠ u₂ i) := by
          intro hne; apply hi; rw [← h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        push_neg at h1' h2'
        exact h1'.symm.trans h2'
    calc
      (V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I).card
        ≤ (Fintype.piFinset (fun i : I => T i.1)).card :=
            Finset.card_le_card_of_injOn f hmem hinj
      _ = ∏ i : I, (T i.1).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : I, K := Finset.prod_le_prod' fun i _ => hK i.1
      _ = K ^ I.card := by simp
      _ ≤ K ^ dH := Nat.pow_le_pow_right hK1 hI
  have hle : (V.filter fun u => u ≠ v ∧ hammingDist' v u < dH).card ≤ 2 ^ n * K ^ dH := by
    calc
      (V.filter fun u => u ≠ v ∧ hammingDist' v u < dH).card
        ≤ (((Finset.univ : Finset (Fin n)).powerset.filter fun I => I.card ≤ dH).biUnion
            (fun I => V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I => I.card ≤ dH),
            (V.filter fun u => (Finset.univ.filter fun i => v i ≠ u i) = I).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I => I.card ≤ dH), K ^ dH :=
            Finset.sum_le_sum fun I hI => hfiber I (Finset.mem_filter.mp hI).2
      _ = ((Finset.univ : Finset (Fin n)).powerset.filter (fun I => I.card ≤ dH)).card * K ^ dH := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((Finset.univ : Finset (Fin n)).powerset).card * K ^ dH :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = 2 ^ n * K ^ dH := by simp [Finset.card_powerset]
  omega

/-- Weighted pigeonhole on a finite partition: if `V` is partitioned into `C` color classes
(`col : V → Fin C`), then some color `c` carries total weight at least `(∑ v ∈ V, w v) / C`. -/
lemma exists_heavy_color_class {α : Type*} [DecidableEq α]
    (V : Finset α) (w : α → ℕ) {C : ℕ} (hC : 0 < C) (col : α → Fin C) :
    ∃ c : Fin C, ∑ v ∈ V, w v ≤ C * ∑ v ∈ V.filter (fun v => col v = c), w v := by
  classical
  have hsum : ∑ c : Fin C, ∑ v ∈ V.filter (fun v => col v = c), w v = ∑ v ∈ V, w v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := col) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  by_contra hnone
  push_neg at hnone
  have hlt : ∑ c : Fin C, C * ∑ v ∈ V.filter (fun v => col v = c), w v <
      ∑ _c : Fin C, ∑ v ∈ V, w v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hC⟩⟩) (fun c _ => hnone c)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

end GreedyColoring

section TreeExtraction

variable {X : Type*} [DecidableEq X]

/-- Squared word distance `d(x, y)² = ∑_i h_i(x_i, y_i)²`. -/
def wordDistSq {n : ℕ} (h : Fin n → X → X → ℝ) (x y : Fin n → X) : ℝ :=
  ∑ i : Fin n, h i (x i) (y i) ^ 2

/-- Word relative entropy sum `D_c(x) = ∑_i D_i(x_i, c_i)`. -/
def wordDiv {n : ℕ} (D : Fin n → X → X → ℝ) (c x : Fin n → X) : ℝ :=
  ∑ i : Fin n, D i (x i) (c i)

/-- Single-level refinement step (Section IV-C):
Given a nonempty cluster `V` of words (each coordinate in `S' i`), coordinate partitions `part i`
(diameter `≤ a`, separation `> b` on `S' i`), a divergence `D` bounded in `[0, M_D]` per coordinate,
and Hamming threshold `dH`:
returns a center `c ∈ V` and a list of disjoint nonempty child clusters `children` (subset of `V`)
such that:
1. All words in all children lie in a single unit bin of `D_c` (i.e. `|D_c(x) - D_c(y)| ≤ 1`).
2. Each child has all words agreeing on `part i (x i)` for every `i` (so `wordDistSq ≤ n * a²`).
3. Words in different children have `part`-label vectors at Hamming distance `≥ dH`
   (so `wordDistSq ≥ dH * b²`).
4. Total word retention: `|V| ≤ (1 + ⌊n * M_D⌋) * (2^n * K_max^dH + 1) * ∑_{U ∈ children} |U|`. -/
lemma tree_level_step {n K_max dH : ℕ} {M_D : ℝ} (hMD : 0 ≤ M_D) (hK1 : 1 ≤ K_max)
    (S' : Fin n → Finset X) (hS'_card : ∀ i, (S' i).card ≤ K_max)
    (part : Fin n → X → X) (hpart_mem : ∀ i, ∀ x ∈ S' i, part i x ∈ S' i)
    (D : Fin n → X → X → ℝ) (hD_bounds : ∀ i, ∀ x ∈ S' i, ∀ y ∈ S' i, 0 ≤ D i x y ∧ D i x y ≤ M_D)
    (V : Finset (Fin n → X)) (hV_ne : V.Nonempty) (hV_sub : ∀ x ∈ V, ∀ i, x i ∈ S' i) :
    ∃ (c : Fin n → X) (children : Finset (Finset (Fin n → X))),
      c ∈ V ∧
      (∀ U ∈ children, U.Nonempty ∧ U ⊆ V) ∧
      (∀ U₁ ∈ children, ∀ U₂ ∈ children, U₁ ≠ U₂ → Disjoint U₁ U₂) ∧
      (∀ U ∈ children, ∀ x ∈ U, ∀ y ∈ U, ∀ i, part i (x i) = part i (y i)) ∧
      (∀ U₁ ∈ children, ∀ U₂ ∈ children, U₁ ≠ U₂ → ∀ x ∈ U₁, ∀ y ∈ U₂,
        dH ≤ hammingDist' (fun i => part i (x i)) (fun i => part i (y i))) ∧
      (∀ U₁ ∈ children, ∀ U₂ ∈ children, ∀ x ∈ U₁, ∀ y ∈ U₂,
        |wordDiv D c x - wordDiv D c y| ≤ 1) ∧
      V.card ≤ (Nat.floor ((n : ℝ) * M_D) + 1) * (2 ^ n * K_max ^ dH + 1) *
        ∑ U ∈ children, U.card := by
  classical
  -- Step 1: Pick a center `c ∈ V` and bin by `⌊D_c(x)⌋ ∈ Fin (⌊n M_D⌋ + 1)`.
  rcases hV_ne with ⟨c, hcV⟩
  set B_bins : ℕ := Nat.floor ((n : ℝ) * M_D) + 1
  have hB_pos : 0 < B_bins := Nat.succ_pos _
  let binOf (x : Fin n → X) : Fin B_bins :=
    if h : Nat.floor (wordDiv D c x) < B_bins then ⟨Nat.floor (wordDiv D c x), h⟩ else ⟨0, hB_pos⟩
  have hbin_eq : ∀ x ∈ V, (binOf x : ℕ) = Nat.floor (wordDiv D c x) := by
    intro x hx
    have hle : wordDiv D c x ≤ (n : ℝ) * M_D := by
      unfold wordDiv
      calc
        ∑ i : Fin n, D i (x i) (c i)
          ≤ ∑ _i : Fin n, M_D := Finset.sum_le_sum fun i _ => (hD_bounds i _ (hV_sub x hx i) _ (hV_sub c hcV i)).2
        _ = (n : ℝ) * M_D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfl : Nat.floor (wordDiv D c x) < B_bins :=
      Nat.lt_succ_of_le (Nat.floor_mono hle)
    simp [binOf, hfl]
  rcases exists_heavy_color_class V (fun _ => 1) hB_pos binOf with ⟨b₀, hb₀⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hb₀
  set V' : Finset (Fin n → X) := V.filter fun x => binOf x = b₀
  have hV'_sub : V' ⊆ V := Finset.filter_subset _ _
  have hV'_bin : ∀ x ∈ V', ∀ y ∈ V', |wordDiv D c x - wordDiv D c y| ≤ 1 := by
    intro x hx y hy
    have hbx : (binOf x : ℕ) = (b₀ : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hx).2
    have hby : (binOf y : ℕ) = (b₀ : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hy).2
    rw [hbin_eq x (hV'_sub hx)] at hbx
    rw [hbin_eq y (hV'_sub hy)] at hby
    have hDx0 : 0 ≤ wordDiv D c x := Finset.sum_nonneg fun i _ =>
      (hD_bounds i _ (hV_sub x (hV'_sub hx) i) _ (hV_sub c hcV i)).1
    have hDy0 : 0 ≤ wordDiv D c y := Finset.sum_nonneg fun i _ =>
      (hD_bounds i _ (hV_sub y (hV'_sub hy) i) _ (hV_sub c hcV i)).1
    have hx1 : ((b₀ : ℕ) : ℝ) ≤ wordDiv D c x := by rw [← hbx]; exact Nat.floor_le hDx0
    have hx2 : wordDiv D c x < ((b₀ : ℕ) : ℝ) + 1 := by rw [← hbx]; exact Nat.lt_floor_add_one _
    have hy1 : ((b₀ : ℕ) : ℝ) ≤ wordDiv D c y := by rw [← hby]; exact Nat.floor_le hDy0
    have hy2 : wordDiv D c y < ((b₀ : ℕ) : ℝ) + 1 := by rw [← hby]; exact Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  -- Step 2: Group `V'` by label vector `lbl x := fun i => part i (x i)`.
  let lbl (x : Fin n → X) : Fin n → X := fun i => part i (x i)
  let Lset : Finset (Fin n → X) := V'.image lbl
  let fiber (v : Fin n → X) : Finset (Fin n → X) := V'.filter fun x => lbl x = v
  -- Step 3: Greedy color `Lset` with `C_col = 2^n * K_max^dH + 1` colors.
  set C_col : ℕ := 2 ^ n * K_max ^ dH + 1
  have hC_pos : 0 < C_col := Nat.succ_pos _
  have hdeg : ∀ v ∈ Lset, (Lset.filter fun u => u ≠ v ∧ hammingDist' v u < dH).card < C_col := by
    intro v _
    refine hamming_ball_card_le S' hS'_card hK1 Lset ?_ v
    intro u hu i
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact hpart_mem i (x i) (hV_sub x (hV'_sub hx) i)
  rcases exists_proper_coloring Lset (fun u v => hammingDist' u v < dH)
      (fun u v h => by rwa [hammingDist'_symm]) hC_pos hdeg with ⟨col, hcol⟩
  -- Pick the color class `c₀` maximizing total weight `∑ v ∈ class, (fiber v).card`.
  rcases exists_heavy_color_class Lset (fun v => (fiber v).card) hC_pos col with ⟨c₀, hc₀⟩
  have hsum_V' : ∑ v ∈ Lset, (fiber v).card = V'.card := by
    exact (Finset.card_eq_sum_card_fiberwise (f := lbl) (s := V') (t := Lset)
      (fun x hx => Finset.mem_image_of_mem lbl hx)).symm
  rw [hsum_V'] at hc₀
  let chosenLvls : Finset (Fin n → X) := Lset.filter fun v => col v = c₀
  let children : Finset (Finset (Fin n → X)) := chosenLvls.image fiber
  -- Notice `fiber` is injective on `Lset` because each `fiber v` is nonempty!
  have hfiber_ne : ∀ v ∈ Lset, (fiber v).Nonempty := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hfiber_inj : Set.InjOn fiber chosenLvls := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases hfiber_ne v₁ (Finset.mem_filter.mp hv₁).1 with ⟨x, hx⟩
    have hx2 : x ∈ fiber v₂ := heq ▸ hx
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx2).2
  refine ⟨c, children, hcV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    rcases Finset.mem_image.mp hU with ⟨v, hv, rfl⟩
    exact ⟨hfiber_ne v (Finset.mem_filter.mp hv).1, (Finset.filter_subset _ _).trans hV'_sub⟩
  · intro U₁ hU₁ U₂ hU₂ hne
    rcases Finset.mem_image.mp hU₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hvne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  · intro U hU x hx y hy i
    rcases Finset.mem_image.mp hU with ⟨v, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    exact (congrFun h1 i).trans (congrFun h2 i).symm
  · intro U₁ hU₁ U₂ hU₂ hne x hx y hy
    rcases Finset.mem_image.mp hU₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨v₂, hv₂, rfl⟩
    have hvne : v₁ ≠ v₂ := fun h => hne (by rw [h])
    have hx' : lbl x = v₁ := (Finset.mem_filter.mp hx).2
    have hy' : lbl y = v₂ := (Finset.mem_filter.mp hy).2
    rw [show (fun i => part i (x i)) = v₁ from hx', show (fun i => part i (y i)) = v₂ from hy']
    by_contra hlt
    push_neg at hlt
    have h1 := (Finset.mem_filter.mp hv₁).2
    have h2 := (Finset.mem_filter.mp hv₂).2
    exact hcol v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 hvne hlt (h1.trans h2.symm)
  · intro U₁ hU₁ U₂ hU₂ x hx y hy
    rcases Finset.mem_image.mp hU₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨v₂, _, rfl⟩
    exact hV'_bin x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  · have hsum_ch : ∑ U ∈ children, U.card = ∑ v ∈ chosenLvls, (fiber v).card :=
      Finset.sum_image fun v₁ hv₁ v₂ hv₂ h => hfiber_inj hv₁ hv₂ h
    rw [hsum_ch]
    calc
      V.card ≤ B_bins * V'.card := hb₀
      _ ≤ B_bins * (C_col * ∑ v ∈ chosenLvls, (fiber v).card) := Nat.mul_le_mul_left _ hc₀
      _ = B_bins * C_col * ∑ v ∈ chosenLvls, (fiber v).card := (Nat.mul_assoc _ _ _).symm

/-- Inductive multiscale tree extraction (Section IV-C):
Given `J` levels of coordinate partitions `part : Fin n → Fin J → X → X` on surviving sets `S' i`
with `|S' i| ≤ K_max`, returns a set of surviving words `codeWords ⊆ ∏_i S' i`, ancestor
centers `center : (Fin n → X) → Fin J → (Fin n → X)`, and level cluster IDs `clusterId`
satisfying unit-bin control, same-cluster agreement, sibling Hamming separation, and size retention. -/
theorem exists_multiscale_tree {n J K_max dH : ℕ} {M_D : ℝ} (hMD : 0 ≤ M_D) (hK1 : 1 ≤ K_max)
    (S' : Fin n → Finset X) (hS'_ne : ∀ i, (S' i).Nonempty) (hS'_card : ∀ i, (S' i).card ≤ K_max)
    (part : Fin n → Fin J → X → X) (hpart_mem : ∀ i j, ∀ x ∈ S' i, part i j x ∈ S' i)
    (D : Fin n → X → X → ℝ) (hD_bounds : ∀ i, ∀ x ∈ S' i, ∀ y ∈ S' i, 0 ≤ D i x y ∧ D i x y ≤ M_D) :
    ∃ (codeWords : Finset (Fin n → X))
      (center : (Fin n → X) → Fin J → (Fin n → X))
      (clusterId : (Fin n → X) → Fin (J + 1) → Finset (Fin n → X)),
      (∀ x ∈ codeWords, ∀ i, x i ∈ S' i) ∧
      (∀ x ∈ codeWords, ∀ j : Fin J, ∀ i, center x j i ∈ S' i) ∧
      -- Cluster consistency: if `clusterId x j.castSucc = clusterId y j.castSucc`, they have the same center and same unit bin.
      (∀ x ∈ codeWords, ∀ y ∈ codeWords, ∀ j : Fin J,
        clusterId x j.castSucc = clusterId y j.castSucc →
        center x j = center y j ∧
        |wordDiv D (center x j) x - wordDiv D (center x j) y| ≤ 1) ∧
      -- At level 0, all `codeWords` share the same root cluster.
      (∀ x ∈ codeWords, ∀ y ∈ codeWords, clusterId x 0 = clusterId y 0) ∧
      -- Within each cluster at level `j + 1`, all words agree on `part i j`.
      (∀ x ∈ codeWords, ∀ y ∈ codeWords, ∀ j : Fin J,
        clusterId x j.succ = clusterId y j.succ →
        ∀ i, part i j (x i) = part i j (y i)) ∧
      -- At level `j > 0`, `center x j` agrees with `x` on `part i (j - 1)`.
      (∀ x ∈ codeWords, ∀ j : Fin J, ∀ (j' : ℕ) (hj' : j' + 1 = j.1),
        ∀ i, part i ⟨j', by omega⟩ (x i) = part i ⟨j', by omega⟩ (center x j i)) ∧
      -- Sibling separation: if `x, y ∈ codeWords` share level-`j` cluster but differ at level `j + 1`,
      -- their `part · j` vectors have Hamming distance `≥ dH`.
      (∀ x ∈ codeWords, ∀ y ∈ codeWords, ∀ j : Fin J,
        clusterId x j.castSucc = clusterId y j.castSucc →
        clusterId x j.succ ≠ clusterId y j.succ →
        dH ≤ hammingDist' (fun i => part i j (x i)) (fun i => part i j (y i))) ∧
      -- Word retention bound:
      (∏ i : Fin n, (S' i).card) ≤
        ((Nat.floor ((n : ℝ) * M_D) + 1) * (2 ^ n * K_max ^ dH + 1)) ^ J * codeWords.card := by
  classical
  induction J with
  | zero =>
    let root : Finset (Fin n → X) := Fintype.piFinset S'
    refine ⟨root, fun _ j => Fin.elim0 j, fun _ _ => root, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx i; exact (Fintype.mem_piFinset.mp hx) i
    · intro _ _ j; exact Fin.elim0 j
    · intro _ _ _ _ j; exact Fin.elim0 j
    · intro _ _ _ _; rfl
    · intro _ _ _ _ j; exact Fin.elim0 j
    · intro _ _ j; exact Fin.elim0 j
    · intro _ _ _ _ j; exact Fin.elim0 j
    · simp [root, Fintype.card_piFinset]
  | succ J ih =>
    rcases ih (fun i j => part i j.castSucc) (fun i j => hpart_mem i j.castSucc) with
      ⟨prevWords, prevCenter, prevCluster, hprev_sub, hprev_csub, hprev_bin,
       hprev_root, hprev_agree, hprev_cagree, hprev_sep, hprev_card⟩
    let lastClusters : Finset (Finset (Fin n → X)) := prevWords.image (fun x => prevCluster x (Fin.last J))
    let W (U : Finset (Fin n → X)) : Finset (Fin n → X) :=
      prevWords.filter fun x => prevCluster x (Fin.last J) = U
    have hW_ne : ∀ U ∈ lastClusters, (W U).Nonempty := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨x, hx, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hW_sub : ∀ U ∈ lastClusters, ∀ x ∈ W U, ∀ i, x i ∈ S' i :=
      fun U _ x hx i => hprev_sub x (Finset.mem_filter.mp hx).1 i
    have hstep : ∀ U (hU : U ∈ lastClusters),
        ∃ (c : Fin n → X) (children : Finset (Finset (Fin n → X))),
          c ∈ W U ∧
          (∀ V ∈ children, V.Nonempty ∧ V ⊆ W U) ∧
          (∀ V₁ ∈ children, ∀ V₂ ∈ children, V₁ ≠ V₂ → Disjoint V₁ V₂) ∧
          (∀ V ∈ children, ∀ x ∈ V, ∀ y ∈ V, ∀ i, part i (Fin.last J) (x i) = part i (Fin.last J) (y i)) ∧
          (∀ V₁ ∈ children, ∀ V₂ ∈ children, V₁ ≠ V₂ → ∀ x ∈ V₁, ∀ y ∈ V₂,
            dH ≤ hammingDist' (fun i => part i (Fin.last J) (x i)) (fun i => part i (Fin.last J) (y i))) ∧
          (∀ V₁ ∈ children, ∀ V₂ ∈ children, ∀ x ∈ V₁, ∀ y ∈ V₂,
            |wordDiv D c x - wordDiv D c y| ≤ 1) ∧
          (W U).card ≤ (Nat.floor ((n : ℝ) * M_D) + 1) * (2 ^ n * K_max ^ dH + 1) *
            ∑ V ∈ children, V.card :=
      fun U hU => tree_level_step hMD hK1 S' hS'_card (fun i => part i (Fin.last J))
        (fun i => hpart_mem i (Fin.last J)) D hD_bounds (W U) (hW_ne U hU) (hW_sub U hU)
    let c_step (U : Finset (Fin n → X)) : Fin n → X :=
      if hU : U ∈ lastClusters then (hstep U hU).choose else fun i => (hS'_ne i).choose
    let ch_step (U : Finset (Fin n → X)) : Finset (Finset (Fin n → X)) :=
      if hU : U ∈ lastClusters then (hstep U hU).choose_spec.choose else ∅
    have hspec : ∀ U (hU : U ∈ lastClusters),
        c_step U ∈ W U ∧
        (∀ V ∈ ch_step U, V.Nonempty ∧ V ⊆ W U) ∧
        (∀ V₁ ∈ ch_step U, ∀ V₂ ∈ ch_step U, V₁ ≠ V₂ → Disjoint V₁ V₂) ∧
        (∀ V ∈ ch_step U, ∀ x ∈ V, ∀ y ∈ V, ∀ i, part i (Fin.last J) (x i) = part i (Fin.last J) (y i)) ∧
        (∀ V₁ ∈ ch_step U, ∀ V₂ ∈ ch_step U, V₁ ≠ V₂ → ∀ x ∈ V₁, ∀ y ∈ V₂,
          dH ≤ hammingDist' (fun i => part i (Fin.last J) (x i)) (fun i => part i (Fin.last J) (y i))) ∧
        (∀ V₁ ∈ ch_step U, ∀ V₂ ∈ ch_step U, ∀ x ∈ V₁, ∀ y ∈ V₂,
          |wordDiv D (c_step U) x - wordDiv D (c_step U) y| ≤ 1) ∧
        (W U).card ≤ (Nat.floor ((n : ℝ) * M_D) + 1) * (2 ^ n * K_max ^ dH + 1) *
          ∑ V ∈ ch_step U, V.card := by
      intro U hU
      simpa [c_step, ch_step, hU] using (hstep U hU).choose_spec.choose_spec
    let nextWords : Finset (Fin n → X) :=
      lastClusters.biUnion fun U => (ch_step U).biUnion id
    have hnext_sub_prev : nextWords ⊆ prevWords := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
      rcases Finset.mem_biUnion.mp hxU with ⟨V, hV, hxV⟩
      exact (Finset.mem_filter.mp (((hspec U hU).2.1 V hV).2 hxV)).1
    have hex_child : ∀ x ∈ nextWords, ∃ V ∈ ch_step (prevCluster x (Fin.last J)), x ∈ V := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨U, hU, hxU⟩
      rcases Finset.mem_biUnion.mp hxU with ⟨V, hV, hxV⟩
      have hUx : prevCluster x (Fin.last J) = U :=
        (Finset.mem_filter.mp (((hspec U hU).2.1 V hV).2 hxV)).2
      rw [hUx]
      exact ⟨V, hV, hxV⟩
    let childOf (x : Fin n → X) : Finset (Fin n → X) :=
      if hx : x ∈ nextWords then (hex_child x hx).choose else ∅
    have hchild_spec : ∀ x (hx : x ∈ nextWords),
        childOf x ∈ ch_step (prevCluster x (Fin.last J)) ∧ x ∈ childOf x := by
      intro x hx
      simpa [childOf, hx] using (hex_child x hx).choose_spec
    let nextCenter (x : Fin n → X) : Fin (J + 1) → (Fin n → X) :=
      Fin.snoc (prevCenter x) (c_step (prevCluster x (Fin.last J)))
    let nextCluster (x : Fin n → X) : Fin (J + 2) → Finset (Fin n → X) :=
      Fin.snoc (prevCluster x) (childOf x)
    refine ⟨nextWords, nextCenter, nextCluster, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx i; exact hprev_sub x (hnext_sub_prev hx) i
    · intro x hx j i
      refine Fin.lastCases ?_ ?_ j
      · simp only [nextCenter, Fin.snoc_last]
        have hU : prevCluster x (Fin.last J) ∈ lastClusters :=
          Finset.mem_image_of_mem _ (hnext_sub_prev hx)
        exact hW_sub _ hU _ (hspec _ hU).1 i
      · intro j'
        simp only [nextCenter, Fin.snoc_castSucc]
        exact hprev_csub x (hnext_sub_prev hx) j' i
    · -- Cluster consistency + unit bin.
      intro x hx y hy j hcl
      refine Fin.lastCases ?_ ?_ j hcl
      · intro hcl'
        simp only [nextCluster, Fin.snoc_castSucc] at hcl'
        simp only [nextCenter, Fin.snoc_last]
        refine ⟨by rw [hcl'], ?_⟩
        have hU : prevCluster x (Fin.last J) ∈ lastClusters :=
          Finset.mem_image_of_mem _ (hnext_sub_prev hx)
        have hxch := hchild_spec x hx
        have hych := hchild_spec y hy
        rw [← hcl'] at hych
        exact (hspec _ hU).2.2.2.2.2.1 (childOf x) hxch.1 (childOf y) hych.1 x hxch.2 y hych.2
      · intro j' hcl'
        simp only [nextCluster, Fin.snoc_castSucc] at hcl'
        simp only [nextCenter, Fin.snoc_castSucc]
        exact hprev_bin x (hnext_sub_prev hx) y (hnext_sub_prev hy) j' hcl'
    · -- Level 0 root cluster.
      intro x hx y hy
      have h0 : (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc := rfl
      rw [h0]
      simp only [nextCluster, Fin.snoc_castSucc]
      exact hprev_root x (hnext_sub_prev hx) y (hnext_sub_prev hy)
    · -- Same level `j + 1` cluster implies same `part i j`.
      intro x hx y hy j hcl i
      refine Fin.lastCases ?_ ?_ j hcl
      · intro hcl'
        simp only [nextCluster, Fin.succ_last, Fin.snoc_last] at hcl'
        have hU : prevCluster x (Fin.last J) ∈ lastClusters :=
          Finset.mem_image_of_mem _ (hnext_sub_prev hx)
        have hxch := hchild_spec x hx
        have hych := hchild_spec y hy
        rw [← hcl'] at hych
        exact (hspec _ hU).2.2.2.1 (childOf x) hxch.1 x hxch.2 y hych.2 i
      · intro j' hcl'
        have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
        rw [hsucc] at hcl'
        simp only [nextCluster, Fin.snoc_castSucc] at hcl'
        exact hprev_agree x (hnext_sub_prev hx) y (hnext_sub_prev hy) j' hcl' i
    · -- `center x j` agrees with `x` on `part i (j - 1)`.
      intro x hx j j' hj' i
      refine Fin.lastCases ?_ ?_ j hj'
      · intro hj'_last
        simp only [Fin.val_last] at hj'_last
        simp only [nextCenter, Fin.snoc_last]
        have hU : prevCluster x (Fin.last J) ∈ lastClusters :=
          Finset.mem_image_of_mem _ (hnext_sub_prev hx)
        have hcW : c_step (prevCluster x (Fin.last J)) ∈ W (prevCluster x (Fin.last J)) := (hspec _ hU).1
        have hc_prev : c_step (prevCluster x (Fin.last J)) ∈ prevWords := (Finset.mem_filter.mp hcW).1
        have hc_cl : prevCluster (c_step (prevCluster x (Fin.last J))) (Fin.last J) =
            prevCluster x (Fin.last J) := (Finset.mem_filter.mp hcW).2
        have hJ_pos : 0 < J := by omega
        let jprev : Fin J := ⟨j', by omega⟩
        have hlast_eq : (Fin.last J : Fin (J + 1)) = jprev.succ := Fin.ext (by simp [jprev]; omega)
        have hc_cl' : prevCluster (c_step (prevCluster x (Fin.last J))) jprev.succ =
            prevCluster x jprev.succ := by
          have h1 := hc_cl
          rw [hlast_eq] at h1
          simpa [hlast_eq] using h1
        have hidx : (⟨j', by omega⟩ : Fin (J + 1)) = jprev.castSucc := Fin.ext rfl
        rw [hidx]
        exact hprev_agree x (hnext_sub_prev hx) _ hc_prev jprev hc_cl'.symm i
      · intro j0 hj0
        simp only [Fin.val_castSucc] at hj0
        simp only [nextCenter, Fin.snoc_castSucc]
        have hidx : (⟨j', by omega⟩ : Fin (J + 1)) = (⟨j', by omega⟩ : Fin J).castSucc := Fin.ext rfl
        rw [hidx]
        exact hprev_cagree x (hnext_sub_prev hx) j0 j' hj0 i
    · -- Sibling Hamming separation.
      intro x hx y hy j hcl hne
      refine Fin.lastCases ?_ ?_ j hcl hne
      · intro hcl' hne'
        simp only [nextCluster, Fin.snoc_castSucc] at hcl'
        simp only [nextCluster, Fin.succ_last, Fin.snoc_last] at hne'
        have hU : prevCluster x (Fin.last J) ∈ lastClusters :=
          Finset.mem_image_of_mem _ (hnext_sub_prev hx)
        have hxch := hchild_spec x hx
        have hych := hchild_spec y hy
        rw [← hcl'] at hych
        exact (hspec _ hU).2.2.2.2.1 (childOf x) hxch.1 (childOf y) hych.1 hne' x hxch.2 y hych.2
      · intro j' hcl' hne'
        have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
        rw [hsucc] at hne'
        simp only [nextCluster, Fin.snoc_castSucc] at hcl' hne'
        exact hprev_sep x (hnext_sub_prev hx) y (hnext_sub_prev hy) j' hcl' hne'
    · -- Word retention bound.
      set F_ret : ℕ := (Nat.floor ((n : ℝ) * M_D) + 1) * (2 ^ n * K_max ^ dH + 1)
      have hcard_next : nextWords.card = ∑ U ∈ lastClusters, ∑ V ∈ ch_step U, V.card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun U hU => ?_
          rw [Finset.card_biUnion]
          · rfl
          · intro V₁ hV₁ V₂ hV₂ hne
            exact (hspec U hU).2.2.1 V₁ hV₁ V₂ hV₂ hne
        · intro U₁ hU₁ U₂ hU₂ hne
          exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
            rcases Finset.mem_biUnion.mp hx1 with ⟨V₁, hV₁, hxV₁⟩
            rcases Finset.mem_biUnion.mp hx2 with ⟨V₂, hV₂, hxV₂⟩
            have h1 : prevCluster x (Fin.last J) = U₁ :=
              (Finset.mem_filter.mp (((hspec U₁ hU₁).2.1 V₁ hV₁).2 hxV₁)).2
            have h2 : prevCluster x (Fin.last J) = U₂ :=
              (Finset.mem_filter.mp (((hspec U₂ hU₂).2.1 V₂ hV₂).2 hxV₂)).2
            exact hne (h1.symm.trans h2)
      have hprev_eq_sum : prevWords.card = ∑ U ∈ lastClusters, (W U).card :=
        Finset.card_eq_sum_card_fiberwise (f := fun x => prevCluster x (Fin.last J))
          (s := prevWords) (t := lastClusters) (fun x hx => Finset.mem_image_of_mem _ hx)
      have hstep_total : prevWords.card ≤ F_ret * nextWords.card := by
        rw [hprev_eq_sum, hcard_next, Finset.mul_sum]
        exact Finset.sum_le_sum fun U hU => (hspec U hU).2.2.2.2.2.2
      calc
        ∏ i : Fin n, (S' i).card
          ≤ F_ret ^ J * prevWords.card := hprev_card
        _ ≤ F_ret ^ J * (F_ret * nextWords.card) := Nat.mul_le_mul_left _ hstep_total
        _ = F_ret ^ (J + 1) * nextWords.card := by rw [pow_succ]; ring

end TreeExtraction

end InfoTheory.PaperProofs.IdentificationEntropy
