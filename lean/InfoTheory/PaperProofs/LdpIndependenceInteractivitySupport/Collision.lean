import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Marginals

/-!
# Layer-Cake Collision and Small-`g` Greedy-Pairing Bounds (Lemma 5)

Formalizes Lemma 5 of the manuscript:
There exist universal constants `K₁ ≥ 10^6`, `c₂ > 0`, and `c > 0` such that for every `k ≥ K₁`
and `h(k) ≤ F ≤ 100 √k`:
1. `R(k, α) ≥ c₂ / (k g)`;
2. If in addition `g ≤ c √(√k)`, then `R(k, α) ≥ 1 / (10 k)`.

The layer-cake integral is implemented as an exact finite telescoping sum over the sorted
distinct values of each column of `W'`, avoiding any MeasureTheory overhead.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Elementary Helpers: Finite Layer-Cake Identity & Hypergeometric Collision Bound -/

private lemma sum_inter_add_sum_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ) :
    (∑ x ∈ A ∩ B, f x) + (∑ x ∈ A \ B, f x) = ∑ x ∈ A, f x := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [← Finset.sum_union hdisj, hunion]

private lemma fin_sum_sub_telescope :
    ∀ {M : ℕ} (v : Fin (M + 1) → ℝ),
      ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) = v (Fin.last M) - v 0
  | 0, v => by simp
  | M + 1, v => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub_telescope (fun j : Fin (M + 1) => v j.castSucc)
    have h1 : ∑ ℓ : Fin M, (v ℓ.castSucc.succ - v ℓ.castSucc.castSucc) =
        v (Fin.last M).castSucc - v 0 := ih
    rw [h1]
    have hlast : (Fin.last M).succ = Fin.last (M + 1) := rfl
    rw [hlast]; ring

private lemma mul_choose_eq_choose_pred :
    ∀ {n r : ℕ}, 1 ≤ n → 1 ≤ r → r * Nat.choose n r = n * Nat.choose (n - 1) (r - 1) := by
  intro n r hn hr
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  clear hn hr
  induction n' generalizing r' with
  | zero =>
    cases r' with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ m ih =>
    cases r' with
    | zero => simp
    | succ k =>
      have hc := Nat.choose_succ_succ m k
      have ha := ih (r' := k)
      have hb := ih (r' := k + 1)
      rw [Nat.choose_succ_succ (m + 1) (k + 1)]
      nlinarith only [hc, ha, hb]

/-- Exact finite layer-cake identity for a vector `x : Fin m → ℝ` bounded in `[0, t]`:
    Using the sorted breakpoints `v 0 ≤ v 1 ≤ ... ≤ v m` (with `v 0 = 0`, `v m = t` or
    adding `0` and `t`), for any subset `S ⊆ Fin m`:
    - `∑ i ∈ S, x i = ∑ ℓ, Δ ℓ * |{i ∈ S | x i ≥ v_{ℓ+1}}|`
    - `max_{i ∈ S} x i = ∑ ℓ, Δ ℓ * 1_{|{i ∈ S | x i ≥ v_{ℓ+1}}| ≥ 1}`
    Here we state it directly on a `Fin (m + 1)`-indexed sorted breakpoint list `v` with
    `v 0 = 0`, `v (m + 1) = t`, containing all values `x i`. -/
lemma finite_layer_cake_sum {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) {t : ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ t)
    {M : ℕ} (v : Fin (M + 1) → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v)
    (hmem : ∀ i ∈ S, ∃ r : Fin (M + 1), v r = x i) :
    ∑ i ∈ S, x i =
      ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) *
        ((S.filter (fun i => v ℓ.succ ≤ x i)).card : ℝ) := by
  have hpt (i : α) (hi : i ∈ S) :
      x i = ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) * (if v ℓ.succ ≤ x i then (1 : ℝ) else 0) := by
    obtain ⟨r, hr⟩ := hmem i hi
    -- Let r* be the largest index with v r* = x i, or simply notice v ℓ.succ ≤ v r ↔ v ℓ.succ ≤ v r
    -- Actually, telescope ∑_{ℓ : v ℓ.succ ≤ v r} (v ℓ.succ - v ℓ.castSucc) = v r - v 0!
    -- Wait: if v has ties, v ℓ.succ = v ℓ.castSucc = x i contributes 0 anyway!
    -- So we can telescope by induction on M!
    have htele : ∀ (N : ℕ) (w : Fin (N + 1) → ℝ), w 0 = 0 → Monotone w →
        ∀ (y : ℝ), (∃ q : Fin (N + 1), w q = y) →
        y = ∑ ℓ : Fin N, (w ℓ.succ - w ℓ.castSucc) * (if w ℓ.succ ≤ y then (1 : ℝ) else 0) := by
      intro N
      induction N with
      | zero =>
        intro w hw0 _ y ⟨q, hq⟩
        have : q = 0 := Fin.eq_zero q
        subst this; simp [hw0, ← hq]
      | succ N ih =>
        intro w hw0 hw_mono y ⟨q, hq⟩
        rw [Fin.sum_univ_castSucc]
        let w' : Fin (N + 1) → ℝ := fun j => w j.castSucc
        have hw'0 : w' 0 = 0 := hw0
        have hw'_mono : Monotone w' := fun a b hab => hw_mono (Fin.castSucc_le_castSucc_iff.mpr hab)
        by_cases hlast : w (Fin.last (N + 1)) ≤ y
        · -- Then y = w (Fin.last (N + 1)) since y = w q ≤ w (Fin.last (N + 1))
          have hy_eq : y = w (Fin.last (N + 1)) := le_antisymm (hq ▸ hw_mono (Fin.le_last q)) hlast
          have hih := ih w' hw'0 hw'_mono (w (Fin.last N).castSucc) ⟨Fin.last N, rfl⟩
          -- For every ℓ : Fin N, w' ℓ.succ ≤ w' (Fin.last N) ≤ y, so the if-condition is true for both
          have hsum_eq : ∑ ℓ : Fin N,
                (w ℓ.castSucc.succ - w ℓ.castSucc.castSucc) *
                  (if w ℓ.castSucc.succ ≤ y then (1 : ℝ) else 0) =
              ∑ ℓ : Fin N,
                (w' ℓ.succ - w' ℓ.castSucc) *
                  (if w' ℓ.succ ≤ w (Fin.last N).castSucc then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have h1 : w ℓ.castSucc.succ = w' ℓ.succ := rfl
            have h2 : w ℓ.castSucc.castSucc = w' ℓ.castSucc := rfl
            have hle1 : w' ℓ.succ ≤ w (Fin.last N).castSucc :=
              hw'_mono (Fin.le_last ℓ.succ)
            have hle2 : w' ℓ.succ ≤ y := hle1.trans (hw_mono (Fin.le_last _) |>.trans hlast)
            rw [h1, h2, if_pos hle2, if_pos hle1]
          have hlast_eq : (Fin.last N).succ = Fin.last (N + 1) := rfl
          rw [hlast_eq, hsum_eq, ← hih, if_pos hlast, hy_eq]; ring
        · -- y < w (Fin.last (N + 1)), so q ≠ Fin.last (N + 1), hence q = q'.castSucc
          have hq_lt : q.1 < N + 1 := by
            by_contra hge
            have hq_eq : q = Fin.last (N + 1) := Fin.ext (by have := q.2; simp [Fin.last]; omega)
            exact hlast (hq_eq ▸ hq ▸ le_rfl)
          let q' : Fin (N + 1) := ⟨q.1, hq_lt⟩
          have hq'_eq : w' q' = y := hq
          have hih := ih w' hw'0 hw'_mono y ⟨q', hq'_eq⟩
          have hlast_eq : (Fin.last N).succ = Fin.last (N + 1) := rfl
          rw [hlast_eq, if_neg hlast, mul_zero, add_zero]
          exact hih
    exact htele M v hv0 hv_mono (x i) ⟨r, hr⟩
  calc ∑ i ∈ S, x i
      = ∑ i ∈ S, ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) * (if v ℓ.succ ≤ x i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl hpt
    _ = ∑ ℓ : Fin M, ∑ i ∈ S, (v ℓ.succ - v ℓ.castSucc) * (if v ℓ.succ ≤ x i then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) *
          ((S.filter (fun i => v ℓ.succ ≤ x i)).card : ℝ) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact finite layer-cake identity for the maximum `max_{i ∈ S} x i` on a nonempty `S`. -/
lemma finite_layer_cake_max {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (x : α → ℝ) {t : ℝ} (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ t)
    {M : ℕ} (v : Fin (M + 1) → ℝ) (hv0 : v 0 = 0) (hv_mono : Monotone v)
    (hmem : ∀ i ∈ S, ∃ r : Fin (M + 1), v r = x i) :
    S.sup' hS x =
      ∑ ℓ : Fin M, (v ℓ.succ - v ℓ.castSucc) *
        (if 1 ≤ (S.filter (fun i => v ℓ.succ ≤ x i)).card then (1 : ℝ) else 0) := by
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S x hS
  have hsup_eq : S.sup' hS x = x i₀ :=
    le_antisymm (Finset.sup'_le hS x hi₀_max) (Finset.le_sup' x hi₀S)
  rw [hsup_eq]
  have h1 := finite_layer_cake_sum {i₀} x (fun i hi => hx i (Finset.mem_singleton.mp hi ▸ hi₀S))
    v hv0 hv_mono (fun i hi => hmem i (Finset.mem_singleton.mp hi ▸ hi₀S))
  simp only [Finset.sum_singleton] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  by_cases hle : v ℓ.succ ≤ x i₀
  · have hpos : 1 ≤ (S.filter (fun i => v ℓ.succ ≤ x i)).card :=
      Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀S, hle⟩⟩
    have hsing : ({i₀} : Finset α).filter (fun i => v ℓ.succ ≤ x i) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hle⟩⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one, if_pos hpos]
  · have hzero : (S.filter (fun i => v ℓ.succ ≤ x i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hvi
      exact hle (hvi.trans (hi₀_max i hi))
    have hsing : ({i₀} : Finset α).filter (fun i => v ℓ.succ ≤ x i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi; rw [Finset.mem_singleton.mp hi]; exact hle
    rw [hsing, Finset.card_empty, Nat.cast_zero, if_neg (by omega)]

/-- Existence of a sorted breakpoint vector `v : Fin (k + 2) → ℝ` with `v 0 = 0`,
    `v (k + 1) = t`, `Monotone v`, and containing all values `x i` for `i : Fin k`
    whenever `∀ i, 0 ≤ x i ∧ x i ≤ t`. -/
lemma exists_sorted_breakpoints {k : ℕ} (x : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ i : Fin k, 0 ≤ x i ∧ x i ≤ t) :
    ∃ v : Fin (k + 2) → ℝ, v 0 = 0 ∧ v (Fin.last (k + 1)) = t ∧ Monotone v ∧
      ∀ i : Fin k, ∃ r : Fin (k + 2), v r = x i := by
  let raw : Fin (k + 2) → ℝ := fun idx =>
    if h0 : idx.1 = 0 then 0
    else if hk : idx.1 ≤ k then x ⟨idx.1 - 1, by omega⟩
    else t
  let σ : Equiv.Perm (Fin (k + 2)) := Tuple.sort raw
  let v : Fin (k + 2) → ℝ := raw ∘ σ
  have hv_mono : Monotone v := Tuple.monotone_sort raw
  have hraw_bd (idx : Fin (k + 2)) : 0 ≤ raw idx ∧ raw idx ≤ t := by
    dsimp [raw]
    split_ifs with h0 hk
    · exact ⟨le_rfl, ht⟩
    · exact hx ⟨idx.1 - 1, by omega⟩
    · exact ⟨ht, le_rfl⟩
  have hv0 : v 0 = 0 := by
    have hle : v 0 ≤ raw 0 := by
      have : v 0 ≤ v (σ.symm 0) := hv_mono (Fin.zero_le _)
      simpa [v] using this
    exact le_antisymm (by simpa [raw] using hle) (hraw_bd (σ 0)).1
  have hvlast : v (Fin.last (k + 1)) = t := by
    have hge : raw (Fin.last (k + 1)) ≤ v (Fin.last (k + 1)) := by
      have : v (σ.symm (Fin.last (k + 1))) ≤ v (Fin.last (k + 1)) := hv_mono (Fin.le_last _)
      simpa [v] using this
    have hraw_last : raw (Fin.last (k + 1)) = t := by
      simp [raw, Fin.last]
    exact le_antisymm (hraw_bd (σ (Fin.last (k + 1)))).2 (hraw_last ▸ hge)
  refine ⟨v, hv0, hvlast, hv_mono, fun i => ?_⟩
  let idx : Fin (k + 2) := ⟨i.1 + 1, by omega⟩
  refine ⟨σ.symm idx, ?_⟩
  have hraw_idx : raw idx = x i := by
    simp only [raw, idx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      show i.1 + 1 ≤ k by omega, Nat.add_sub_cancel, Fin.eta]
  simpa [v] using hraw_idx

/-- Hypergeometric ratio bound:
    `((G₀ - b).choose m : ℝ) / ((G₀ - 1).choose m : ℝ) ≤ (1 - (b - 1) / G₀) ^ m`
    for `1 ≤ b ≤ G₀` and `m ≤ G₀ - 1`. -/
lemma choose_ratio_le_pow {G₀ b m : ℕ} (hb1 : 1 ≤ b) (hbG : b ≤ G₀) (hm : m ≤ G₀ - 1) :
    ((Nat.choose (G₀ - b) m : ℝ) / (Nat.choose (G₀ - 1) m : ℝ)) ≤
      (1 - ((b : ℝ) - 1) / (G₀ : ℝ)) ^ m := by
  have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nn : 0 ≤ 1 - ((b : ℝ) - 1) / (G₀ : ℝ) := by
    rw [sub_nonneg, div_le_one hG0_pos]
    have : (b : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hbG
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ G₀ - 1 := by omega
    have hih := ih hm_le
    by_cases hgt : G₀ - b < m + 1
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_div]
      exact pow_nonneg hbase_nn _
    · push Not at hgt
      have hch_pos : (0 : ℝ) < (Nat.choose (G₀ - 1) (m + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hchm_pos : (0 : ℝ) < (Nat.choose (G₀ - 1) m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      -- Identity: (m + 1) * choose n (m + 1) = (n - m) * choose n m
      have hrec1 : ((m + 1 : ℕ) : ℝ) * (Nat.choose (G₀ - b) (m + 1) : ℝ) =
          (((G₀ - b) - m : ℕ) : ℝ) * (Nat.choose (G₀ - b) m : ℝ) := by
        have hnat : Nat.choose (G₀ - b) (m + 1) * (m + 1) =
            Nat.choose (G₀ - b) m * (G₀ - b - m) := by
          have := Nat.choose_succ_right_eq (G₀ - b) m
          linarith
        have hcast : ((Nat.choose (G₀ - b) (m + 1) * (m + 1) : ℕ) : ℝ) =
            ((Nat.choose (G₀ - b) m * (G₀ - b - m) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul] at hcast; linarith
      have hrec2 : ((m + 1 : ℕ) : ℝ) * (Nat.choose (G₀ - 1) (m + 1) : ℝ) =
          (((G₀ - 1) - m : ℕ) : ℝ) * (Nat.choose (G₀ - 1) m : ℝ) := by
        have hnat : Nat.choose (G₀ - 1) (m + 1) * (m + 1) =
            Nat.choose (G₀ - 1) m * (G₀ - 1 - m) := by
          have := Nat.choose_succ_right_eq (G₀ - 1) m
          linarith
        have hcast : ((Nat.choose (G₀ - 1) (m + 1) * (m + 1) : ℕ) : ℝ) =
            ((Nat.choose (G₀ - 1) m * (G₀ - 1 - m) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul] at hcast; linarith
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hden_pos : (0 : ℝ) < (((G₀ - 1) - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrat : (Nat.choose (G₀ - b) (m + 1) : ℝ) / (Nat.choose (G₀ - 1) (m + 1) : ℝ) =
          ((((G₀ - b) - m : ℕ) : ℝ) / (((G₀ - 1) - m : ℕ) : ℝ)) *
            ((Nat.choose (G₀ - b) m : ℝ) / (Nat.choose (G₀ - 1) m : ℝ)) := by
        field_simp [hch_pos.ne', hchm_pos.ne', hden_pos.ne']
        nlinarith [hrec1, hrec2, hm1_pos]
      have hstep : (((G₀ - b) - m : ℕ) : ℝ) / (((G₀ - 1) - m : ℕ) : ℝ) ≤
          1 - ((b : ℝ) - 1) / (G₀ : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        have hc1 : (((G₀ - b) - m : ℕ) : ℝ) = (G₀ : ℝ) - (b : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        have hc2 : (((G₀ - 1) - m : ℕ) : ℝ) = (G₀ : ℝ) - 1 - (m : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [hc1, hc2]
        have h1 : (1 - ((b : ℝ) - 1) / (G₀ : ℝ)) * ((G₀ : ℝ) - 1 - (m : ℝ)) -
            ((G₀ : ℝ) - (b : ℝ) - (m : ℝ)) =
            (((b : ℝ) - 1) * (1 + (m : ℝ))) / (G₀ : ℝ) := by
          field_simp [hG0_pos.ne']; ring
        have hnn : 0 ≤ (((b : ℝ) - 1) * (1 + (m : ℝ))) / (G₀ : ℝ) := by
          apply div_nonneg (mul_nonneg _ (by positivity)) hG0_pos.le
          have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
          linarith
        linarith
      rw [hrat, pow_succ']
      exact mul_le_mul hstep hih (by positivity) hbase_nn

/-- Elementary inequality `1 - exp(-x) ≥ (1 / 2) * min 1 x` for all `x ≥ 0`. -/
lemma one_sub_exp_neg_ge_half_min {x : ℝ} (hx : 0 ≤ x) :
    (1 / 2 : ℝ) * min 1 x ≤ 1 - Real.exp (-x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) hexp
  have hfrac : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [show (1 : ℝ) + x ≠ 0 by linarith]; ring
    linarith
  have hmin : (1 / 2 : ℝ) * min 1 x ≤ x / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]
    rcases le_total 1 x with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]; nlinarith
  exact hmin.trans hfrac

/-- Uniform `r`-subset collision expectation bound:
    For `Good` of size `G₀`, `B ⊆ Good` of size `b ≥ 2`, and `2 ≤ r ≤ G₀`:
    `(1 / choose G₀ r) * ∑_{S ∈ Good.powersetCard r} ((S ∩ B).card - 1 : ℕ) ≥
      (b * r / (4 * G₀)) * min 1 ((r - 1) * (b - 1) / G₀)`. -/
lemma hypergeom_collision_expectation {α : Type*} [DecidableEq α]
    (Good B : Finset α) (hBG : B ⊆ Good) {r : ℕ} (hr2 : 2 ≤ r) (hrG : r ≤ Good.card)
    (hb2 : 2 ≤ B.card) :
    ((B.card : ℝ) * (r : ℝ) / (4 * (Good.card : ℝ))) *
        min 1 (((r : ℝ) - 1) * ((B.card : ℝ) - 1) / (Good.card : ℝ)) ≤
      (1 / (Nat.choose Good.card r : ℝ)) *
        ∑ S ∈ Good.powersetCard r, (((S ∩ B).card - 1 : ℕ) : ℝ) := by
  set G₀ := Good.card
  set b := B.card
  have hbG : b ≤ G₀ := Finset.card_le_card hBG
  have hG0_pos : (0 : ℝ) < (G₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose G₀ r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrG)
  -- Step 1: (N - 1)_+ ≥ (1/2) * N * 1_{N ≥ 2}
  have hhalf : (1 / 2 : ℝ) * ∑ S ∈ Good.powersetCard r,
        (if 2 ≤ (S ∩ B).card then ((S ∩ B).card : ℝ) else 0) ≤
      ∑ S ∈ Good.powersetCard r, (((S ∩ B).card - 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases h2 : 2 ≤ (S ∩ B).card
    · rw [if_pos h2, Nat.cast_sub (by omega : 1 ≤ (S ∩ B).card), Nat.cast_one]
      have : (2 : ℝ) ≤ ((S ∩ B).card : ℝ) := by exact_mod_cast h2
      linarith
    · rw [if_neg h2, mul_zero]; positivity
  -- Step 2: Double counting ∑_S |S ∩ B| * 1_{|S ∩ B| ≥ 2} = b * (choose (G₀ - 1) (r - 1) - choose (G₀ - b) (r - 1))
  have hcount : ∑ S ∈ Good.powersetCard r, (if 2 ≤ (S ∩ B).card then ((S ∩ B).card : ℝ) else 0) =
      (b : ℝ) * ((Nat.choose (G₀ - 1) (r - 1) : ℝ) - (Nat.choose (G₀ - b) (r - 1) : ℝ)) := by
    have hrew : ∑ S ∈ Good.powersetCard r, (if 2 ≤ (S ∩ B).card then ((S ∩ B).card : ℝ) else 0) =
        ∑ S ∈ Good.powersetCard r, ∑ i ∈ B,
          if i ∈ S ∧ 2 ≤ (S ∩ B).card then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h2 : 2 ≤ (S ∩ B).card
      · rw [if_pos h2]
        have hf : B.filter (fun i => i ∈ S ∧ 2 ≤ (S ∩ B).card) = S ∩ B := by
          ext i; simp [Finset.mem_filter, Finset.mem_inter, h2, and_comm]
        rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      · rw [if_neg h2]
        exact (Finset.sum_eq_zero fun i _ => if_neg (fun h => h2 h.2)).symm
    rw [hrew, Finset.sum_comm]
    have hper_i (i : α) (hi : i ∈ B) :
        ∑ S ∈ Good.powersetCard r, (if i ∈ S ∧ 2 ≤ (S ∩ B).card then (1 : ℝ) else 0) =
          (Nat.choose (G₀ - 1) (r - 1) : ℝ) - (Nat.choose (G₀ - b) (r - 1) : ℝ) := by
      have hiG : i ∈ Good := hBG hi
      let A1 := (Good.powersetCard r).filter (fun S => i ∈ S)
      let A2 := (Good.powersetCard r).filter (fun S => i ∈ S ∧ (S ∩ B).card = 1)
      let A3 := (Good.powersetCard r).filter (fun S => i ∈ S ∧ 2 ≤ (S ∩ B).card)
      have hdisj : Disjoint A2 A3 := by
        rw [Finset.disjoint_left]; intro S h2 h3
        have := (Finset.mem_filter.mp h2).2.2
        have := (Finset.mem_filter.mp h3).2.2
        omega
      have hunion : A2 ∪ A3 = A1 := by
        ext S
        simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter]
        constructor
        · rintro (⟨hS, hiS, _⟩ | ⟨hS, hiS, _⟩) <;> exact ⟨hS, hiS⟩
        · rintro ⟨hS, hiS⟩
          have hpos : 1 ≤ (S ∩ B).card := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiS, hi⟩⟩
          by_cases h1 : (S ∩ B).card = 1
          · exact Or.inl ⟨hS, hiS, h1⟩
          · exact Or.inr ⟨hS, hiS, by omega⟩
      have hcard1 : A1.card = Nat.choose (G₀ - 1) (r - 1) := by
        have hbij : A1 = ((Good.erase i).powersetCard (r - 1)).image (insert i) := by
          ext S
          simp only [A1, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨⟨hSG, hScard⟩, hiS⟩
            refine ⟨S.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiS⟩
            · exact Finset.erase_subset_erase i hSG
            · rw [Finset.card_erase_of_mem hiS, hScard]
          · rintro ⟨T, ⟨hTG, hTcard⟩, rfl⟩
            have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTG h)).1 rfl
            refine ⟨⟨Finset.insert_subset hiG (hTG.trans (Finset.erase_subset _ _)), ?_⟩,
              Finset.mem_insert_self i T⟩
            rw [Finset.card_insert_of_notMem hiT, hTcard]; omega
        rw [hbij, Finset.card_image_of_injOn]
        · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hiG]
        · intro T₁ hT₁ T₂ hT₂ heq
          have hi₁ : i ∉ T₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
          have hi₂ : i ∉ T₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
          have h1 := congrArg (fun S => S.erase i) heq
          simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
      have hcard2 : A2.card = Nat.choose (G₀ - b) (r - 1) := by
        have hbij : A2 = ((Good \ B).powersetCard (r - 1)).image (insert i) := by
          ext S
          simp only [A2, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
          constructor
          · rintro ⟨⟨hSG, hScard⟩, hiS, hSB1⟩
            refine ⟨S.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiS⟩
            · intro x hx
              have hxS := Finset.mem_of_mem_erase hx
              have hxne := Finset.ne_of_mem_erase hx
              refine Finset.mem_sdiff.mpr ⟨hSG hxS, fun hxB => ?_⟩
              have hsub : {i, x} ⊆ S ∩ B := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hy2
                · exact Finset.mem_inter.mpr ⟨hiS, hi⟩
                · rw [Finset.mem_singleton.mp hy2]; exact Finset.mem_inter.mpr ⟨hxS, hxB⟩
              have h2 := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hxne)] at h2
              omega
            · rw [Finset.card_erase_of_mem hiS, hScard]
          · rintro ⟨T, ⟨hTGB, hTcard⟩, rfl⟩
            have hiT : i ∉ T := fun h => (Finset.mem_sdiff.mp (hTGB h)).2 hi
            have hTB : Disjoint T B := by
              rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_sdiff.mp (hTGB hx)).2
            refine ⟨⟨Finset.insert_subset hiG (hTGB.trans Finset.sdiff_subset), ?_⟩,
              Finset.mem_insert_self i T, ?_⟩
            · rw [Finset.card_insert_of_notMem hiT, hTcard]; omega
            · have hinter : insert i T ∩ B = {i} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hxT, hxB⟩
                  · rfl
                  · exact absurd hxB (Finset.disjoint_left.mp hTB hxT)
                · rintro rfl; exact ⟨Or.inl rfl, hi⟩
              rw [hinter, Finset.card_singleton]
        rw [hbij, Finset.card_image_of_injOn]
        · rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hBG]
        · intro T₁ hT₁ T₂ hT₂ heq
          have hi₁ : i ∉ T₁ := fun h => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).2 hi
          have hi₂ : i ∉ T₂ := fun h => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).2 hi
          have h1 := congrArg (fun S => S.erase i) heq
          simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
      have hcard3 : A2.card + A3.card = A1.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hsum3 : ∑ S ∈ Good.powersetCard r, (if i ∈ S ∧ 2 ≤ (S ∩ B).card then (1 : ℝ) else 0) =
          (A3.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum3]
      have hcast : (A2.card : ℝ) + (A3.card : ℝ) = (A1.card : ℝ) := by exact_mod_cast hcard3
      rw [hcard1, hcard2] at hcast; linarith
    rw [Finset.sum_congr rfl hper_i, Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Divide by choose G₀ r = (G₀ / r) * choose (G₀ - 1) (r - 1) and apply ratio + exp bounds
  have hch_rel : (r : ℝ) * (Nat.choose G₀ r : ℝ) = (G₀ : ℝ) * (Nat.choose (G₀ - 1) (r - 1) : ℝ) := by
    exact_mod_cast mul_choose_eq_choose_pred (by omega) (by omega)
  have hch1_pos : (0 : ℝ) < (Nat.choose (G₀ - 1) (r - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hrat_le : (Nat.choose (G₀ - b) (r - 1) : ℝ) / (Nat.choose (G₀ - 1) (r - 1) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ))) := by
    have h1 := choose_ratio_le_pow (G₀ := G₀) (b := b) (m := r - 1) (by omega) hbG (by omega)
    have h2 : (1 - ((b : ℝ) - 1) / (G₀ : ℝ)) ^ (r - 1) ≤
        Real.exp (-(((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ))) := by
      have hstep : 1 - ((b : ℝ) - 1) / (G₀ : ℝ) ≤ Real.exp (-(((b : ℝ) - 1) / (G₀ : ℝ))) := by
        linarith [Real.add_one_le_exp (-(((b : ℝ) - 1) / (G₀ : ℝ)))]
      have hnn : 0 ≤ 1 - ((b : ℝ) - 1) / (G₀ : ℝ) := by
        rw [sub_nonneg, div_le_one hG0_pos]
        have : (b : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hbG
        linarith
      calc (1 - ((b : ℝ) - 1) / (G₀ : ℝ)) ^ (r - 1)
          ≤ (Real.exp (-(((b : ℝ) - 1) / (G₀ : ℝ)))) ^ (r - 1) :=
            pow_le_pow_left₀ hnn hstep (r - 1)
        _ = Real.exp (((r - 1 : ℕ) : ℝ) * (-(((b : ℝ) - 1) / (G₀ : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ))) := by
            congr 1; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
    exact h1.trans h2
  have hx_nn : 0 ≤ ((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ) := by
    apply div_nonneg (mul_nonneg _ _) hG0_pos.le
    · have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    · have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      linarith
  have h1sub : (1 / 2 : ℝ) * min 1 (((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ)) ≤
      1 - (Nat.choose (G₀ - b) (r - 1) : ℝ) / (Nat.choose (G₀ - 1) (r - 1) : ℝ) :=
    (one_sub_exp_neg_ge_half_min hx_nn).trans (by linarith)
  have hcomb : (1 / (Nat.choose G₀ r : ℝ)) *
        ((1 / 2 : ℝ) * ((b : ℝ) * ((Nat.choose (G₀ - 1) (r - 1) : ℝ) - (Nat.choose (G₀ - b) (r - 1) : ℝ)))) =
      ((b : ℝ) * (r : ℝ) / (2 * (G₀ : ℝ))) *
        (1 - (Nat.choose (G₀ - b) (r - 1) : ℝ) / (Nat.choose (G₀ - 1) (r - 1) : ℝ)) := by
    have hch_eq : (Nat.choose (G₀ - 1) (r - 1) : ℝ) / (Nat.choose G₀ r : ℝ) = (r : ℝ) / (G₀ : ℝ) := by
      rw [div_eq_div_iff hch_pos.ne' hG0_pos.ne']; linarith
    field_simp [hch_pos.ne', hch1_pos.ne', hG0_pos.ne']
    nlinarith [hch_rel]
  calc ((b : ℝ) * (r : ℝ) / (4 * (G₀ : ℝ))) *
        min 1 (((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ))
      = ((b : ℝ) * (r : ℝ) / (2 * (G₀ : ℝ))) *
          ((1 / 2 : ℝ) * min 1 (((r : ℝ) - 1) * ((b : ℝ) - 1) / (G₀ : ℝ))) := by ring
    _ ≤ ((b : ℝ) * (r : ℝ) / (2 * (G₀ : ℝ))) *
          (1 - (Nat.choose (G₀ - b) (r - 1) : ℝ) / (Nat.choose (G₀ - 1) (r - 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1sub (by positivity)
    _ = (1 / (Nat.choose G₀ r : ℝ)) *
          ((1 / 2 : ℝ) * ((b : ℝ) * ((Nat.choose (G₀ - 1) (r - 1) : ℝ) - (Nat.choose (G₀ - b) (r - 1) : ℝ)))) :=
        hcomb.symm
    _ ≤ (1 / (Nat.choose G₀ r : ℝ)) * ∑ S ∈ Good.powersetCard r, (((S ∩ B).card - 1 : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← hcount]; exact hhalf

/-- Greedy disjoint-pair extraction lemma for Part 2 of Lemma 5:
    Given `R ⊆ Fin k` and a bipartite edge set `E : Finset (Fin k × Fin k)`,
    there exists a list `pairs : List (Fin k × Fin k × Fin k)` such that:
    - every `(a, b, j) ∈ pairs` satisfies `a ∈ R`, `b ∈ R`, `a ≠ b`, `(a, j) ∈ E`, `(b, j) ∈ E`;
    - the `2 * pairs.length` row endpoints are all distinct (captured as `used.card = 2 * pairs.length`
      with `used ⊆ R`);
    - on `R \ used`, every column `j : Fin k` has at most `1` row `i ∈ R \ used` with `(i, j) ∈ E`. -/
lemma greedy_disjoint_pairs {k : ℕ} (E : Finset (Fin k × Fin k)) :
    ∀ (R : Finset (Fin k)),
      ∃ (pairs : List (Fin k × Fin k × Fin k)) (used : Finset (Fin k)),
        used ⊆ R ∧
        used.card = 2 * pairs.length ∧
        (∀ p ∈ pairs, p.1 ∈ used ∧ p.2.1 ∈ used ∧ p.1 ≠ p.2.1 ∧
          (p.1, p.2.2) ∈ E ∧ (p.2.1, p.2.2) ∈ E) ∧
        (∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2.1 ∧ p.2.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1) ∧
        pairs.Nodup ∧
        (∀ j : Fin k, ((R \ used).filter (fun i => (i, j) ∈ E)).card ≤ 1) := by
  classical
  intro R
  -- Strong induction on R.card
  suffices h : ∀ n (R : Finset (Fin k)), R.card ≤ n →
      ∃ (pairs : List (Fin k × Fin k × Fin k)) (used : Finset (Fin k)),
        used ⊆ R ∧
        used.card = 2 * pairs.length ∧
        (∀ p ∈ pairs, p.1 ∈ used ∧ p.2.1 ∈ used ∧ p.1 ≠ p.2.1 ∧
          (p.1, p.2.2) ∈ E ∧ (p.2.1, p.2.2) ∈ E) ∧
        (∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2.1 ∧ p.2.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1) ∧
        pairs.Nodup ∧
        (∀ j : Fin k, ((R \ used).filter (fun i => (i, j) ∈ E)).card ≤ 1) by
    exact h R.card R le_rfl
  intro n
  induction n with
  | zero =>
    intro R hR
    have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
    subst hRe
    exact ⟨[], ∅, Finset.Subset.refl _, by simp, by simp, by simp, List.nodup_nil, fun j => by simp⟩
  | succ n ih =>
    intro R hR
    by_cases hex : ∃ (a b j : Fin k), a ∈ R ∧ b ∈ R ∧ a ≠ b ∧ (a, j) ∈ E ∧ (b, j) ∈ E
    · obtain ⟨a, b, j, haR, hbR, hab, haE, hbE⟩ := hex
      let R' := (R.erase a).erase b
      have hR'_card : R'.card ≤ n := by
        have hb' : b ∈ R.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hbR⟩
        have hc1 : (R.erase a).card = R.card - 1 := Finset.card_erase_of_mem haR
        have hc2 : R'.card = (R.erase a).card - 1 := Finset.card_erase_of_mem hb'
        have hpos : 2 ≤ R.card := by
          have hsub : ({a, b} : Finset (Fin k)) ⊆ R := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact haR
            · rw [Finset.mem_singleton.mp hx2]; exact hbR
          have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; exact this
        omega
      obtain ⟨pairs, used, hsub, hcard, hmem, hdisj, hnodup, hrem⟩ := ih R' hR'_card
      have ha_not : a ∉ used := fun h =>
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hsub h))).1 rfl
      have hb_not : b ∉ used := fun h =>
        (Finset.mem_erase.mp (hsub h)).1 rfl
      let used' := insert a (insert b used)
      have hsub' : used' ⊆ R := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haR
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact hbR
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hsub hx2))
      have hcard' : used'.card = 2 * ((a, b, j) :: pairs).length := by
        have ha_not2 : a ∉ insert b used := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hab, ha_not⟩
        rw [Finset.card_insert_of_notMem ha_not2, Finset.card_insert_of_notMem hb_not, hcard]
        simp; omega
      have hnotmem : (a, b, j) ∉ pairs := fun h => ha_not (hmem _ h).1
      have hsdiff : R \ used' = R' \ used := by
        ext x
        simp only [Finset.mem_sdiff, used', R', Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      refine ⟨(a, b, j) :: pairs, used', hsub', hcard', ?_, ?_, List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            hab, haE, hbE⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hmem p hp'
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1),
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h2), h3, h4, h5⟩
      · intro p hp q hq hpq
        rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd rfl hpq
        · obtain ⟨h1, h2, _, _, _⟩ := hmem q hq'
          exact ⟨fun h => ha_not (by dsimp only at h; rw [h]; exact h1),
            fun h => ha_not (by dsimp only at h; rw [h]; exact h2),
            fun h => hb_not (by dsimp only at h; rw [h]; exact h1),
            fun h => hb_not (by dsimp only at h; rw [h]; exact h2)⟩
        · obtain ⟨h1, h2, _, _, _⟩ := hmem p hp'
          exact ⟨fun h => ha_not (by dsimp only at h; rw [← h]; exact h1),
            fun h => hb_not (by dsimp only at h; rw [← h]; exact h1),
            fun h => ha_not (by dsimp only at h; rw [← h]; exact h2),
            fun h => hb_not (by dsimp only at h; rw [← h]; exact h2)⟩
        · exact hdisj p hp' q hq' hpq
      · intro j'; rw [hsdiff]; exact hrem j'
    · push Not at hex
      refine ⟨[], ∅, Finset.empty_subset R, by simp, by simp, by simp, List.nodup_nil, ?_⟩
      intro j
      rw [Finset.sdiff_empty, Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact hex a b j ha'.1 hb'.1 hab ha'.2 hb'.2

/-! ### Main Theorem: Lemma 5 (Layer-Cake Collision & Small-`g` Greedy Pairing) -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 5 (Layer-Cake Collision and Small-`g` Greedy-Pairing Bounds)**:
    For `K₁ = 10^42 ≥ 10^6`, `c₂ = 1 / 50000000`, `c = 1 / 20000`, every `k ≥ K₁`,
    and every `α` with `h(k) ≤ F(k, α) ≤ 100 √k`:
    1. `c₂ / (k * g(k, α)) ≤ R(k, α)`;
    2. If `g(k, α) ≤ c * √(√k)`, then `1 / (10 * k) ≤ R(k, α)`. -/
theorem layer_cake_collision_and_greedy_pairing :
    ∃ (K₁ : ℕ) (c₂ c : ℝ),
      1000000 ≤ K₁ ∧ 0 < c₂ ∧ 0 < c ∧
      ∀ {k : ℕ} {α : ℝ}, K₁ ≤ k → hParam k ≤ FParam k α → FParam k α ≤ 100 * Real.sqrt k →
        (c₂ / ((k : ℝ) * gParam k α) ≤ variationalK k α) ∧
        (gParam k α ≤ c * Real.sqrt (Real.sqrt k) → 1 / (10 * (k : ℝ)) ≤ variationalK k α) := by
  refine ⟨10 ^ 52, 1 / 50000000, 1 / 20000, by norm_num, by norm_num, by norm_num, ?_⟩
  intro k α hk hF_lo hF_hi
  have hk106 : 1000000 ≤ k := le_trans (by norm_num) hk
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  have hk42 : (10 ^ 52 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set s : ℝ := Real.sqrt k
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hkR
  have hsk : s ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hs21 : (10 ^ 26 : ℝ) ≤ s := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 26)]
    exact Real.sqrt_le_sqrt (by linarith)
  set F : ℝ := FParam k α
  set g : ℝ := gParam k α
  have hF_gt_s : s < F + 1 := by
    have h1 := hParam_ge_sqrt_sub_quarter k
    linarith
  have hF_pos : 0 < F := by linarith
  have hg1 : 1 ≤ g := by dsimp [g, gParam]; linarith [le_max_right (F - s) 0]
  have hg_pos : 0 < g := by linarith
  have hα6 : 1 / 6 ≤ α := by
    have hF_def : F = (k : ℝ) * (1 - α) := rfl
    have : F ≤ (k : ℝ) / 1000 := by nlinarith [hs21, hsk]
    nlinarith [hF_def, this, hkR]
  have hα1 : α < 1 := by
    have hF_def : F = (k : ℝ) * (1 - α) := rfl
    nlinarith [hF_def, hF_pos, hkR]
  -- It suffices to prove both lower bounds pointwise for every P ∈ ℱ(k, α)
  suffices hpt : ∀ P : ProbDist (Fin k × Fin k), AlternativeK k α P →
      ((1 / 50000000 : ℝ) / ((k : ℝ) * g) ≤ frobeniusSqK P) ∧
      (g ≤ (1 / 20000 : ℝ) * Real.sqrt s → 1 / (10 * (k : ℝ)) ≤ frobeniusSqK P) by
    have hne : {r : ℝ | ∃ P : ProbDist (Fin k × Fin k), AlternativeK k α P ∧ r = frobeniusSqK P}.Nonempty := by
      obtain ⟨P, hP⟩ := (feasibility_boundary (by omega)).mpr hF_lo
      exact ⟨frobeniusSqK P, P, hP, rfl⟩
    constructor
    · unfold variationalK
      refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      exact (hpt P hP).1
    · intro hgs
      unfold variationalK
      refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      exact (hpt P hP).2 hgs
  intro P hP
  -- Constants: C₀ = 434, c₀ = 1 / (512 * 434) = 1 / 222208, c_* = 1 / (32 * 434) = 1 / 13888
  let C₀ : ℝ := 434
  let c₀ : ℝ := 1 / 222208
  let cstar : ℝ := 1 / 13888
  -- Case 1: g ≥ c_* s (only Part 1 applies; Part 2 hypothesis g ≤ s^(1/2)/20000 is vacuous!)
  by_cases hglarge : cstar * s ≤ g
  · constructor
    · have hlb := frobeniusSqK_ge_largeF (by omega) hα6 hα1 P hP
      have hcmp : (1 / 50000000 : ℝ) / ((k : ℝ) * g) ≤ 1 / (36 * (k : ℝ) * F) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hF_le_g : F ≤ (100 / cstar) * g := by
          dsimp [cstar] at hglarge ⊢; linarith
        dsimp [cstar] at hF_le_g
        nlinarith [hkR, hg_pos]
      exact hcmp.trans hlb
    · intro hgs
      exfalso
      have hsqrt_le : Real.sqrt s ≤ s := by
        have h1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
        nlinarith [Real.sqrt_nonneg s, hs21]
      dsimp [cstar] at hglarge
      linarith
  · -- Case 2: g < c_* s
    push Not at hglarge
    have hF_lt : F < (1 + cstar) * s := by
      have : F - s ≤ g - 1 := by dsimp [g, gParam]; linarith [le_max_left (F - s) 0]
      linarith
    -- r₀ = ⌊k / (F + 1)⌋₊ ≥ s / 2
    let r₀ : ℕ := Nat.floor ((k : ℝ) / (F + 1))
    have hr0_ge : s / 2 ≤ (r₀ : ℝ) := by
      have h1 : (k : ℝ) / (F + 1) - 1 < (r₀ : ℝ) := by
        have := Nat.lt_floor_add_one ((k : ℝ) / (F + 1)); linarith
      have h2 : s / 2 + 1 ≤ (k : ℝ) / (F + 1) := by
        rw [le_div_iff₀ (by linarith)]
        dsimp [cstar] at hF_lt
        nlinarith [hsk, hs21]
      linarith
    have hr0_le_s : (r₀ : ℝ) < s := by
      have h1 : (r₀ : ℝ) ≤ (k : ℝ) / (F + 1) := Nat.floor_le (by positivity)
      have h2 : (k : ℝ) / (F + 1) < s := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [hF_gt_s, hsk, hs_pos]
      linarith
    have hr0_pos : 0 < r₀ := by
      have : (0 : ℝ) < (r₀ : ℝ) := by linarith [hr0_ge, hs21]
      exact Nat.cast_pos.mp this
    have hr0_lt_k : r₀ < k := by
      have : (r₀ : ℝ) < (k : ℝ) := by nlinarith [hr0_le_s, hs21, hsk]
      exact Nat.cast_lt.mp this
    -- Sort w_i = k p_i in decreasing order via Tuple.sort
    let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i => -P.fst.pmf i)
    let w : Fin k → ℝ := fun i => (k : ℝ) * P.fst.pmf (σ i)
    have hw_nn (i : Fin k) : 0 ≤ w i := mul_nonneg hkR.le (P.fst.nonneg _)
    have hw_anti : Antitone w := by
      intro i j hij
      have hmono := Tuple.monotone_sort (fun i => -P.fst.pmf i) hij
      dsimp [σ, w] at hmono ⊢
      nlinarith
    have hw_sum : ∑ i : Fin k, w i = (k : ℝ) := by
      simp_rw [w, ← Finset.mul_sum, Equiv.sum_comp σ P.fst.pmf, P.fst.sum_one, mul_one]
    -- Apply marginal_row_sum_cap to top r₀ indices
    let topFin : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.1 < r₀)
    have htop_card : topFin.card = r₀ := by
      have hbij : topFin = (Finset.univ : Finset (Fin r₀)).map
          ⟨fun x => ⟨x.1, lt_trans x.2 hr0_lt_k⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have htop_sum : ∑ i ∈ topFin, w i ≤ F := by
      let S : Finset (Fin k) := topFin.map σ.toEmbedding
      have hScard : S.card = r₀ := by rw [Finset.card_map, htop_card]
      have hcap := marginal_row_sum_cap (by omega) hα1 P hP S hScard
      simpa [S, w] using hcap
    have hF_sub_r0 : F - (r₀ : ℝ) < 2 * g := by
      have h1 : (k : ℝ) / (F + 1) - 1 < (r₀ : ℝ) := by
        have := Nat.lt_floor_add_one ((k : ℝ) / (F + 1)); linarith
      have h2 : F - (k : ℝ) / (F + 1) = ((F - s) * (F + s) + F) / (F + 1) := by
        field_simp [show F + 1 ≠ 0 by linarith]; nlinarith [hsk]
      have h3 : ((F - s) * (F + s) + F) / (F + 1) ≤ 2 * max (F - s) 0 + 1 := by
        rw [div_le_iff₀ (by linarith)]
        by_cases hFs : s ≤ F
        · rw [max_eq_left (by linarith)]; nlinarith [hFs, hs21]
        · rw [max_eq_right (by linarith)]
          have hneg : (F - s) * (F + s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith
      dsimp [g, gParam]; linarith
    -- Tail bound: w i ≤ 1 + 4 g / s for i ∉ topFin
    have htail_w : ∀ i ∈ Finset.univ \ topFin, w i ≤ 1 + 4 * g / s := by
      intro i hi
      have hi_ge : r₀ ≤ i.1 := by
        have := (Finset.mem_sdiff.mp hi).2
        simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
        exact this
      have havg : (r₀ : ℝ) * w i ≤ ∑ j ∈ topFin, w j := by
        rw [← htop_card, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun j hj => hw_anti (show j ≤ i from ((Finset.mem_filter.mp hj).2.trans_le hi_ge).le)
      have hr0_Rpos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr0_pos
      have hle1 : w i ≤ 1 + 2 * g / (r₀ : ℝ) := by
        rw [show 1 + 2 * g / (r₀ : ℝ) = ((r₀ : ℝ) + 2 * g) / (r₀ : ℝ) by field_simp [hr0_Rpos.ne']]
        rw [le_div_iff₀ hr0_Rpos]; linarith [havg, htop_sum, hF_sub_r0]
      have h2g : 2 * g / (r₀ : ℝ) ≤ 4 * g / s := by
        rw [div_le_div_iff₀ hr0_Rpos hs_pos]; nlinarith [hr0_ge, hg_pos]
      linarith
    -- Top excess: ∑_{i ∈ topFin} max (w i - 1) 0 < 4 g
    have hexcess_top : ∑ i ∈ topFin, max (w i - 1) 0 < 4 * g := by
      have hsplit_top : ∑ i ∈ topFin, max (w i - 1) 0 =
          (∑ i ∈ topFin, (w i - 1)) + ∑ i ∈ topFin, max (1 - w i) 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total (w i) 1 with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hsum1 : ∑ i ∈ topFin, (w i - 1) = (∑ i ∈ topFin, w i) - (r₀ : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, htop_card, nsmul_eq_mul, mul_one]
      have hkr_pos : (0 : ℝ) < (k : ℝ) - (r₀ : ℝ) := by
        have : (r₀ : ℝ) < (k : ℝ) := by exact_mod_cast hr0_lt_k
        linarith
      have hdef_each : ∀ i ∈ topFin, max (1 - w i) 0 ≤ 2 * g / ((k : ℝ) - (r₀ : ℝ)) := by
        intro i hi
        apply max_le _ (div_nonneg (by linarith) hkr_pos.le)
        have hcard_c : (Finset.univ \ topFin).card = k - r₀ := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, htop_card]
        rw [le_div_iff₀ hkr_pos]
        have hrest : ((k : ℝ) - (r₀ : ℝ)) * (1 - w i) ≤ ∑ j ∈ Finset.univ \ topFin, (1 - w j) := by
          have hkr : ((k - r₀ : ℕ) : ℝ) = (k : ℝ) - (r₀ : ℝ) := by rw [Nat.cast_sub hr0_lt_k.le]
          rw [← hkr, ← hcard_c, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_ge : r₀ ≤ j.1 := by
            have := (Finset.mem_sdiff.mp hj).2
            simp only [topFin, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
            exact this
          have hi_lt : i.1 < r₀ := (Finset.mem_filter.mp hi).2
          have hle : w j ≤ w i := hw_anti (show i ≤ j from (hi_lt.trans_le hj_ge).le)
          linarith
        have hrest_eq : ∑ j ∈ Finset.univ \ topFin, (1 - w j) = (∑ i ∈ topFin, w i) - (r₀ : ℝ) := by
          have hsplit : (∑ i ∈ topFin, w i) + ∑ j ∈ Finset.univ \ topFin, w j = (k : ℝ) := by
            rw [add_comm, Finset.sum_sdiff (Finset.subset_univ topFin)]; exact hw_sum
          rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_c, nsmul_eq_mul, mul_one,
            Nat.cast_sub hr0_lt_k.le]
          linarith only [hsplit]
        linarith only [hrest, hrest_eq, htop_sum, hF_sub_r0]
      have hsum2 : ∑ i ∈ topFin, max (1 - w i) 0 ≤ (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) := by
        calc ∑ i ∈ topFin, max (1 - w i) 0
            ≤ ∑ _i ∈ topFin, (2 * g / ((k : ℝ) - (r₀ : ℝ))) := Finset.sum_le_sum hdef_each
          _ = (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) := by
              rw [Finset.sum_const, htop_card, nsmul_eq_mul]
      have hratio : (r₀ : ℝ) * (2 * g / ((k : ℝ) - (r₀ : ℝ))) ≤ 2 * g := by
        rw [mul_div_assoc', div_le_iff₀ hkr_pos]
        have h2r0 : 2 * (r₀ : ℝ) ≤ (k : ℝ) := by nlinarith [hr0_le_s, hs21, hsk]
        nlinarith [hg_pos, h2r0]
      linarith only [hsplit_top, hsum1, htop_sum, hF_sub_r0, hsum2, hratio]
    -- Total positive excess ∑_i max (w i - 1) 0 ≤ 5 g s
    have htot_excess : ∑ i : Fin k, max (w i - 1) 0 ≤ 5 * g * s := by
      rw [← Finset.sum_sdiff (Finset.subset_univ topFin)]
      have htail_ex : ∑ i ∈ Finset.univ \ topFin, max (w i - 1) 0 ≤ 4 * g * s := by
        calc ∑ i ∈ Finset.univ \ topFin, max (w i - 1) 0
            ≤ ∑ _i ∈ Finset.univ \ topFin, (4 * g / s) :=
              Finset.sum_le_sum fun i hi => max_le (by linarith [htail_w i hi]) (by positivity)
          _ ≤ ∑ _i : Fin k, (4 * g / s) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
          _ = (k : ℝ) * (4 * g / s) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = 4 * g * s := by
              rw [← hsk]; field_simp [hs_pos.ne']
      nlinarith only [hexcess_top, htail_ex, hs21, hg_pos]
    -- Total deficit equals total excess: ∑_i max (1 - w i) 0 = ∑_i max (w i - 1) 0 ≤ 5 g s
    have htot_deficit : ∑ i : Fin k, max (1 - w i) 0 ≤ 5 * g * s := by
      have heq : ∑ i : Fin k, (max (w i - 1) 0 - max (1 - w i) 0) = 0 := by
        have hpt_eq (i : Fin k) : max (w i - 1) 0 - max (1 - w i) 0 = w i - 1 := by
          rcases le_total (w i) 1 with h | h
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        simp_rw [hpt_eq, Finset.sum_sub_distrib, hw_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]
      rw [Finset.sum_sub_distrib] at heq
      linarith only [heq, htot_excess]
    -- Unpermuted row weights W_row i = k * P.fst.pmf i, and Good / Bad rows
    let W (i j : Fin k) : ℝ := (k : ℝ) * P.pmf (i, j)
    let wRow (i : Fin k) : ℝ := (k : ℝ) * P.fst.pmf i
    have hW_row (i : Fin k) : ∑ j : Fin k, W i j = wRow i := by
      simp only [W, wRow, ← Finset.mul_sum]; rfl
    have hwRow_def : ∑ i : Fin k, max (1 - wRow i) 0 ≤ 5 * g * s := by
      rw [← Equiv.sum_comp σ (fun i => max (1 - wRow i) 0)]
      exact htot_deficit
    -- Good rows: wRow i ≥ 1 - 100 g / s
    classical
    let Good : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 1 - 100 * g / s ≤ wRow i)
    let Bad : Finset (Fin k) := Finset.univ \ Good
    have hBad_card : (Bad.card : ℝ) ≤ (k : ℝ) / 20 := by
      have hmarkov : (Bad.card : ℝ) * (100 * g / s) ≤ ∑ i ∈ Bad, max (1 - wRow i) 0 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi => ?_
        have hlt : wRow i < 1 - 100 * g / s := by
          have := (Finset.mem_sdiff.mp hi).2
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
          exact this
        exact le_trans (by linarith) (le_max_left (1 - wRow i) 0)
      have hsub_le : ∑ i ∈ Bad, max (1 - wRow i) 0 ≤ 5 * g * s :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bad)
          (fun _ _ _ => le_max_right _ _)).trans hwRow_def
      have h100_pos : 0 < 100 * g / s := by positivity
      have h1 : (Bad.card : ℝ) * (100 * g / s) ≤ 5 * g * s := hmarkov.trans hsub_le
      have h2 : ((k : ℝ) / 20) * (100 * g / s) = 5 * g * s := by
        rw [← hsk]; field_simp [hs_pos.ne']; ring
      nlinarith only [h1, h2, h100_pos]
    have hGood_card : (19 / 20 : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) := by
      have htot : Good.card + Bad.card = k := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Good)
        rw [Finset.card_univ, Fintype.card_fin] at this; dsimp [Bad]; omega
      have hcast : (Good.card : ℝ) + (Bad.card : ℝ) = (k : ℝ) := by exact_mod_cast htot
      linarith only [hcast, hBad_card]
    have hGood_mass : (19 / 20 : ℝ) * (k : ℝ) ≤ ∑ i ∈ Good, wRow i := by
      have hBad_mass : ∑ i ∈ Bad, wRow i ≤ (k : ℝ) / 20 := by
        calc ∑ i ∈ Bad, wRow i
            ≤ ∑ _i ∈ Bad, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
              have := (Finset.mem_sdiff.mp hi).2
              simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
              have : 0 ≤ 100 * g / s := by positivity
              linarith
          _ = (Bad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (k : ℝ) / 20 := hBad_card
      have hsplit : (∑ i ∈ Good, wRow i) + ∑ i ∈ Bad, wRow i = (k : ℝ) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Good)]
        simp_rw [wRow, ← Finset.mul_sum, P.fst.sum_one, mul_one]
      linarith only [hsplit, hBad_mass]
    -- Set r = ⌈s + 210 g⌉₊
    let r : ℕ := Nat.ceil (s + 210 * g)
    have hr_ge : s + 210 * g ≤ (r : ℝ) := Nat.le_ceil _
    have hr_le : (r : ℝ) ≤ s + 211 * g := by
      have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s + 210 * g)
      linarith only [hlt, hg1]
    have hr_lt_2s : (r : ℝ) < 2 * s := by
      dsimp [cstar] at hglarge; linarith
    have hr2 : 2 ≤ r := by
      have : (2 : ℝ) ≤ (r : ℝ) := by linarith [hr_ge, hs21, hg1]
      exact Nat.cast_le.mp this
    have hr_le_Good : r ≤ Good.card := by
      have : (r : ℝ) ≤ (Good.card : ℝ) := by nlinarith [hr_lt_2s, hGood_card, hs21, hsk]
      exact Nat.cast_le.mp this
    -- r-row collision inequality (eq. eq:r-row-coll) for every S ⊆ Good with |S| = r
    have hr_row_coll : ∀ S, S ∈ Good.powersetCard r → ∀ (hSne : S.Nonempty),
        ∑ j : Fin k, ((∑ i ∈ S, W i j) - S.sup' hSne (fun i => W i j)) ≤ C₀ * g := by
      intro S hS hSne
      have hSG : S ⊆ Good := (Finset.mem_powersetCard.mp hS).1
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      -- Lower bound on ∑_{i ∈ S} wRow i > F
      have hS_lo : F < ∑ i ∈ S, wRow i := by
        have h1 : (r : ℝ) * (1 - 100 * g / s) ≤ ∑ i ∈ S, wRow i := by
          rw [← hScard, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hSG hi)).2
        have h2 : (s + 210 * g) * (1 - 100 * g / s) ≤ (r : ℝ) * (1 - 100 * g / s) := by
          have hnn : 0 ≤ 1 - 100 * g / s := by
            rw [sub_nonneg, div_le_one hs_pos]; dsimp [cstar] at hglarge; linarith
          exact mul_le_mul_of_nonneg_right hr_ge hnn
        have h3 : (s + 210 * g) * (1 - 100 * g / s) = s + 110 * g - 21000 * g ^ 2 / s := by
          field_simp [hs_pos.ne']; ring
        have h4 : 21000 * g ^ 2 / s < 100 * g := by
          rw [div_lt_iff₀ hs_pos]
          dsimp [cstar] at hglarge
          nlinarith [hglarge, hg_pos]
        have hF_le_sg : F ≤ s + g := by dsimp [g, gParam]; linarith [le_max_left (F - s) 0]
        linarith only [h1, h2, h3, h4, hF_le_sg, hg_pos]
      -- Upper bound on ∑_{i ∈ S} wRow i ≤ s + 223 g
      have hS_hi : ∑ i ∈ S, wRow i ≤ s + 223 * g := by
        let Sσ : Finset (Fin k) := S.map σ.symm.toEmbedding
        have hSσ_card : Sσ.card = r := by rw [Finset.card_map, hScard]
        have hSσ_eq : ∑ i ∈ S, wRow i = ∑ j ∈ Sσ, w j := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => by simp [w, wRow]
        rw [hSσ_eq, ← sum_inter_add_sum_sdiff Sσ topFin]
        have h1 : ∑ j ∈ Sσ ∩ topFin, w j ≤ ((Sσ ∩ topFin).card : ℝ) + 4 * g := by
          have hpt (j : Fin k) : w j ≤ 1 + max (w j - 1) 0 := by linarith [le_max_left (w j - 1) 0]
          calc ∑ j ∈ Sσ ∩ topFin, w j
              ≤ ∑ j ∈ Sσ ∩ topFin, (1 + max (w j - 1) 0) := Finset.sum_le_sum fun j _ => hpt j
            _ = ((Sσ ∩ topFin).card : ℝ) + ∑ j ∈ Sσ ∩ topFin, max (w j - 1) 0 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((Sσ ∩ topFin).card : ℝ) + ∑ j ∈ topFin, max (w j - 1) 0 := by
                gcongr
                exact Finset.inter_subset_right
            _ ≤ ((Sσ ∩ topFin).card : ℝ) + 4 * g := by linarith only [hexcess_top]
        have h2 : ∑ j ∈ Sσ \ topFin, w j ≤ ((Sσ \ topFin).card : ℝ) * (1 + 4 * g / s) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun j hj => htail_w j ?_
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hj).2⟩
        have hcard_split : ((Sσ ∩ topFin).card : ℝ) + ((Sσ \ topFin).card : ℝ) = (r : ℝ) := by
          have hnat : (Sσ ∩ topFin).card + (Sσ \ topFin).card = Sσ.card :=
            Finset.card_inter_add_card_sdiff Sσ topFin
          rw [hSσ_card] at hnat; exact_mod_cast hnat
        have htail_le_r : ((Sσ \ topFin).card : ℝ) ≤ (r : ℝ) := by
          have : (Sσ \ topFin).card ≤ Sσ.card := Finset.card_le_card Finset.sdiff_subset
          rw [hSσ_card] at this; exact_mod_cast this
        have hmul : ((Sσ \ topFin).card : ℝ) * (4 * g / s) ≤ 8 * g := by
          calc ((Sσ \ topFin).card : ℝ) * (4 * g / s)
              ≤ (r : ℝ) * (4 * g / s) := mul_le_mul_of_nonneg_right htail_le_r (by positivity)
            _ ≤ (2 * s) * (4 * g / s) := mul_le_mul_of_nonneg_right hr_lt_2s.le (by positivity)
            _ = 8 * g := by field_simp [hs_pos.ne']; ring
        linarith only [h1, h2, hcard_split, hmul, hr_le]
      -- M_tot = ∑_j max_{i ∈ S} W i j > k / r > s - 211 g
      let M (j : Fin k) : ℝ := S.sup' hSne (fun i => W i j)
      have hM_nn (j : Fin k) : 0 ≤ M j := by
        obtain ⟨i₀, hi₀⟩ := hSne
        exact (mul_nonneg hkR.le (P.nonneg (i₀, j))).trans (Finset.le_sup' (fun i => W i j) hi₀)
      have hMtot_gt : (k : ℝ) / (r : ℝ) < ∑ j : Fin k, M j := by
        by_contra hle; push Not at hle
        -- Build a = u_S and b with b_j ≥ r M_j / k
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        let a : ProbDist (Fin k) :=
          { pmf := fun i => if i ∈ S then 1 / (r : ℝ) else 0
            nonneg := fun i => by split_ifs <;> positivity
            sum_one := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, hScard, nsmul_eq_mul]; field_simp [hrR.ne'] }
        let rem : ℝ := 1 - (r : ℝ) * (∑ j : Fin k, M j) / (k : ℝ)
        have hrem_nn : 0 ≤ rem := by
          dsimp [rem]; rw [sub_nonneg, div_le_one hkR]
          have := (le_div_iff₀ hrR).mp hle
          nlinarith only [this, hrR]
        let b : ProbDist (Fin k) :=
          { pmf := fun j => (r : ℝ) * M j / (k : ℝ) + rem / (k : ℝ)
            nonneg := fun j => add_nonneg (div_nonneg (mul_nonneg hrR.le (hM_nn j)) hkR.le)
              (div_nonneg hrem_nn hkR.le)
            sum_one := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [rem]; field_simp [hkR.ne']; ring }
        have hov_ge : (∑ i ∈ S, wRow i) / (k : ℝ) ≤ prodOverlap P a b := by
          unfold prodOverlap
          rw [Fintype.sum_prod_type]
          calc (∑ i ∈ S, wRow i) / (k : ℝ)
              = ∑ i ∈ S, ∑ j : Fin k, P.pmf (i, j) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp [wRow]; field_simp [hkR.ne']; rfl
            _ = ∑ i ∈ S, ∑ j : Fin k, min (P.pmf (i, j)) ((a.prod b).pmf (i, j)) := by
                refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
                have hle_ab : P.pmf (i, j) ≤ (a.prod b).pmf (i, j) := by
                  simp only [ProbDist.prod, a, b, if_pos hi]
                  have hMi : W i j ≤ M j := Finset.le_sup' (fun i' => W i' j) hi
                  have h1 : P.pmf (i, j) ≤ M j / (k : ℝ) := by
                    rw [le_div_iff₀ hkR]; dsimp [W] at hMi; linarith
                  have h2 : M j / (k : ℝ) ≤ 1 / (r : ℝ) * ((r : ℝ) * M j / (k : ℝ) + rem / (k : ℝ)) := by
                    have : 1 / (r : ℝ) * ((r : ℝ) * M j / (k : ℝ)) = M j / (k : ℝ) := by
                      field_simp [hrR.ne', hkR.ne']
                    have hnn : 0 ≤ 1 / (r : ℝ) * (rem / (k : ℝ)) := by positivity
                    linarith [show 1 / (r : ℝ) * ((r : ℝ) * M j / (k : ℝ) + rem / (k : ℝ)) =
                      1 / (r : ℝ) * ((r : ℝ) * M j / (k : ℝ)) + 1 / (r : ℝ) * (rem / (k : ℝ)) by ring]
                  exact h1.trans h2
                exact (min_eq_left hle_ab).symm
            _ ≤ ∑ i : Fin k, ∑ j : Fin k, min (P.pmf (i, j)) ((a.prod b).pmf (i, j)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  (fun i _ _ => Finset.sum_nonneg fun j _ => le_min (P.nonneg _) ((a.prod b).nonneg _))
        have hL_ge : ∑ i ∈ S, wRow i ≤ scaledOverlap P := by
          have h1 := scaledOverlap_ge_k_mul_prodOverlap P a b
          have h2 : ∑ i ∈ S, wRow i = (k : ℝ) * ((∑ i ∈ S, wRow i) / (k : ℝ)) := by
            field_simp [hkR.ne']
          have h3 := mul_le_mul_of_nonneg_left hov_ge hkR.le
          linarith only [h1, h2, h3]
        have hL_le : scaledOverlap P ≤ F := (scaledOverlap_le_FParam_iff hkpos P α).mpr hP
        linarith only [hS_lo, hL_ge, hL_le]
      have hkr_gt : s - 211 * g < (k : ℝ) / (r : ℝ) := by
        have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [lt_div_iff₀ hrR]
        have h1 : (s - 211 * g) * (r : ℝ) ≤ (s - 211 * g) * (s + 211 * g) := by
          have hnn : 0 ≤ s - 211 * g := by dsimp [cstar] at hglarge; linarith
          exact mul_le_mul_of_nonneg_left hr_le hnn
        nlinarith [h1, hsk, hg_pos]
      -- Combine: ∑_j (∑_{i ∈ S} W i j - M j) = ∑_{i ∈ S} wRow i - ∑_j M j ≤ 434 g
      have hsum_W : ∑ j : Fin k, ∑ i ∈ S, W i j = ∑ i ∈ S, wRow i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => hW_row i
      rw [Finset.sum_sub_distrib, hsum_W]
      dsimp [C₀, M] at *; linarith only [hS_hi, hMtot_gt, hkr_gt]
    -- Define threshold t = c₀ / g, E_small, E_large
    let t : ℝ := c₀ / g
    have ht_pos : 0 < t := by dsimp [t, c₀]; positivity
    let E_small : Finset (Fin k × Fin k) := Finset.univ.filter (fun x => x.1 ∈ Good ∧ W x.1 x.2 < t)
    let E_large : Finset (Fin k × Fin k) := Finset.univ.filter (fun x => x.1 ∈ Good ∧ t ≤ W x.1 x.2)
    -- Step A (Part 1): Prove ∑_{(i, j) ∈ E_small} W i j < k / 2
    have hEsmall_lt : ∑ x ∈ E_small, W x.1 x.2 < (k : ℝ) / 2 := by
      by_contra hge; push Not at hge
      let W' (i j : Fin k) : ℝ := if i ∈ Good ∧ W i j < t then W i j else 0
      have hW'_bd (i j : Fin k) : 0 ≤ W' i j ∧ W' i j ≤ t := by
        dsimp [W']; split_ifs with h
        · exact ⟨mul_nonneg hkR.le (P.nonneg (i, j)), h.2.le⟩
        · exact ⟨le_rfl, ht_pos.le⟩
      -- Coordinatewise monotonicity: ∑_{i ∈ S} W' i j - max_{i ∈ S} W' i j ≤ ∑_{i ∈ S} W i j - max_{i ∈ S} W i j
      have hW'_coll : ∀ S, S ∈ Good.powersetCard r → ∀ (hSne : S.Nonempty),
          ∑ j : Fin k, ((∑ i ∈ S, W' i j) - S.sup' hSne (fun i => W' i j)) ≤ C₀ * g := by
        intro S hS hSne
        refine (Finset.sum_le_sum fun j _ => ?_).trans (hr_row_coll S hS hSne)
        obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => W i j) hSne
        have hsupW : S.sup' hSne (fun i => W i j) = W i₀ j :=
          le_antisymm (Finset.sup'_le hSne (fun i => W i j) hi₀_max) (Finset.le_sup' (fun i => W i j) hi₀S)
        have hsupW' : W' i₀ j ≤ S.sup' hSne (fun i => W' i j) := Finset.le_sup' (fun i => W' i j) hi₀S
        have hle_pt (i : Fin k) : W' i j ≤ W i j := by
          dsimp [W']; split_ifs
          · exact le_rfl
          · exact mul_nonneg hkR.le (P.nonneg (i, j))
        have hdiff : ∑ i ∈ S, W' i j - W' i₀ j ≤ ∑ i ∈ S, W i j - W i₀ j := by
          rw [← Finset.add_sum_erase S (fun i => W' i j) hi₀S,
              ← Finset.add_sum_erase S (fun i => W i j) hi₀S]
          have := Finset.sum_le_sum fun i (_ : i ∈ S.erase i₀) => hle_pt i
          linarith
        linarith only [hdiff, hsupW, hsupW']
      -- For each column j, pick sorted breakpoints v_j : Fin (k + 2) → ℝ
      have hex_v (j : Fin k) : ∃ v : Fin (k + 2) → ℝ, v 0 = 0 ∧ v (Fin.last (k + 1)) = t ∧
          Monotone v ∧ ∀ i : Fin k, ∃ q : Fin (k + 2), v q = W' i j :=
        exists_sorted_breakpoints (fun i => W' i j) ht_pos.le (fun i => hW'_bd i j)
      choose v hv0 hvlast hv_mono hv_mem using hex_v
      -- Average the finite layer-cake collision over S ∈ Good.powersetCard r
      have hG0_pos : (0 : ℝ) < (Good.card : ℝ) := by linarith [hGood_card, hk42]
      have hch_pos : (0 : ℝ) < (Nat.choose Good.card r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hr_le_Good)
      have havg_le : (1 / (Nat.choose Good.card r : ℝ)) *
            ∑ S ∈ Good.powersetCard r, ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
              (v j ℓ.succ - v j ℓ.castSucc) *
                ((((S.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ) ≤ C₀ * g := by
        have hsum_le : ∑ S ∈ Good.powersetCard r, ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
              (v j ℓ.succ - v j ℓ.castSucc) *
                ((((S.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ) ≤
            (Nat.choose Good.card r : ℝ) * (C₀ * g) := by
          have hcard_p : (Good.powersetCard r).card = Nat.choose Good.card r := Finset.card_powersetCard _ _
          rw [← hcard_p, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun S hS => ?_
          have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          have heq_S : ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
                (v j ℓ.succ - v j ℓ.castSucc) *
                  ((((S.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ) =
              ∑ j : Fin k, ((∑ i ∈ S, W' i j) - S.sup' hSne (fun i => W' i j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [finite_layer_cake_sum S (fun i => W' i j) (fun i _ => hW'_bd i j) (v j) (hv0 j) (hv_mono j) (fun i _ => hv_mem j i),
                finite_layer_cake_max S hSne (fun i => W' i j) (fun i _ => hW'_bd i j) (v j) (hv0 j) (hv_mono j) (fun i _ => hv_mem j i),
                ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← mul_sub]; congr 1
            by_cases h1 : 1 ≤ (S.filter (fun i => v j ℓ.succ ≤ W' i j)).card
            · rw [if_pos h1, Nat.cast_sub h1, Nat.cast_one]
            · have h0 : (S.filter (fun i => v j ℓ.succ ≤ W' i j)).card = 0 := by omega
              rw [if_neg h1, h0]; simp
          rw [heq_S]; exact hW'_coll S hS hSne
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (Nat.choose Good.card r : ℝ))
        have hrew : 1 / (Nat.choose Good.card r : ℝ) * ((Nat.choose Good.card r : ℝ) * (C₀ * g)) = C₀ * g := by
          field_simp [hch_pos.ne']
        linarith only [hmul, hrew]
      -- Swap sum over S inside (j, ℓ) and lower bound by hypergeom_collision_expectation
      let b_jl (j : Fin k) (ℓ : Fin (k + 1)) : ℕ := (Good.filter (fun i => v j ℓ.succ ≤ W' i j)).card
      have htot_b : (k : ℝ) / 2 ≤ ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
          (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) := by
        have heq_W' : ∑ j : Fin k, ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) =
            ∑ x ∈ E_small, W x.1 x.2 := by
          have h1 : ∀ j : Fin k, ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) =
              ∑ i ∈ Good, W' i j := fun j =>
            (finite_layer_cake_sum Good (fun i => W' i j) (fun i _ => hW'_bd i j)
              (v j) (hv0 j) (hv_mono j) (fun i _ => hv_mem j i)).symm
          simp_rw [h1]
          rw [Finset.sum_comm]
          have h2 : ∑ i ∈ Good, ∑ j : Fin k, W' i j = ∑ x : Fin k × Fin k, W' x.1 x.2 := by
            rw [Fintype.sum_prod_type]
            symm
            rw [← Finset.sum_subset (Finset.subset_univ Good)]
            intro i _ hi
            exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hi h.1)
          rw [h2, ← Finset.sum_filter]
        rw [heq_W']; exact hge
      -- Small b_jl region (b_jl < 1 / (4 t)) contributes ≤ k / 4
      have hsmall_b : ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
            (if (b_jl j ℓ : ℝ) < 1 / (4 * t) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0) ≤
          (k : ℝ) / 4 := by
        calc ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
              (if (b_jl j ℓ : ℝ) < 1 / (4 * t) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0)
            ≤ ∑ j : Fin k, ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) * (1 / (4 * t)) := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ℓ _ => ?_
              have hdv : 0 ≤ v j ℓ.succ - v j ℓ.castSucc := sub_nonneg.mpr (hv_mono j (Fin.castSucc_le_succ ℓ))
              split_ifs with hlt
              · exact mul_le_mul_of_nonneg_left hlt.le hdv
              · positivity
          _ = ∑ j : Fin k, t * (1 / (4 * t)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul]
              have htele : ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) = t := by
                rw [fin_sum_sub_telescope (v j), hvlast j, hv0 j, sub_zero]
              rw [htele]
          _ = (k : ℝ) / 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ht_pos.ne']
      -- Large b_jl region (b_jl ≥ 1 / (4 t)) carries ≥ k / 4
      have hlarge_b : (k : ℝ) / 4 ≤ ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
          (if 1 / (4 * t) ≤ (b_jl j ℓ : ℝ) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0) := by
        have hsplit : (∑ j : Fin k, ∑ ℓ : Fin (k + 1),
              (if (b_jl j ℓ : ℝ) < 1 / (4 * t) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0)) +
            (∑ j : Fin k, ∑ ℓ : Fin (k + 1),
              (if 1 / (4 * t) ≤ (b_jl j ℓ : ℝ) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0)) =
            ∑ j : Fin k, ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          by_cases hlt : (b_jl j ℓ : ℝ) < 1 / (4 * t)
          · rw [if_pos hlt, if_neg (not_le.mpr hlt), add_zero]
          · rw [if_neg hlt, if_pos (not_lt.mp hlt), zero_add]
        linarith only [hsplit, htot_b, hsmall_b]
      -- Lower bound the averaged collision by (1 / (4 s)) * min 1 (1 / (16 s t)) * (k / 4)
      have hlb_coll : (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((k : ℝ) / 4) ≤ C₀ * g := by
        have hswap : (1 / (Nat.choose Good.card r : ℝ)) *
              ∑ S ∈ Good.powersetCard r, ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
                (v j ℓ.succ - v j ℓ.castSucc) *
                  ((((S.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ) =
            ∑ j : Fin k, ∑ ℓ : Fin (k + 1), (v j ℓ.succ - v j ℓ.castSucc) *
              ((1 / (Nat.choose Good.card r : ℝ)) *
                ∑ S ∈ Good.powersetCard r,
                  ((((S ∩ Good.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (Nat.choose Good.card r : ℝ)), mul_assoc]
          congr 2
          refine Finset.sum_congr rfl fun S hS => ?_
          have hSG : S ⊆ Good := (Finset.mem_powersetCard.mp hS).1
          have heq : S.filter (fun i => v j ℓ.succ ≤ W' i j) =
              S ∩ Good.filter (fun i => v j ℓ.succ ≤ W' i j) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_inter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hSG h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
          rw [heq]
        have hterm_ge (j : Fin k) (ℓ : Fin (k + 1)) :
            (1 / (4 * s)) * min 1 (1 / (16 * s * t)) *
              (if 1 / (4 * t) ≤ (b_jl j ℓ : ℝ) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0) ≤
            (v j ℓ.succ - v j ℓ.castSucc) *
              ((1 / (Nat.choose Good.card r : ℝ)) *
                ∑ S ∈ Good.powersetCard r,
                  ((((S ∩ Good.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ)) := by
          have hdv : 0 ≤ v j ℓ.succ - v j ℓ.castSucc := sub_nonneg.mpr (hv_mono j (Fin.castSucc_le_succ ℓ))
          by_cases hb_big : 1 / (4 * t) ≤ (b_jl j ℓ : ℝ)
          · rw [if_pos hb_big]
            have hb2_R : (2 : ℝ) ≤ (b_jl j ℓ : ℝ) := by
              have h1 : (2 : ℝ) ≤ 1 / (4 * t) := by
                have hrew : 1 / (4 * t) = 55552 * g := by
                  dsimp [t, c₀]; field_simp [hg_pos.ne']; norm_num
                rw [hrew]; linarith only [hg1]
              linarith only [h1, hb_big]
            have hb2 : 2 ≤ b_jl j ℓ := Nat.cast_le.mp hb2_R
            have hhyp := hypergeom_collision_expectation Good (Good.filter (fun i => v j ℓ.succ ≤ W' i j))
              (Finset.filter_subset _ _) hr2 hr_le_Good hb2
            have hG0_le_k : (Good.card : ℝ) ≤ (k : ℝ) := by
              have := Finset.card_le_univ Good; rw [Fintype.card_fin] at this; exact_mod_cast this
            have hbr : (b_jl j ℓ : ℝ) / (4 * s) ≤ (b_jl j ℓ : ℝ) * (r : ℝ) / (4 * (Good.card : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hr_ge_s : s ≤ (r : ℝ) := by linarith only [hr_ge, hg_pos]
              have hG_le : (Good.card : ℝ) ≤ s * (r : ℝ) := by nlinarith only [hG0_le_k, hsk, hr_ge_s, hs_pos]
              nlinarith only [hG_le, hb2_R]
            have hmin_ge : min 1 (1 / (16 * s * t)) ≤
                min 1 (((r : ℝ) - 1) * ((b_jl j ℓ : ℝ) - 1) / (Good.card : ℝ)) := by
              refine min_le_min_left 1 ?_
              rw [div_le_div_iff₀ (by positivity) hG0_pos]
              have hr1 : s / 2 ≤ (r : ℝ) - 1 := by linarith only [hr_ge, hs21, hg1]
              have hb1 : (b_jl j ℓ : ℝ) / 2 ≤ (b_jl j ℓ : ℝ) - 1 := by linarith only [hb2_R]
              have hprod1 : (s / 2) * ((b_jl j ℓ : ℝ) / 2) ≤ ((r : ℝ) - 1) * ((b_jl j ℓ : ℝ) - 1) :=
                mul_le_mul hr1 hb1 (by positivity) (by linarith only [hs_pos, hr1])
              have hprod2 : (1 / (4 * t)) * (s / 4) ≤ (s / 2) * ((b_jl j ℓ : ℝ) / 2) := by
                have := mul_le_mul_of_nonneg_right hb_big (by positivity : (0 : ℝ) ≤ s / 4)
                linarith [show (b_jl j ℓ : ℝ) * (s / 4) = (s / 2) * ((b_jl j ℓ : ℝ) / 2) by ring]
              have hprod3 : (Good.card : ℝ) ≤ 16 * s * t * ((1 / (4 * t)) * (s / 4)) := by
                have : 16 * s * t * ((1 / (4 * t)) * (s / 4)) = (k : ℝ) := by
                  rw [← hsk]; field_simp [ht_pos.ne']; ring
                linarith only [hG0_le_k, this]
              have hprod4 : 16 * s * t * ((1 / (4 * t)) * (s / 4)) ≤
                  16 * s * t * (((r : ℝ) - 1) * ((b_jl j ℓ : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left (hprod2.trans hprod1) (by positivity)
              linarith only [hprod3, hprod4]
            have hcomb : (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * (b_jl j ℓ : ℝ) ≤
                ((b_jl j ℓ : ℝ) * (r : ℝ) / (4 * (Good.card : ℝ))) *
                  min 1 (((r : ℝ) - 1) * ((b_jl j ℓ : ℝ) - 1) / (Good.card : ℝ)) := by
              have hrew : (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * (b_jl j ℓ : ℝ) =
                  ((b_jl j ℓ : ℝ) / (4 * s)) * min 1 (1 / (16 * s * t)) := by ring
              rw [hrew]
              exact mul_le_mul hbr hmin_ge (le_min zero_le_one (by positivity)) (by positivity)
            calc (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ))
                = (v j ℓ.succ - v j ℓ.castSucc) * ((1 / (4 * s)) * min 1 (1 / (16 * s * t)) * (b_jl j ℓ : ℝ)) := by ring
              _ ≤ (v j ℓ.succ - v j ℓ.castSucc) * _ := mul_le_mul_of_nonneg_left (hcomb.trans hhyp) hdv
          · rw [if_neg hb_big, mul_zero]
            exact mul_nonneg hdv (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
        have hsum_ge : (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((k : ℝ) / 4) ≤
            (1 / (Nat.choose Good.card r : ℝ)) *
              ∑ S ∈ Good.powersetCard r, ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
                (v j ℓ.succ - v j ℓ.castSucc) *
                  ((((S.filter (fun i => v j ℓ.succ ≤ W' i j)).card - 1 : ℕ)) : ℝ) := by
          rw [hswap]
          calc (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((k : ℝ) / 4)
              ≤ (1 / (4 * s)) * min 1 (1 / (16 * s * t)) *
                  ∑ j : Fin k, ∑ ℓ : Fin (k + 1),
                    (if 1 / (4 * t) ≤ (b_jl j ℓ : ℝ) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0) :=
                mul_le_mul_of_nonneg_left hlarge_b (mul_nonneg (by positivity) (le_min zero_le_one (by positivity)))
            _ = ∑ j : Fin k, ∑ ℓ : Fin (k + 1), (1 / (4 * s)) * min 1 (1 / (16 * s * t)) *
                  (if 1 / (4 * t) ≤ (b_jl j ℓ : ℝ) then (v j ℓ.succ - v j ℓ.castSucc) * (b_jl j ℓ : ℝ) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
            _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ℓ _ => hterm_ge j ℓ
        exact hsum_ge.trans havg_le
      -- Contradiction: (1 / (4 s)) * min 1 (1 / (16 s t)) * (k / 4) = (1 / 16) * min s (g / (16 c₀)) ≥ 2 C₀ g > C₀ g!
      have hcontra : 2 * C₀ * g ≤ (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((k : ℝ) / 4) := by
        have hrew : (1 / (4 * s)) * min 1 (1 / (16 * s * t)) * ((k : ℝ) / 4) =
            (1 / 16 : ℝ) * min s (g / (16 * c₀)) := by
          rw [← hsk]
          rcases le_total 1 (1 / (16 * s * t)) with h1 | h1
          · rw [min_eq_left h1]
            have h2 : s ≤ g / (16 * c₀) := by
              have hrew1 : 1 / (16 * s * t) = g / (16 * c₀ * s) := by
                dsimp [t, c₀]; field_simp [hs_pos.ne', hg_pos.ne']
              rw [hrew1, le_div_iff₀ (by dsimp [c₀]; positivity)] at h1
              rw [le_div_iff₀ (by dsimp [c₀]; positivity)]
              nlinarith only [h1]
            rw [min_eq_left h2]; field_simp [hs_pos.ne']; ring
          · rw [min_eq_right h1]
            have h2 : g / (16 * c₀) ≤ s := by
              have hrew1 : 1 / (16 * s * t) = g / (16 * c₀ * s) := by
                dsimp [t, c₀]; field_simp [hs_pos.ne', hg_pos.ne']
              rw [hrew1, div_le_iff₀ (by dsimp [c₀]; positivity)] at h1
              rw [div_le_iff₀ (by dsimp [c₀]; positivity)]
              nlinarith only [h1]
            rw [min_eq_right h2]; dsimp [t]; field_simp [hs_pos.ne', hg_pos.ne']; ring
        rw [hrew]
        have h1 : 2 * C₀ * g ≤ (1 / 16 : ℝ) * s := by
          dsimp [C₀, cstar] at hglarge ⊢; linarith
        have h2 : 2 * C₀ * g ≤ (1 / 16 : ℝ) * (g / (16 * c₀)) := by
          have hrew2 : (1 / 16 : ℝ) * (g / (16 * c₀)) = 868 * g := by dsimp [c₀]; ring
          dsimp [C₀]; rw [hrew2]; linarith only [hg_pos]
        rcases le_total s (g / (16 * c₀)) with h | h
        · rw [min_eq_left h]; exact h1
        · rw [min_eq_right h]; exact h2
      linarith only [hcontra, hlb_coll, hg_pos]
    -- Hence E_large carries mass ≥ (9 / 20) k
    have hElarge_mass : (9 / 20 : ℝ) * (k : ℝ) ≤ ∑ x ∈ E_large, W x.1 x.2 := by
      have hdisj : Disjoint E_small E_large := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2
        linarith
      have hunion : E_small ∪ E_large = Finset.univ.filter (fun x : Fin k × Fin k => x.1 ∈ Good) := by
        ext x; simp only [Finset.mem_union, E_small, E_large, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge (W x.1 x.2) t with hlt | hge
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hge⟩
      have htot : ∑ x ∈ E_small ∪ E_large, W x.1 x.2 = ∑ i ∈ Good, wRow i := by
        rw [hunion, Finset.sum_filter, Fintype.sum_prod_type]
        calc ∑ i : Fin k, ∑ j : Fin k, (if i ∈ Good then W i j else 0)
            = ∑ i : Fin k, (if i ∈ Good then wRow i else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ Good
              · simp only [hi, ↓reduceIte, hW_row]
              · simp [hi]
          _ = ∑ i ∈ Good, wRow i := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [Finset.sum_union hdisj] at htot
      linarith only [htot, hGood_mass, hEsmall_lt]
    -- Bound ‖pqᵀ‖_F ≤ 600000000 / k from Lemma 4
    have hmp := (marginal_moment_bounds hk106 hF_lo hF_hi P hP).2.1
    have hmq := (marginal_moment_bounds_snd hk106 hF_lo hF_hi P hP).2.1
    have hpq_frob : ∑ x : Fin k × Fin k, ((P.fst.prod P.snd).pmf x) ^ 2 ≤ (600000000 / (k : ℝ)) ^ 2 := by
      have heq : ∑ x : Fin k × Fin k, ((P.fst.prod P.snd).pmf x) ^ 2 =
          (∑ i : Fin k, (P.fst.pmf i) ^ 2) * (∑ j : Fin k, (P.snd.pmf j) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [ProbDist.prod]; ring
      rw [heq, sq]
      exact mul_le_mul hmp hmq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    -- Helper: triangle inequality ‖D(P)‖_F ≥ ‖P‖_F - ‖pqᵀ‖_F
    have htri_frob : ∀ B : ℝ, 0 < B → 600000000 / (k : ℝ) ≤ B / 4 →
        B ^ 2 ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 → (9 / 16 : ℝ) * B ^ 2 ≤ frobeniusSqK P := by
      intro B hB hrat hP2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
        (fun x => P.pmf x) (fun x => (P.fst.prod P.snd).pmf x)
      -- ‖P - pqᵀ‖_F² = ‖P‖_F² - 2 ⟨P, pqᵀ⟩ + ‖pqᵀ‖_F² ≥ (√‖P‖_F² - √‖pqᵀ‖_F²)²
      have hexp : frobeniusSqK P =
          (∑ x, (P.pmf x) ^ 2) - 2 * (∑ x, P.pmf x * (P.fst.prod P.snd).pmf x) +
            ∑ x, ((P.fst.prod P.snd).pmf x) ^ 2 := by
        unfold frobeniusSqK covMatrix
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h2 : ∑ x : Fin k × Fin k, 2 * P.pmf x * (P.fst.prod P.snd).pmf x =
            2 * ∑ x : Fin k × Fin k, P.pmf x * (P.fst.prod P.snd).pmf x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith only [h2]
      have hinner_le : ∑ x, P.pmf x * (P.fst.prod P.snd).pmf x ≤
          Real.sqrt (∑ x, (P.pmf x) ^ 2) * (600000000 / (k : ℝ)) := by
        have hsq : (∑ x, P.pmf x * (P.fst.prod P.snd).pmf x) ^ 2 ≤
            (Real.sqrt (∑ x, (P.pmf x) ^ 2) * (600000000 / (k : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact hcs.trans (mul_le_mul_of_nonneg_left hpq_frob (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact le_of_sq_le_sq hsq (by positivity)
      set u := Real.sqrt (∑ x, (P.pmf x) ^ 2)
      have hu_ge : B ≤ u := by
        rw [← Real.sqrt_sq hB.le]; exact Real.sqrt_le_sqrt hP2
      have hu2 : u ^ 2 = ∑ x, (P.pmf x) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnn_pq : 0 ≤ ∑ x, ((P.fst.prod P.snd).pmf x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : u ^ 2 - 2 * u * (600000000 / (k : ℝ)) ≤ frobeniusSqK P := by
        nlinarith only [hexp, hinner_le, hu2, hnn_pq]
      -- u² - 2 u (B / 4) = u (u - B / 2) ≥ B * (B / 2) = (1/2) B²? Wait: u² - 2 u (B/4) ≥ (u - B/4)² - (B/4)²;
      -- actually for u ≥ B: u² - (B/2) u = (u - B/4)² - B²/16 ≥ (3B/4)² - B²/16 = (8/16) B²! Wait: 9/16 needs B/4?
      -- Actually (u - B/4)² ≥ (3/4 B)² = (9/16) B², and hexp has + ‖pqᵀ‖_F² ≥ 0, wait:
      -- we used ‖pqᵀ‖_F² ≥ 0 instead of ‖pqᵀ‖_F² = c², so u² - 2 u c + c² = (u - c)² ≥ (B - B/4)² = (9/16) B²!
      -- Let's use c = √(∑ (pqᵀ)²) ≤ 600000000 / k ≤ B / 4!
      set c := Real.sqrt (∑ x, ((P.fst.prod P.snd).pmf x) ^ 2)
      have hc_le : c ≤ 600000000 / (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 600000000 / (k : ℝ))]
        exact Real.sqrt_le_sqrt hpq_frob
      have hc2 : c ^ 2 = ∑ x, ((P.fst.prod P.snd).pmf x) ^ 2 := Real.sq_sqrt hnn_pq
      have hinner_c : ∑ x, P.pmf x * (P.fst.prod P.snd).pmf x ≤ u * c := by
        have hsq : (∑ x, P.pmf x * (P.fst.prod P.snd).pmf x) ^ 2 ≤ (u * c) ^ 2 := by
          rw [mul_pow, hu2, hc2]; exact hcs
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have huc : (u - c) ^ 2 ≤ frobeniusSqK P := by nlinarith only [hexp, hinner_c, hu2, hc2]
      have hsub : (3 / 4 : ℝ) * B ≤ u - c := by linarith only [hu_ge, hc_le, hrat]
      have hsq := pow_le_pow_left₀ (by positivity) hsub 2
      nlinarith only [hsq, huc]
    -- Part 1 conclusion: ‖P‖_F² ≥ (9 c₀) / (20 k g), hence ‖D(P)‖_F² ≥ (1 / 50000000) / (k g)
    have hpart1 : (1 / 50000000 : ℝ) / ((k : ℝ) * g) ≤ frobeniusSqK P := by
      have hP2 : 9 * c₀ / (20 * (k : ℝ) * g) ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 := by
        have h1 : (t / (k : ℝ) ^ 2) * ∑ x ∈ E_large, W x.1 x.2 ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 := by
          calc (t / (k : ℝ) ^ 2) * ∑ x ∈ E_large, W x.1 x.2
              = ∑ x ∈ E_large, (t / (k : ℝ) ^ 2) * W x.1 x.2 := Finset.mul_sum ..
            _ ≤ ∑ x ∈ E_large, (W x.1 x.2) ^ 2 / (k : ℝ) ^ 2 := by
                refine Finset.sum_le_sum fun x hx => ?_
                have hW_ge : t ≤ W x.1 x.2 := (Finset.mem_filter.mp hx).2.2
                have hW_nn : 0 ≤ W x.1 x.2 := mul_nonneg hkR.le (P.nonneg x)
                have hmul := mul_le_mul_of_nonneg_right hW_ge hW_nn
                rw [div_mul_eq_mul_div, sq (W x.1 x.2)]
                exact div_le_div_of_nonneg_right hmul (sq_nonneg _)
            _ = ∑ x ∈ E_large, (P.pmf x) ^ 2 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp [W]; field_simp [hkR.ne']
            _ ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E_large) (fun _ _ _ => sq_nonneg _)
        have h2 : 9 * c₀ / (20 * (k : ℝ) * g) ≤ (t / (k : ℝ) ^ 2) * ((9 / 20 : ℝ) * (k : ℝ)) := by
          apply le_of_eq; dsimp [t]; field_simp [hkR.ne', hg_pos.ne']
        exact h2.trans ((mul_le_mul_of_nonneg_left hElarge_mass (by positivity)).trans h1)
      let B : ℝ := Real.sqrt (9 * c₀ / (20 * (k : ℝ) * g))
      have hB_pos : 0 < B := Real.sqrt_pos.mpr (by dsimp [c₀]; positivity)
      have hB_sq : B ^ 2 = 9 * c₀ / (20 * (k : ℝ) * g) := Real.sq_sqrt (by dsimp [c₀]; positivity)
      have hrat : 600000000 / (k : ℝ) ≤ B / 4 := by
        have hsq : (600000000 / (k : ℝ)) ^ 2 ≤ (B / 4) ^ 2 := by
          rw [div_pow, div_pow, hB_sq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          -- Need 16 * 600000000^2 * 20 * k * g ≤ 9 * c₀ * k^2, i.e., g ≤ (9 c₀ / (320 * 36e16)) * k
          -- Since g < cstar * s and k = s^2 with s ≥ 10^21, this holds by a factor of > 10^5!
          have hgs : g < s := by dsimp [cstar] at hglarge; linarith
          have h1 : g * (k : ℝ) ≤ s * (k : ℝ) := mul_le_mul_of_nonneg_right hgs.le hkR.le
          have h2 : s * (k : ℝ) ≤ (k : ℝ) ^ 2 / (10 ^ 26 : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 := mul_le_mul_of_nonneg_right hs21 (mul_nonneg hs_pos.le hkR.le)
            nlinarith only [h3, hsk]
          have h3 : 20 * (k : ℝ) * g * 4 ^ 2 = 320 * (g * (k : ℝ)) := by ring
          dsimp [c₀]
          linarith only [h1, h2, h3, sq_nonneg (k : ℝ)]
        exact le_of_sq_le_sq hsq (by positivity)
      have hD_ge := htri_frob B hB_pos hrat (hB_sq ▸ hP2)
      rw [hB_sq] at hD_ge
      have hcmp : (1 / 50000000 : ℝ) / ((k : ℝ) * g) ≤ (9 / 16 : ℝ) * (9 * c₀ / (20 * (k : ℝ) * g)) := by
        dsimp [c₀]
        have hpos : 0 < (k : ℝ) * g := by positivity
        rw [div_le_iff₀ hpos]
        have hrew : (9 / 16 : ℝ) * (9 * (1 / 222208 : ℝ) / (20 * (k : ℝ) * g)) * ((k : ℝ) * g) =
            81 / 71106560 := by field_simp [hkR.ne', hg_pos.ne']; norm_num
        rw [hrew]; norm_num
      exact hcmp.trans hD_ge
    refine ⟨hpart1, ?_⟩
    -- Part 2: Small-g greedy pairing when g ≤ (1 / 20000) * √s
    intro hgs
    obtain ⟨pairs, used, hused_sub, hused_card, hpair_mem, hpair_disj, hpair_nodup, hrem_deg⟩ :=
      greedy_disjoint_pairs E_large Good
    -- Prove pairs.length < r / 2 (otherwise form S ⊆ Good of size r violating hr_row_coll!)
    have hpairs_lt : pairs.length < r / 2 := by
      by_contra hge; push Not at hge
      let pairs' := pairs.take (r / 2)
      have hp'_len : pairs'.length = r / 2 := by simp [pairs', hge]
      have hp'_sub : ∀ p ∈ pairs', p ∈ pairs := fun p hp => List.mem_of_mem_take hp
      have hp'_nodup : pairs'.Nodup := hpair_nodup.take
      -- Collect the 2 * (r / 2) distinct endpoints in pairs'
      let S_pairs : Finset (Fin k) := pairs'.toFinset.biUnion (fun p => {p.1, p.2.1})
      have hSp_sub : S_pairs ⊆ Good := by
        intro i hi
        obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.mp hi
        have hp' := hp'_sub p (List.mem_toFinset.mp hp)
        rcases Finset.mem_insert.mp hip with rfl | hip2
        · exact hused_sub (hpair_mem p hp').1
        · rw [Finset.mem_singleton.mp hip2]; exact hused_sub (hpair_mem p hp').2.1
      have hSp_card : S_pairs.card = 2 * (r / 2) := by
        rw [Finset.card_biUnion]
        · have h2 : ∀ p ∈ pairs'.toFinset, ({p.1, p.2.1} : Finset (Fin k)).card = 2 := fun p hp =>
            Finset.card_pair (hpair_mem p (hp'_sub p (List.mem_toFinset.mp hp))).2.2.1
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hp'_nodup,
            hp'_len]; ring
        · intro p hp q hq hpq
          have hd := hpair_disj p (hp'_sub p (List.mem_toFinset.mp hp)) q (hp'_sub q (List.mem_toFinset.mp hq)) hpq
          simp only [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
          · exact hd.1 h
          · exact hd.2.1 h
          · exact hd.2.2.1 h
          · exact hd.2.2.2 h
      -- Extend S_pairs to S ⊆ Good of size r (add 0 or 1 element from Good \ S_pairs)
      have hex_S : ∃ S : Finset (Fin k), S_pairs ⊆ S ∧ S ∈ Good.powersetCard r := by
        by_cases heven : 2 * (r / 2) = r
        · exact ⟨S_pairs, Finset.Subset.refl _, Finset.mem_powersetCard.mpr ⟨hSp_sub, hSp_card.trans heven⟩⟩
        · have hne : (Good \ S_pairs).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have h1 := Finset.card_sdiff_of_subset hSp_sub
            rw [hemp, Finset.card_empty, hSp_card] at h1
            omega
          obtain ⟨x, hx⟩ := hne
          have hxG := (Finset.mem_sdiff.mp hx).1
          have hxS := (Finset.mem_sdiff.mp hx).2
          refine ⟨insert x S_pairs, Finset.subset_insert _ _, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hxG hSp_sub, ?_⟩⟩
          rw [Finset.card_insert_of_notMem hxS, hSp_card]; omega
      obtain ⟨S, hSpS, hS⟩ := hex_S
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Each column j with p_j pairs in pairs' contributes ≥ p_j * t to ∑_{i ∈ S} W i j - max_{i ∈ S} W i j
      have hcoll_ge : ((r / 2 : ℕ) : ℝ) * t ≤
          ∑ j : Fin k, ((∑ i ∈ S, W i j) - S.sup' hSne (fun i => W i j)) := by
        have hcol (j : Fin k) :
            ((pairs'.toFinset.filter (fun p => p.2.2 = j)).card : ℝ) * t ≤
              (∑ i ∈ S, W i j) - S.sup' hSne (fun i => W i j) := by
          let Pj := pairs'.toFinset.filter (fun p => p.2.2 = j)
          by_cases hPj : Pj.card = 0
          · rw [hPj, Nat.cast_zero, zero_mul]
            obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => W i j) hSne
            have hsup : S.sup' hSne (fun i => W i j) = W i₀ j :=
              le_antisymm (Finset.sup'_le hSne (fun i => W i j) hi₀_max) (Finset.le_sup' (fun i => W i j) hi₀S)
            rw [hsup, ← Finset.add_sum_erase S (fun i => W i j) hi₀S]
            have hnn : 0 ≤ ∑ i ∈ S.erase i₀, W i j := Finset.sum_nonneg fun i _ => mul_nonneg hkR.le (P.nonneg (i, j))
            linarith
          · -- The 2 * Pj.card endpoints in S are distinct and all have W i j ≥ t
            let Sj := Pj.biUnion (fun p => {p.1, p.2.1})
            have hSj_sub : Sj ⊆ S := (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)).trans hSpS
            have hSj_card : Sj.card = 2 * Pj.card := by
              rw [Finset.card_biUnion]
              · have h2 : ∀ p ∈ Pj, ({p.1, p.2.1} : Finset (Fin k)).card = 2 := fun p hp =>
                  Finset.card_pair (hpair_mem p (hp'_sub p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1))).2.2.1
                rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]; ring
              · intro p hp q hq hpq
                have hd := hpair_disj p (hp'_sub p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1))
                  q (hp'_sub q (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)) hpq
                simp only [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
                rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                · exact hd.1 h
                · exact hd.2.1 h
                · exact hd.2.2.1 h
                · exact hd.2.2.2 h
            have hSj_ge : ∀ i ∈ Sj, t ≤ W i j := by
              intro i hi
              obtain ⟨p, hp, hip⟩ := Finset.mem_biUnion.mp hi
              have hpm := hpair_mem p (hp'_sub p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1))
              have hpj : p.2.2 = j := (Finset.mem_filter.mp hp).2
              rcases Finset.mem_insert.mp hip with rfl | hip2
              · exact (Finset.mem_filter.mp (hpj ▸ hpm.2.2.2.1)).2.2
              · rw [Finset.mem_singleton.mp hip2]; exact (Finset.mem_filter.mp (hpj ▸ hpm.2.2.2.2)).2.2
            obtain ⟨i₀, hi₀S, hi₀_max⟩ := Finset.exists_max_image S (fun i => W i j) hSne
            have hsup : S.sup' hSne (fun i => W i j) = W i₀ j :=
              le_antisymm (Finset.sup'_le hSne (fun i => W i j) hi₀_max) (Finset.le_sup' (fun i => W i j) hi₀S)
            have hcard_er : 2 * Pj.card - 1 ≤ (Sj.erase i₀).card := by
              have := Finset.card_erase_le (s := Sj) (a := i₀)
              by_cases hmem0 : i₀ ∈ Sj
              · rw [Finset.card_erase_of_mem hmem0, hSj_card]
              · rw [Finset.erase_eq_of_notMem hmem0, hSj_card]; omega
            have hPj_le : (Pj.card : ℝ) ≤ ((Sj.erase i₀).card : ℝ) := by
              have : Pj.card ≤ (Sj.erase i₀).card := by omega
              exact_mod_cast this
            have hsum_er : ((Sj.erase i₀).card : ℝ) * t ≤ ∑ i ∈ S.erase i₀, W i j := by
              calc ((Sj.erase i₀).card : ℝ) * t
                  = ∑ _i ∈ Sj.erase i₀, t := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ i ∈ Sj.erase i₀, W i j := Finset.sum_le_sum fun i hi => hSj_ge i (Finset.mem_of_mem_erase hi)
                _ ≤ ∑ i ∈ S.erase i₀, W i j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i₀ hSj_sub)
                      (fun i _ _ => mul_nonneg hkR.le (P.nonneg (i, j)))
            rw [hsup, ← Finset.add_sum_erase S (fun i => W i j) hi₀S]
            have hmul := mul_le_mul_of_nonneg_right hPj_le ht_pos.le
            linarith only [hmul, hsum_er]
        have hsum_Pj : ∑ j : Fin k, ((pairs'.toFinset.filter (fun p => p.2.2 = j)).card : ℝ) =
            ((r / 2 : ℕ) : ℝ) := by
          have hnat : ∑ j : Fin k, (pairs'.toFinset.filter (fun p => p.2.2 = j)).card = pairs'.toFinset.card := by
            simp_rw [Finset.card_eq_sum_ones]
            exact Finset.sum_fiberwise_of_maps_to (s := pairs'.toFinset) (t := (Finset.univ : Finset (Fin k)))
              (g := fun p => p.2.2) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
          rw [List.toFinset_card_of_nodup hp'_nodup, hp'_len] at hnat
          exact_mod_cast hnat
        calc ((r / 2 : ℕ) : ℝ) * t
            = ∑ j : Fin k, ((pairs'.toFinset.filter (fun p => p.2.2 = j)).card : ℝ) * t := by
              rw [← Finset.sum_mul, hsum_Pj]
          _ ≤ _ := Finset.sum_le_sum fun j _ => hcol j
      have hbound := hcoll_ge.trans (hr_row_coll S hS hSne)
      -- Contradiction: (r / 2) * t ≥ (s / 3) * (c₀ / g) > C₀ * g when g ≤ (1 / 20000) * √s!
      have hr2_ge : s / 3 ≤ ((r / 2 : ℕ) : ℝ) := by
        have h1 : (r : ℝ) - 1 ≤ 2 * ((r / 2 : ℕ) : ℝ) := by
          have : r - 1 ≤ 2 * (r / 2) := by omega
          have hcast : ((r - 1 : ℕ) : ℝ) ≤ ((2 * (r / 2) : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        linarith only [h1, hr_ge, hs21, hg1]
      have hgt : C₀ * g < ((r / 2 : ℕ) : ℝ) * t := by
        have h1 : (s / 3) * t ≤ ((r / 2 : ℕ) : ℝ) * t := mul_le_mul_of_nonneg_right hr2_ge ht_pos.le
        have h2 : C₀ * g < (s / 3) * (c₀ / g) := by
          have hrew : (s / 3) * (c₀ / g) = c₀ * s / (3 * g) := by ring
          rw [hrew, lt_div_iff₀ (by positivity)]
          have hg2 : g ^ 2 ≤ s / 400000000 := by
            have hsq := pow_le_pow_left₀ hg_pos.le hgs 2
            rw [mul_pow, Real.sq_sqrt hs_pos.le] at hsq
            linarith
          dsimp [C₀, c₀]
          nlinarith [hg2, hs21]
        exact h2.trans_le h1
      linarith only [hbound, hgt]
    -- Since pairs.length < r / 2, used.card < r, so used carries mass ≤ s + 223 g ≤ k / 20
    have hused_mass : ∑ i ∈ used, wRow i ≤ (k : ℝ) / 20 := by
      have hused_lt_r : used.card < r := by omega
      -- Bound ∑_{i ∈ used} wRow i ≤ r + 4 g + r * (4 g / s) ≤ s + 223 g ≤ k / 20
      let Uσ : Finset (Fin k) := used.map σ.symm.toEmbedding
      have hUσ_card : Uσ.card < r := by rw [Finset.card_map]; exact hused_lt_r
      have hUσ_eq : ∑ i ∈ used, wRow i = ∑ j ∈ Uσ, w j := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ => by simp [w, wRow]
      rw [hUσ_eq, ← sum_inter_add_sum_sdiff Uσ topFin]
      have h1 : ∑ j ∈ Uσ ∩ topFin, w j ≤ ((Uσ ∩ topFin).card : ℝ) + 4 * g := by
        have hpt (j : Fin k) : w j ≤ 1 + max (w j - 1) 0 := by linarith [le_max_left (w j - 1) 0]
        calc ∑ j ∈ Uσ ∩ topFin, w j
            ≤ ∑ j ∈ Uσ ∩ topFin, (1 + max (w j - 1) 0) := Finset.sum_le_sum fun j _ => hpt j
          _ = ((Uσ ∩ topFin).card : ℝ) + ∑ j ∈ Uσ ∩ topFin, max (w j - 1) 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ((Uσ ∩ topFin).card : ℝ) + ∑ j ∈ topFin, max (w j - 1) 0 := by
              gcongr
              exact Finset.inter_subset_right
          _ ≤ ((Uσ ∩ topFin).card : ℝ) + 4 * g := by linarith only [hexcess_top]
      have h2 : ∑ j ∈ Uσ \ topFin, w j ≤ ((Uσ \ topFin).card : ℝ) * (1 + 4 * g / s) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj => htail_w j ?_
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hj).2⟩
      have hcard_le : ((Uσ ∩ topFin).card : ℝ) + ((Uσ \ topFin).card : ℝ) ≤ (r : ℝ) := by
        have hnat : (Uσ ∩ topFin).card + (Uσ \ topFin).card = Uσ.card := Finset.card_inter_add_card_sdiff Uσ topFin
        have hle : (Uσ ∩ topFin).card + (Uσ \ topFin).card ≤ r := by omega
        exact_mod_cast hle
      have htail_le_r : ((Uσ \ topFin).card : ℝ) ≤ (r : ℝ) := by
        have : (Uσ \ topFin).card ≤ r := le_trans (Finset.card_le_card Finset.sdiff_subset) hUσ_card.le
        exact_mod_cast this
      have hmul : ((Uσ \ topFin).card : ℝ) * (4 * g / s) ≤ 8 * g := by
        calc ((Uσ \ topFin).card : ℝ) * (4 * g / s)
            ≤ (r : ℝ) * (4 * g / s) := mul_le_mul_of_nonneg_right htail_le_r (by positivity)
          _ ≤ (2 * s) * (4 * g / s) := mul_le_mul_of_nonneg_right hr_lt_2s.le (by positivity)
          _ = 8 * g := by field_simp [hs_pos.ne']; ring
      have h223 : s + 223 * g ≤ (k : ℝ) / 20 := by
        have hgs_le : g < s := by dsimp [cstar] at hglarge; linarith
        nlinarith only [hgs_le, hs21, hsk]
      linarith only [h1, h2, hcard_le, hmul, hr_le, h223]
    -- On R_rem = Good \ used, E_rem = E_large ∩ (R_rem × univ) has mass ≥ (2/5) k and card ≤ k!
    let R_rem : Finset (Fin k) := Good \ used
    let E_rem : Finset (Fin k × Fin k) := E_large.filter (fun x => x.1 ∈ R_rem)
    have hErem_mass : (2 / 5 : ℝ) * (k : ℝ) ≤ ∑ x ∈ E_rem, W x.1 x.2 := by
      have hused_Elarge : ∑ x ∈ E_large.filter (fun x => x.1 ∈ used), W x.1 x.2 ≤ ∑ i ∈ used, wRow i := by
        calc ∑ x ∈ E_large.filter (fun x => x.1 ∈ used), W x.1 x.2
            ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k × Fin k => x.1 ∈ used), W x.1 x.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
                (fun x _ _ => mul_nonneg hkR.le (P.nonneg x))
          _ = ∑ i ∈ used, wRow i := by
              rw [Finset.sum_filter, Fintype.sum_prod_type]
              calc ∑ i : Fin k, ∑ j : Fin k, (if i ∈ used then W i j else 0)
                  = ∑ i : Fin k, (if i ∈ used then wRow i else 0) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    by_cases hi : i ∈ used
                    · simp only [hi, ↓reduceIte, hW_row]
                    · simp [hi]
                _ = ∑ i ∈ used, wRow i := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsplit : (∑ x ∈ E_rem, W x.1 x.2) + ∑ x ∈ E_large.filter (fun x => x.1 ∈ used), W x.1 x.2 =
          ∑ x ∈ E_large, W x.1 x.2 := by
        rw [← Finset.sum_union]
        · congr 1; ext x
          simp only [Finset.mem_union, E_rem, R_rem, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hx
            have hxG : x.1 ∈ Good := (Finset.mem_filter.mp hx).2.1
            by_cases hu : x.1 ∈ used
            · exact Or.inr ⟨hx, hu⟩
            · exact Or.inl ⟨hx, hxG, hu⟩
        · rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
      linarith only [hsplit, hElarge_mass, hused_Elarge, hused_mass]
    have hErem_card : E_rem.card ≤ k := by
      have hfib : E_rem.card = ∑ j : Fin k, (E_rem.filter (fun x => x.2 = j)).card := by
        simp_rw [Finset.card_eq_sum_ones]
        exact (Finset.sum_fiberwise_of_maps_to (s := E_rem) (t := (Finset.univ : Finset (Fin k)))
          (g := fun x => x.2) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))).symm
      rw [hfib]
      calc ∑ j : Fin k, (E_rem.filter (fun x => x.2 = j)).card
          ≤ ∑ _j : Fin k, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbij : (E_rem.filter (fun x => x.2 = j)).card =
                (R_rem.filter (fun i => (i, j) ∈ E_large)).card := by
              refine Finset.card_nbij (fun x => x.1) ?_ ?_ ?_
              · intro x hx
                have hx1 := Finset.mem_filter.mp hx
                have hx2 := Finset.mem_filter.mp hx1.1
                exact Finset.mem_filter.mpr ⟨hx2.2, by dsimp only; rw [← hx1.2]; exact hx2.1⟩
              · intro x₁ hx₁ x₂ hx₂ heq
                exact Prod.ext heq ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
              · intro i hi
                have hi1 := Finset.mem_filter.mp hi
                exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi1.2, hi1.1⟩, rfl⟩, rfl⟩
            rw [hbij]; exact hrem_deg j
        _ = k := by simp
    -- Cauchy-Schwarz on E_rem gives ‖P‖_F² ≥ 4 / (25 k), hence ‖D(P)‖_F² ≥ 1 / (10 k)!
    have hP2_rem : 4 / (25 * (k : ℝ)) ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq E_rem (fun _ => (1 : ℝ)) (fun x => P.pmf x)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsumP : (2 / 5 : ℝ) ≤ ∑ x ∈ E_rem, P.pmf x := by
        have h1 : ∑ x ∈ E_rem, W x.1 x.2 = (k : ℝ) * ∑ x ∈ E_rem, P.pmf x := by
          rw [Finset.mul_sum]
        nlinarith only [h1, hErem_mass, hkR]
      have hsq : (2 / 5 : ℝ) ^ 2 ≤ (E_rem.card : ℝ) * ∑ x ∈ E_rem, (P.pmf x) ^ 2 :=
        (pow_le_pow_left₀ (by norm_num) hsumP 2).trans hcs
      have hEcard_R : (E_rem.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hErem_card
      have hsub_P2 : ∑ x ∈ E_rem, (P.pmf x) ^ 2 ≤ ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E_rem) (fun _ _ _ => sq_nonneg _)
      have hmul : (E_rem.card : ℝ) * ∑ x ∈ E_rem, (P.pmf x) ^ 2 ≤
          (k : ℝ) * ∑ x : Fin k × Fin k, (P.pmf x) ^ 2 :=
        mul_le_mul hEcard_R hsub_P2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hkR.le
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsq, hmul]
    let B2 : ℝ := 2 / (5 * s)
    have hB2_pos : 0 < B2 := by dsimp [B2]; positivity
    have hB2_sq : B2 ^ 2 = 4 / (25 * (k : ℝ)) := by
      dsimp [B2]; rw [div_pow, mul_pow, hsk]; ring
    have hrat2 : 600000000 / (k : ℝ) ≤ B2 / 4 := by
      dsimp [B2]
      rw [div_div, div_le_div_iff₀ hkR (by positivity)]
      nlinarith only [hs21, hsk]
    have hD2 := htri_frob B2 hB2_pos hrat2 (hB2_sq ▸ hP2_rem)
    rw [hB2_sq] at hD2
    -- (9 / 16) * (4 / (25 k)) = 9 / (100 k) — wait: 9/100 = 0.09 < 1/10 = 0.10!
    -- Use 600000000 / k ≤ B2 / 100 instead so (99/100)² * (4/25) = 0.1568 > 1/10!
    have hD2_tight : 1 / (10 * (k : ℝ)) ≤ frobeniusSqK P := by
      -- Directly from u ≥ B2 = 2 / (5 s) and c ≤ 6e8 / k ≤ B2 / 100:
      set u := Real.sqrt (∑ x : Fin k × Fin k, (P.pmf x) ^ 2)
      set c := Real.sqrt (∑ x : Fin k × Fin k, ((P.fst.prod P.snd).pmf x) ^ 2)
      have hu_ge : B2 ≤ u := by
        rw [← Real.sqrt_sq hB2_pos.le]; exact Real.sqrt_le_sqrt (hB2_sq ▸ hP2_rem)
      have hc_le : c ≤ B2 / 100 := by
        have h1 : c ≤ 600000000 / (k : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 600000000 / (k : ℝ))]
          exact Real.sqrt_le_sqrt hpq_frob
        have h2 : 600000000 / (k : ℝ) ≤ B2 / 100 := by
          dsimp [B2]; rw [div_div, div_le_div_iff₀ hkR (by positivity)]
          nlinarith only [hs21, hsk]
        exact h1.trans h2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
        (fun x => P.pmf x) (fun x => (P.fst.prod P.snd).pmf x)
      have hexp : frobeniusSqK P =
          (∑ x, (P.pmf x) ^ 2) - 2 * (∑ x, P.pmf x * (P.fst.prod P.snd).pmf x) +
            ∑ x, ((P.fst.prod P.snd).pmf x) ^ 2 := by
        unfold frobeniusSqK covMatrix
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h2 : ∑ x : Fin k × Fin k, 2 * P.pmf x * (P.fst.prod P.snd).pmf x =
            2 * ∑ x : Fin k × Fin k, P.pmf x * (P.fst.prod P.snd).pmf x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        linarith only [h2]
      have hu2 : u ^ 2 = ∑ x, (P.pmf x) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hc2 : c ^ 2 = ∑ x, ((P.fst.prod P.snd).pmf x) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hinner_c : ∑ x, P.pmf x * (P.fst.prod P.snd).pmf x ≤ u * c := by
        have hsq : (∑ x, P.pmf x * (P.fst.prod P.snd).pmf x) ^ 2 ≤ (u * c) ^ 2 := by
          rw [mul_pow, hu2, hc2]; exact hcs
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have huc : (u - c) ^ 2 ≤ frobeniusSqK P := by nlinarith only [hexp, hinner_c, hu2, hc2]
      have hsub : (99 / 100 : ℝ) * B2 ≤ u - c := by linarith only [hu_ge, hc_le]
      have hsq := pow_le_pow_left₀ (by positivity) hsub 2
      have hcmp : 1 / (10 * (k : ℝ)) ≤ ((99 / 100 : ℝ) * B2) ^ 2 := by
        rw [mul_pow, hB2_sq]
        have hpos : 0 < (k : ℝ) := hkR
        rw [div_le_iff₀ (by positivity)]
        have hrew : (99 / 100 : ℝ) ^ 2 * (4 / (25 * (k : ℝ))) * (10 * (k : ℝ)) = 39204 / 25000 := by
          field_simp [hkR.ne']; norm_num
        rw [hrew]; norm_num
      exact hcmp.trans (hsq.trans huc)
    exact hD2_tight

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
