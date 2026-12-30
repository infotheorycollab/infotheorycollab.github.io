import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.Basic

/-!
# Lemma 1 (rank-moment inequalities for the ML error)

For a codebook `C` with output laws `P_i`, the ML error `P`, the pairwise overlap
`T₂ = (1/M) ∑_{i<j} ∑_y min(P_i, P_j)` and the triple overlap
`T₃ = (1/M) ∑_{i<j<k} ∑_y min(P_i, P_j, P_k)` satisfy
`T₂² ≤ P (T₂ + 2 T₃)`, `P ≤ T₂`, `T₂ - T₃ ≤ P`.

We write the overlap sums over ordered tuples of distinct indices (`T₂ = (1/(2M)) ∑_{i≠j}`,
`T₃ = (1/(6M)) ∑_{i,j,k distinct}`) and prove these agree with the `i < j (< k)` forms
(`T2_eq_lt`, `T3_eq_lt`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

section Rank

variable {M : ℕ}

/-- `j ≺ i` : `j` is ranked above `i` (larger value, ties broken by smaller index). -/
def prec (a : Fin M → ℝ) (j i : Fin M) : Prop := toLex (-a j, j) < toLex (-a i, i)

noncomputable instance (a : Fin M → ℝ) : DecidableRel (prec a) := fun j i => by
  unfold prec; exact Classical.dec _

/-- Rank of `i`: number of indices ranked strictly above it. -/
noncomputable def rank (a : Fin M → ℝ) (i : Fin M) : ℕ :=
  (Finset.univ.filter (fun j => prec a j i)).card

lemma prec_irrefl (a : Fin M → ℝ) (i : Fin M) : ¬ prec a i i := lt_irrefl _

lemma prec_asymm {a : Fin M → ℝ} {i j : Fin M} (h : prec a j i) : ¬ prec a i j :=
  lt_asymm h

lemma prec_total (a : Fin M → ℝ) {i j : Fin M} (hij : i ≠ j) : prec a j i ∨ prec a i j := by
  unfold prec
  rcases lt_trichotomy (toLex (-a j, j)) (toLex (-a i, i)) with h | h | h
  · exact Or.inl h
  · exfalso; apply hij
    have := congrArg (fun p => (ofLex p).2) h
    simpa using this.symm
  · exact Or.inr h

lemma le_of_prec {a : Fin M → ℝ} {i j : Fin M} (h : prec a j i) : a i ≤ a j := by
  unfold prec at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, -⟩ <;> linarith

lemma prec_trans {a : Fin M → ℝ} {i j k : Fin M} (h1 : prec a k j) (h2 : prec a j i) :
    prec a k i := lt_trans h1 h2

/-- `rank i * a i = ∑_j [j ≺ i] a i`. -/
lemma rank_mul (a : Fin M → ℝ) (i : Fin M) :
    (rank a i : ℝ) * a i = ∑ j, if prec a j i then a i else 0 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Per-output identity: `∑_{i ≠ j} min(a_i, a_j) = 2 ∑_i rank_i a_i`. -/
lemma sum_ne_min_eq (a : Fin M → ℝ) :
    ∑ i, ∑ j, (if i ≠ j then min (a i) (a j) else 0) = 2 * ∑ i, (rank a i : ℝ) * a i := by
  have hpt : ∀ i j, (if i ≠ j then min (a i) (a j) else 0) =
      (if prec a j i then a i else 0) + (if prec a i j then a j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [prec_irrefl]
    · rw [if_pos hij]
      rcases prec_total a hij with h | h
      · rw [if_pos h, if_neg (prec_asymm h), min_eq_left (le_of_prec h)]; ring
      · rw [if_pos h, if_neg (prec_asymm h), min_eq_right (le_of_prec h)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, rank_mul]
  rw [Finset.sum_comm (f := fun i j => if prec a i j then a j else 0)]
  ring

/-- Per-output identity: `∑_{i,j,k distinct} min = 3 ∑_i rank_i (rank_i - 1) a_i`. -/
lemma sum_distinct_min3_eq (a : Fin M → ℝ) :
    ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then min (min (a i) (a j)) (a k) else 0) =
      3 * ∑ i, ((rank a i : ℝ) * ((rank a i : ℝ) - 1)) * a i := by
  set f : Fin M → Fin M → Fin M → ℝ :=
    fun i j k => if prec a j i ∧ prec a k i ∧ j ≠ k then a i else 0 with hf
  have hpt : ∀ i j k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then min (min (a i) (a j)) (a k) else 0) =
      f i j k + f j i k + f k i j := by
    intro i j k
    simp only [hf]
    by_cases hd : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · obtain ⟨hij, hjk, hik⟩ := hd
      rw [if_pos ⟨hij, hjk, hik⟩]
      rcases prec_total a hij with h1 | h1 <;> rcases prec_total a hjk with h2 | h2 <;>
        rcases prec_total a hik with h3 | h3
      all_goals first
        | (exfalso; exact prec_irrefl a _ (prec_trans (prec_trans h1 h2) h3))
        | (exfalso; exact prec_irrefl a _ (prec_trans (prec_trans h3 h2) h1))
        | skip
      all_goals
        simp only [h1, h2, h3, prec_asymm h1, prec_asymm h2, prec_asymm h3, hij, hjk, hik,
          Ne.symm hij, Ne.symm hjk, Ne.symm hik, ne_eq, not_false_eq_true, and_self, and_true,
          true_and, and_false, false_and, if_true, if_false]
      all_goals
        first
        | (have e1 := le_of_prec h1; have e2 := le_of_prec h2; have e3 := le_of_prec h3
           simp only [min_def]; split_ifs <;> linarith)
    · have hd' : i = j ∨ j = k ∨ i = k := by tauto
      rw [if_neg hd]
      rcases hd' with h | h | h
      · subst h; simp [prec_irrefl]
      · subst h; simp [prec_irrefl]
      · subst h; simp [prec_irrefl]
  have hcount : ∀ i, ∑ j, ∑ k, f i j k = ((rank a i : ℝ) * ((rank a i : ℝ) - 1)) * a i := by
    intro i
    set S := Finset.univ.filter (fun j => prec a j i) with hS
    have hinner : ∀ j, ∑ k, f i j k = if prec a j i then ((rank a i : ℝ) - 1) * a i else 0 := by
      intro j
      simp only [hf]
      by_cases hj : prec a j i
      · rw [if_pos hj]
        have : ∑ k, (if prec a j i ∧ prec a k i ∧ j ≠ k then a i else 0) =
            ∑ k ∈ S.erase j, a i := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hS, ne_eq]
          constructor
          · rintro ⟨-, h1, h2⟩; exact ⟨fun h => h2 h.symm, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨hj, h2, fun h => h1 h.symm⟩
        rw [this, Finset.sum_const, Finset.card_erase_of_mem (by simp [hS, hj]), nsmul_eq_mul,
          Nat.cast_sub (Finset.card_pos.mpr ⟨j, by simp [hS, hj]⟩), Nat.cast_one]
        rfl
      · rw [if_neg hj]
        exact Finset.sum_eq_zero fun k _ => by rw [if_neg (by tauto)]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [rank]; ring
  calc ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then min (min (a i) (a j)) (a k) else 0)
      = ∑ i, ∑ j, ∑ k, f i j k + ∑ i, ∑ j, ∑ k, f j i k + ∑ i, ∑ j, ∑ k, f k i j := by
        simp_rw [hpt, Finset.sum_add_distrib]
    _ = 3 * ∑ i, ∑ j, ∑ k, f i j k := by
        have e2 : ∑ i, ∑ j, ∑ k, f j i k = ∑ i, ∑ j, ∑ k, f i j k := by rw [Finset.sum_comm]
        have e3 : ∑ i, ∑ j, ∑ k, f k i j = ∑ i, ∑ j, ∑ k, f i j k := by
          have h1 : ∀ i, ∑ j, ∑ k, f k i j = ∑ k, ∑ j, f k i j := fun i => by
            rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun i _ => h1 i]
          rw [Finset.sum_comm]
        rw [e2, e3]; ring
    _ = _ := by simp_rw [hcount]

/-- The top-ranked index exists, is unique, and carries the maximum. -/
lemma sum_sub_max_eq [NeZero M] (a : Fin M → ℝ) :
    ∑ i, a i - Finset.univ.sup' Finset.univ_nonempty a =
      ∑ i, if 1 ≤ rank a i then a i else 0 := by
  set m := Finset.univ.sup' Finset.univ_nonempty a
  set S := Finset.univ.filter (fun i => a i = m)
  have hSne : S.Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    exact ⟨i, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi.symm⟩
  set i0 := S.min' hSne
  have hi0 : a i0 = m := by
    have := S.min'_mem hSne; simp [S] at this; exact this
  have hrank0 : rank a i0 = 0 := by
    unfold rank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    unfold prec at hj
    rw [Prod.Lex.toLex_lt_toLex] at hj
    have hjm : a j ≤ m := Finset.le_sup' a (Finset.mem_univ j)
    rcases hj with h | ⟨h, h'⟩
    · linarith
    · have : a j = m := by linarith
      have := S.min'_le j (by simp [S, this])
      exact absurd h' (not_lt.mpr this)
  have huniq : ∀ i, rank a i = 0 → i = i0 := by
    intro i hi
    by_contra hne
    rcases prec_total a hne with h | h
    · have : i0 ∈ Finset.univ.filter (fun j => prec a j i) := by simp [h]
      unfold rank at hi
      rw [Finset.card_eq_zero] at hi
      simp [hi] at this
    · have : i ∈ Finset.univ.filter (fun j => prec a j i0) := by simp [h]
      unfold rank at hrank0
      rw [Finset.card_eq_zero] at hrank0
      simp [hrank0] at this
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0), hi0, add_sub_cancel_right,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i0), hrank0]
  simp only [Nat.one_ne_zero, nonpos_iff_eq_zero, if_false, add_zero, Nat.lt_irrefl]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : rank a i ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (huniq i h)
  rw [if_pos (Nat.one_le_iff_ne_zero.mpr this)]

end Rank

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Exact pairwise overlap `T₂(C) = (1/M) ∑_{i<j} ∑_y min(P_i, P_j)`, written as
`(1/(2M)) ∑_{i ≠ j}` (see `T2_eq_lt`). -/
noncomputable def T2 (W : DMC α β) {n M : ℕ} (C : Fin M → Fin n → α) : ℝ :=
  (1 / (2 * (M : ℝ))) * ∑ i, ∑ j, if i ≠ j then
    ∑ y : Fin n → β, min (law W (C i) y) (law W (C j) y) else 0

/-- Exact triple overlap `T₃(C) = (1/M) ∑_{i<j<k} ∑_y min(P_i,P_j,P_k)`, written as
`(1/(6M)) ∑_{i,j,k distinct}` (see `T3_eq_lt`). -/
noncomputable def T3 (W : DMC α β) {n M : ℕ} (C : Fin M → Fin n → α) : ℝ :=
  (1 / (6 * (M : ℝ))) * ∑ i, ∑ j, ∑ k, if i ≠ j ∧ j ≠ k ∧ i ≠ k then
    ∑ y : Fin n → β, min (min (law W (C i) y) (law W (C j) y)) (law W (C k) y) else 0

/-- For a symmetric `g`, `∑_{i ≠ j} g = 2 ∑_{i<j} g`. -/
lemma sum_ne_eq_two_sum_lt {M : ℕ} (g : Fin M → Fin M → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i ≠ j then g i j else 0) = 2 * ∑ i, ∑ j, (if i < j then g i j else 0) := by
  have h : ∀ i j, (if i ≠ j then g i j else 0) =
      (if i < j then g i j else 0) + (if j < i then g j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hg i j]
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then g j i else 0)]
  ring

lemma T2_eq_lt (W : DMC α β) {n M : ℕ} [NeZero M] (C : Fin M → Fin n → α) :
    T2 W C = (1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then
      ∑ y : Fin n → β, min (law W (C i) y) (law W (C j) y) else 0 := by
  unfold T2
  rw [sum_ne_eq_two_sum_lt _ (fun i j => by simp_rw [min_comm])]
  have : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

/-- **Lemma 1** (rank-moment inequalities). -/
theorem rank_moment (W : DMC α β) {n M : ℕ} [NeZero M] (C : Fin M → Fin n → α) :
    T2 W C ^ 2 ≤ mlError W C * (T2 W C + 2 * T3 W C) ∧
      mlError W C ≤ T2 W C ∧ T2 W C - T3 W C ≤ mlError W C := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set a : (Fin n → β) → Fin M → ℝ := fun y i => law W (C i) y
  set r : (Fin n → β) → Fin M → ℝ := fun y i => (rank (a y) i : ℝ)
  set ind : (Fin n → β) → Fin M → ℝ := fun y i => if 1 ≤ rank (a y) i then 1 else 0
  have ha : ∀ y i, 0 ≤ a y i := fun y i => law_nonneg W _ _
  -- exact expressions
  have hP : (M : ℝ) * mlError W C = ∑ y, ∑ i, ind y i * a y i := by
    have htot : ∑ y : Fin n → β, ∑ i, a y i = M := by
      rw [Finset.sum_comm]; simp [a, law_sum]
    have : ∑ y, ∑ i, ind y i * a y i = ∑ y, (∑ i, a y i - Finset.univ.sup' Finset.univ_nonempty
        (a y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_sub_max_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ind]; split_ifs <;> ring
    rw [this, Finset.sum_sub_distrib, htot, mlError]
    field_simp
    try rfl
  have hT2 : (M : ℝ) * T2 W C = ∑ y, ∑ i, r y i * a y i := by
    unfold T2
    have : ∑ i, ∑ j, (if i ≠ j then ∑ y, min (law W (C i) y) (law W (C j) y) else 0) =
        ∑ y, ∑ i, ∑ j, (if i ≠ j then min (a y i) (a y j) else 0) := by
      rw [Finset.sum_comm (γ := Fin n → β)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (γ := Fin n → β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [a]
    rw [this]
    simp_rw [sum_ne_min_eq]
    rw [← Finset.mul_sum]
    field_simp
    try rfl
  have hT3 : (M : ℝ) * T3 W C = (1 / 2) * ∑ y, ∑ i, (r y i * (r y i - 1)) * a y i := by
    unfold T3
    have : ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
        ∑ y, min (min (law W (C i) y) (law W (C j) y)) (law W (C k) y) else 0) =
        ∑ y, ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          min (min (a y i) (a y j)) (a y k) else 0) := by
      rw [Finset.sum_comm (γ := Fin n → β)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (γ := Fin n → β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm (γ := Fin n → β)]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [a]
    rw [this]
    simp_rw [sum_distinct_min3_eq]
    rw [← Finset.mul_sum]
    field_simp
    ring
  -- pointwise facts about ranks
  have hrind : ∀ y i, r y i * ind y i = r y i := by
    intro y i; simp only [r, ind]; split_ifs with h
    · ring
    · have : rank (a y) i = 0 := by omega
      simp [this]
  have hind_le : ∀ y i, ind y i ≤ r y i := by
    intro y i; simp only [r, ind]; split_ifs with h
    · exact_mod_cast h
    · positivity
  have hmid : ∀ y i, r y i - (1 / 2) * (r y i * (r y i - 1)) ≤ ind y i := by
    intro y i; simp only [r, ind]
    set k := rank (a y) i
    split_ifs with h
    · have hk2 : (0 : ℝ) ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · have : k = 1 := by omega
          simp [this]
        · have : (2 : ℝ) ≤ k := by exact_mod_cast h2
          nlinarith
      nlinarith [hk2]
    · have : k = 0 := by omega
      simp [this]
  -- Cauchy–Schwarz
  have hCS : (∑ y, ∑ i, r y i * a y i) ^ 2 ≤
      (∑ y, ∑ i, ind y i * a y i) * (∑ y, ∑ i, (r y i) ^ 2 * a y i) := by
    simp_rw [← Fintype.sum_prod_type']
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin n → β) × Fin M))
      (fun p => ind p.1 p.2 * Real.sqrt (a p.1 p.2)) (fun p => r p.1 p.2 * Real.sqrt (a p.1 p.2))
    convert this using 2
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hs := Real.mul_self_sqrt (ha p.1 p.2)
      calc r p.1 p.2 * a p.1 p.2 = (r p.1 p.2 * ind p.1 p.2) *
            (Real.sqrt (a p.1 p.2) * Real.sqrt (a p.1 p.2)) := by rw [hrind, hs]
        _ = _ := by ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hs := Real.sq_sqrt (ha p.1 p.2)
      have hi2 : ind p.1 p.2 ^ 2 = ind p.1 p.2 := by simp only [ind]; split_ifs <;> norm_num
      rw [mul_pow, hs, hi2]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (ha p.1 p.2)]
  have hsq : ∑ y, ∑ i, (r y i) ^ 2 * a y i =
      ∑ y, ∑ i, r y i * a y i + 2 * ((1 / 2) * ∑ y, ∑ i, (r y i * (r y i - 1)) * a y i) := by
    rw [show (2 : ℝ) * ((1 / 2) * ∑ y, ∑ i, (r y i * (r y i - 1)) * a y i) =
      ∑ y, ∑ i, (r y i * (r y i - 1)) * a y i by ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hT2, ← hP] at hCS
    rw [← hT2, ← hT3] at hsq
    rw [hsq] at hCS
    have : (M : ℝ) ^ 2 * T2 W C ^ 2 ≤ (M : ℝ) ^ 2 * (mlError W C * (T2 W C + 2 * T3 W C)) := by
      nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  · have : (M : ℝ) * mlError W C ≤ (M : ℝ) * T2 W C := by
      rw [hP, hT2]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hind_le y i) (ha y i)
    exact le_of_mul_le_mul_left this hM
  · have : (M : ℝ) * (T2 W C - T3 W C) ≤ (M : ℝ) * mlError W C := by
      rw [mul_sub, hP, hT2, hT3, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hmid y i) (ha y i)
      linarith
    exact le_of_mul_le_mul_left this hM

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
