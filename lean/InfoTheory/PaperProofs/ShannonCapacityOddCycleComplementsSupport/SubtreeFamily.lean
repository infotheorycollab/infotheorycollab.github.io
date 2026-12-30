import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeQ

/-!
# The family `P_k` (Theorem 2(a))

For every `k ≥ 3` and every reflection predicate `R`:
* `family_length` — every pattern has length `r_k`;
* `family_pairwise` — the patterns are pairwise fixed-separated;
* `family_weight` — `P_k(2) = 2^{r_k} + 1`;
* `family_stars_le`, `family_stars_attained` — `deg P_k = d_k(4)`, and `d_k(4) < r_k`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

variable {k : ℕ} {R : ℕ → Bool}

theorem lsep_zero_of_hit : ∀ p : List (Option ℕ), hit k p = true →
    lsep k (List.replicate p.length (some 0)) p
  | [], h => by simp [hit] at h
  | c :: p, h => by
    rw [List.length_cons, List.replicate_succ, lsep_cons]
    have h' : (c == some 1 || c == some (2 * k)) = true ∨ hit k p = true := by
      simpa [hit] using h
    rcases h' with hc | hc
    · left
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | rfl
      · exact ⟨0, 1, rfl, rfl, by unfold adjL; omega⟩
      · exact ⟨0, 2 * k, rfl, rfl, by unfold adjL; omega⟩
    · exact Or.inr (lsep_zero_of_hit p hc)

theorem stars_replicate_some (n a : ℕ) : stars (List.replicate n (some a)) = 0 := by
  simp [stars, List.count_replicate]

theorem QF_root_eq (hk : 1 ≤ k) (x : ℕ) :
    QF k R k 1 x 0 false = QF k R (k - 1 + 1) 1 x 0 false := by
  rw [Nat.sub_add_cancel hk]

theorem d_four_lt_r (hk : 3 ≤ k) : d k 4 < r k := by
  unfold r
  have h1 := d_rec (k := k) (m := 1) le_rfl (by omega)
  have h2 := d_rec (k := k) (m := 2) (by norm_num) (by omega)
  have := d_pos k 3
  norm_num at h1 h2
  omega

/-- Root-level patterns: length `r_k`, letters, star bound and a hit. -/
theorem root_props (hk : 3 ≤ k) {x : ℕ} (hx : x = 1 ∨ x = 2) :
    QGood k R k 1 x 0 false := by
  exact allGood (by omega) k 1 x 0 false le_rfl (by omega) (by omega) (by simp)

theorem family_mem {p : List (Option ℕ)} :
    p ∈ family k R ↔ p = List.replicate (r k) (some 0) ∨ p ∈ QF k R k 1 1 0 false ∨
      p ∈ QF k R k 1 2 0 false := by
  simp [family, or_assoc]

theorem family_length (hk : 3 ≤ k) : ∀ p ∈ family k R, p.length = r k := by
  intro p hp
  have e : dF k k 1 = r k := rfl
  rcases family_mem.mp hp with rfl | hp | hp
  · simp
  · rw [← e]; exact ((root_props (R := R) hk (Or.inl rfl)).1 p hp).1
  · rw [← e]; exact ((root_props (R := R) hk (Or.inr rfl)).1 p hp).1

theorem family_stars_le (hk : 3 ≤ k) : ∀ p ∈ family k R, stars p ≤ d k 4 := by
  intro p hp
  rcases family_mem.mp hp with rfl | hp | hp
  · rw [stars_replicate_some]; exact Nat.zero_le _
  · exact ((root_props (R := R) hk (Or.inl rfl)).1 p hp).2.2
  · exact ((root_props (R := R) hk (Or.inr rfl)).1 p hp).2.2

/-- Fixed letters are at most `2k`. -/
theorem family_letters (hk : 3 ≤ k) :
    ∀ p ∈ family k R, ∀ c ∈ p, ∀ a, c = some a → a ≤ 2 * k := by
  intro p hp c hc a hca
  rcases family_mem.mp hp with rfl | hp | hp
  · rw [List.eq_of_mem_replicate hc] at hca; cases hca; omega
  · rcases ((root_props (R := R) hk (Or.inl rfl)).1 p hp).2.1 c hc with h | ⟨b, hb, -, hb2⟩
    · subst h; cases hca
    · rw [hb] at hca; cases hca; exact hb2
  · rcases ((root_props (R := R) hk (Or.inr rfl)).1 p hp).2.1 c hc with h | ⟨b, hb, -, hb2⟩
    · subst h; cases hca
    · rw [hb] at hca; cases hca; exact hb2

/-- Separation between the two root families. -/
theorem root_cross (hk : 3 ≤ k) :
    Cross k (QF k R k 1 1 0 false) (QF k R k 1 2 0 false) := by
  have hk1 : 1 ≤ k := by omega
  have hg := allGood (R := R) hk1 (k - 1)
  have hle : ¬ k ≤ 1 := by omega
  rw [QF_root_eq hk1, QF_root_eq hk1, QF_succ_false hle, QF_succ_false hle]
  have hkf : k ≤ 1 + 1 + (k - 1) := by omega
  -- block decompositions of the four branches
  have D : ∀ a b, ∀ p ∈ branch k R (k - 1) 1 a b 0 (QF k R (k - 1)),
      ∃ u v, p = u ++ v ∧ blk k R (k - 1) (ext (1 + 1) a) (1 + 1) a 0 u ∧
        blk k R (k - 1) (!ext (1 + 1) a) (2 * 1) b (0 + dF k (k - 1) (1 + 1)) v := by
    intro a b p hp
    obtain ⟨u, v, e, hu, hv, -⟩ := mem_branch_blk hp
    exact ⟨u, v, e, hu, hv⟩
  refine cross_append_left (cross_append_right ?_ ?_) (cross_append_right ?_ ?_)
  · refine cross_blocks hk1 hg le_rfl hkf (D _ _) (D _ _) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by decide) (by decide) (by decide) (by decide) ?_
    left; exact ⟨by unfold Nb; omega, by decide⟩
  · refine cross_blocks hk1 hg le_rfl hkf (D _ _) (D _ _) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by decide) (by decide) (by decide) (by decide) ?_
    right; exact ⟨by unfold Nb; omega, by decide⟩
  · refine cross_blocks hk1 hg le_rfl hkf (D _ _) (D _ _) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by decide) (by decide) (by decide) (by decide) ?_
    left; exact ⟨by unfold Nb; omega, by decide⟩
  · refine cross_blocks hk1 hg le_rfl hkf (D _ _) (D _ _) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by decide) (by decide) (by decide) (by decide) ?_
    left; exact ⟨by unfold Nb; omega, by decide⟩

/-- **Theorem 2(a), separation.** The patterns of `P_k` are pairwise fixed-separated. -/
theorem family_pairwise (hk : 3 ≤ k) : (family k R).Pairwise (lsep k) := by
  have G1 := root_props (R := R) hk (Or.inl rfl)
  have G2 := root_props (R := R) hk (Or.inr rfl)
  have e : dF k k 1 = r k := rfl
  unfold family
  refine pairwise_append_of_cross (pairwise_append_of_cross (by simp) G1.2.1 ?_) G2.2.1 ?_
  · intro u hu v hv
    simp only [List.mem_singleton] at hu
    subst hu
    have := lsep_zero_of_hit v (G1.2.2.2.1 rfl v hv)
    rwa [(G1.1 v hv).1, e] at this
  · refine cross_append_left ?_ (root_cross hk)
    intro u hu v hv
    simp only [List.mem_singleton] at hu
    subst hu
    have := lsep_zero_of_hit v (G2.2.2.2.1 rfl v hv)
    rwa [(G2.1 v hv).1, e] at this

/-- **Theorem 2(a), weight identity.** `P_k(2) = 2^{r_k} + 1`. -/
theorem family_weight (hk : 3 ≤ k) :
    ((family k R).map fun p => 2 ^ stars p).sum = 2 ^ r k + 1 := by
  have G1 := root_props (R := R) hk (Or.inl rfl)
  have G2 := root_props (R := R) hk (Or.inr rfl)
  have e : dF k k 1 = r k := rfl
  have hr : 1 ≤ r k := d_pos k 1
  unfold family
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, G1.2.2.2.2,
    G2.2.2.2.2, e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [stars_replicate_some]
  obtain ⟨t, ht⟩ : ∃ t, r k = t + 1 := ⟨r k - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel, pow_succ]
  ring

/-! ## The degree: a pattern with `d_k(4)` stars -/

/-- Some word of `L(m, x, i)` contains a hit. -/
def HasHit (k : ℕ) (R : ℕ → Bool) (f m x i : ℕ) : Prop := ∃ w ∈ LF k R f m x i, hit k w = true

theorem LF_ne_nil : ∀ f m x i, LF k R f m x i ≠ []
  | 0, m, x, i => by simp [LF]
  | f + 1, m, x, i => by
    by_cases h : k ≤ m
    · rw [LF_of_le h]; simp
    · rw [LF_succ_of_lt h]
      have h1 := LF_ne_nil f (m + 1) x i
      have h2 := LF_ne_nil f (2 * m) (2 * x) (i + dF k f (m + 1))
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h1
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h2
      exact List.ne_nil_of_mem (List.mem_append_left _ (mem_prod.mpr ⟨u, hu, v, hv, rfl⟩))

theorem hasHit_left1 {f m x i : ℕ} (h : ¬ k ≤ m) (H : HasHit k R f (m + 1) x i) :
    HasHit k R (f + 1) m x i := by
  obtain ⟨w, hw, hh⟩ := H
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _
    (LF_ne_nil (k := k) (R := R) f (2 * m) (2 * x) (i + dF k f (m + 1)))
  refine ⟨w ++ v, ?_, by rw [hit_append, hh]; rfl⟩
  rw [LF_succ_of_lt h]
  exact List.mem_append_left _ (mem_prod.mpr ⟨w, hw, v, hv, rfl⟩)

theorem hasHit_left2 {f m x i : ℕ} (h : ¬ k ≤ m) (H : HasHit k R f (m + 1) (x + 2) i) :
    HasHit k R (f + 1) m x i := by
  obtain ⟨w, hw, hh⟩ := H
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _
    (LF_ne_nil (k := k) (R := R) f (2 * m) (2 * x - 1) (i + dF k f (m + 1)))
  refine ⟨w ++ v, ?_, by rw [hit_append, hh]; rfl⟩
  rw [LF_succ_of_lt h]
  exact List.mem_append_right _ (mem_prod.mpr ⟨w, hw, v, hv, rfl⟩)

theorem hasHit_right1 {f m x i : ℕ} (h : ¬ k ≤ m)
    (H : HasHit k R f (2 * m) (2 * x) (i + dF k f (m + 1))) : HasHit k R (f + 1) m x i := by
  obtain ⟨v, hv, hh⟩ := H
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (LF_ne_nil (k := k) (R := R) f (m + 1) x i)
  refine ⟨w ++ v, ?_, by rw [hit_append, hh]; simp⟩
  rw [LF_succ_of_lt h]
  exact List.mem_append_left _ (mem_prod.mpr ⟨w, hw, v, hv, rfl⟩)

theorem hasHit_right2 {f m x i : ℕ} (h : ¬ k ≤ m)
    (H : HasHit k R f (2 * m) (2 * x - 1) (i + dF k f (m + 1))) :
    HasHit k R (f + 1) m x i := by
  obtain ⟨v, hv, hh⟩ := H
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (LF_ne_nil (k := k) (R := R) f (m + 1) (x + 2) i)
  refine ⟨w ++ v, ?_, by rw [hit_append, hh]; simp⟩
  rw [LF_succ_of_lt h]
  exact List.mem_append_right _ (mem_prod.mpr ⟨w, hw, v, hv, rfl⟩)

theorem hasHit_leaf {f m x i : ℕ} (h : k ≤ m)
    (hv : leafVal k R m x i = 1 ∨ leafVal k R m x i = 2 * k) : HasHit k R f m x i := by
  refine ⟨_, by rw [LF_of_le h]; exact List.mem_singleton_self _, ?_⟩
  rw [hit_single]; exact hv

/-- Spine for the standard fold at leaf 1: `L(2, 3, 0)` contains a hit. -/
theorem spine_std (hk : 3 ≤ k) (hR : R 1 = false) :
    ∀ j, j ≤ k - 3 → HasHit k R (j + 2) (k - 1 - j) (2 * (k - 1 - j) - 1) 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    refine hasHit_right1 (by omega) ?_
    have e : dF k 1 (k - 1 - 0 + 1) = 1 := dF_of_le (by omega)
    rw [e]
    refine hasHit_leaf (by omega) (Or.inr ?_)
    simp only [Nat.zero_add, Nat.sub_zero, leafVal, hR, Bool.false_eq_true, if_false, fold]
    split_ifs <;> omega
  | succ j ih =>
    intro hj
    refine hasHit_left2 (by omega) ?_
    have e1 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
    have e2 : 2 * (k - 1 - (j + 1)) - 1 + 2 = 2 * (k - 1 - j) - 1 := by omega
    rw [e1, e2]
    exact ih (by omega)

/-- Spine for the reflected fold at leaf 1: `L(2, 2, 0)` contains a hit. -/
theorem spine_refl (hk : 3 ≤ k) (hR : R 1 = true) :
    ∀ j, j ≤ k - 3 → HasHit k R (j + 2) (k - 1 - j) 2 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    refine hasHit_right2 (by omega) ?_
    have e : dF k 1 (k - 1 - 0 + 1) = 1 := dF_of_le (by omega)
    rw [e]
    refine hasHit_leaf (by omega) (Or.inl ?_)
    simp only [Nat.zero_add, Nat.sub_zero, leafVal, hR, if_true, fold]
    split_ifs <;> omega
  | succ j ih =>
    intro hj
    refine hasHit_left1 (by omega) ?_
    have e1 : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
    rw [e1]
    exact ih (by omega)

/-- A freed pattern below a root branch has exactly `d_k(4)` stars. -/
theorem freed_stars (hk : 3 ≤ k) {x : ℕ} (i : ℕ) :
    ∃ v ∈ QF k R (k - 1) 2 x i true, stars v = d k 4 := by
  have e : QF k R (k - 1) 2 x i true = QF k R (k - 2 + 1) 2 x i true := by
    rw [show k - 2 + 1 = k - 1 by omega]
  rw [e, QF_succ_true (by omega)]
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _
    (LF_ne_nil (k := k) (R := R) (k - 2) (2 + 1) (if x = 1 then 3 else 2 * 2) i)
  refine ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  rw [stars_append, stars_replicate_none, dF_eq_d (by norm_num) (by omega)]
  have : stars w = 0 := by
    have := (L_props (R := R) (by omega) (k - 2) (2 + 1) (if x = 1 then 3 else 2 * 2) i
      (by norm_num) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)).1 w hw
    exact this.2.stars_zero
  rw [this]; simp

/-- **Theorem 2(a), degree.** Some pattern of `P_k` has exactly `d_k(4)` stars. -/
theorem family_stars_attained (hk : 3 ≤ k) : ∃ p ∈ family k R, stars p = d k 4 := by
  have hk1 : 1 ≤ k := by omega
  have hle : ¬ k ≤ 1 := by omega
  cases hR : R 1 with
  | false =>
    obtain ⟨w, hw, hh⟩ := spine_std (R := R) hk hR (k - 3) le_rfl
    have e1 : k - 3 + 2 = k - 1 := by omega
    have e2 : k - 1 - (k - 3) = 1 + 1 := by omega
    rw [e1, e2] at hw
    obtain ⟨v, hv, hs⟩ := freed_stars (R := R) hk (x := 1) (0 + dF k (k - 1) (1 + 1))
    refine ⟨w ++ v, family_mem.mpr (Or.inr (Or.inl ?_)), ?_⟩
    · rw [QF_root_eq hk1, QF_succ_false hle]
      refine List.mem_append_right _ ((mem_branch_int (by decide)).mpr ⟨w, hw, v, ?_, rfl⟩)
      rw [hh]; exact hv
    · rw [stars_append, hs]
      have := (L_props (R := R) hk1 (k - 1) (1 + 1) (2 * (1 + 1) - 1) 0 (by norm_num) (by omega)
        (by norm_num) (by norm_num)).1 w hw
      rw [this.2.stars_zero]; simp
  | true =>
    obtain ⟨w, hw, hh⟩ := spine_refl (R := R) hk hR (k - 3) le_rfl
    have e1 : k - 3 + 2 = k - 1 := by omega
    have e2 : k - 1 - (k - 3) = 1 + 1 := by omega
    rw [e1, e2] at hw
    obtain ⟨v, hv, hs⟩ := freed_stars (R := R) hk (x := 4) (0 + dF k (k - 1) (1 + 1))
    refine ⟨w ++ v, family_mem.mpr (Or.inr (Or.inr ?_)), ?_⟩
    · rw [QF_root_eq hk1, QF_succ_false hle]
      refine List.mem_append_left _ ((mem_branch_int (by decide)).mpr ⟨w, hw, v, ?_, rfl⟩)
      rw [hh]; exact hv
    · rw [stars_append, hs]
      have := (L_props (R := R) hk1 (k - 1) (1 + 1) 2 0 (by norm_num) (by omega) (by norm_num)
        (by norm_num)).1 w hw
      rw [this.2.stars_zero]; simp

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
