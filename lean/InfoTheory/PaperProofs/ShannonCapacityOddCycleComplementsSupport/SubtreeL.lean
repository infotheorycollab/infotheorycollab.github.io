import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeLists

/-!
# Invariants of the ordinary lists `L(m, x, i)`

For every fuel `f`, side `m ≥ 1` with `k ≤ m + f` and input `x ∈ [1, 2m]`:
words have length `dF k f m` and letters in `[1, 2k]`, there are `2^{dF k f m - 1}` of them, they
are pairwise separated, and lists for adjacent inputs `x, x + 1` are cross-separated.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

variable {k : ℕ} {R : ℕ → Bool}

theorem dF_pos (k : ℕ) : ∀ f m, 1 ≤ dF k f m
  | 0, _ => by simp [dF]
  | f + 1, m => by
    unfold dF
    split_ifs
    · exact le_rfl
    · have := dF_pos k f (m + 1); omega

theorem dF_succ_of_lt {f m : ℕ} (h : ¬ k ≤ m) :
    dF k (f + 1) m = dF k f (m + 1) + dF k f (2 * m) := by
  simp [dF, h]

theorem dF_of_le {f m : ℕ} (h : k ≤ m) : dF k f m = 1 := by
  cases f <;> simp [dF, h]

theorem LF_of_le {f m x i : ℕ} (h : k ≤ m) : LF k R f m x i = [[some (leafVal k R m x i)]] := by
  cases f <;> simp [LF, h]

theorem LF_succ_of_lt {f m x i : ℕ} (h : ¬ k ≤ m) :
    LF k R (f + 1) m x i =
      prod (LF k R f (m + 1) x i) (LF k R f (2 * m) (2 * x) (i + dF k f (m + 1))) ++
      prod (LF k R f (m + 1) (x + 2) i) (LF k R f (2 * m) (2 * x - 1) (i + dF k f (m + 1))) := by
  simp [LF, h]

/-! ## Leaves -/

theorem fold_range {x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) : 1 ≤ fold k x ∧ fold k x ≤ 2 * k := by
  unfold fold; split_ifs <;> omega

theorem fold_adj {x : ℕ} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    fold k x + 1 = fold k (x + 1) ∨ fold k (x + 1) + 1 = fold k x := by
  unfold fold; split_ifs <;> omega

theorem leafVal_range {m x i : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) :
    1 ≤ leafVal k R m x i ∧ leafVal k R m x i ≤ 2 * k := by
  unfold leafVal
  split_ifs
  · have := fold_range (k := k) hk (show 1 ≤ 2 * m + 1 - x by omega); omega
  · exact fold_range hk hx1

theorem leafVal_adj {m x i : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hx2 : x + 1 ≤ 2 * m) :
    leafVal k R m x i + 1 = leafVal k R m (x + 1) i ∨
      leafVal k R m (x + 1) i + 1 = leafVal k R m x i := by
  unfold leafVal
  split_ifs
  · have h1 := fold_adj (k := k) hk (show 1 ≤ 2 * m + 1 - (x + 1) by omega)
    have e : 2 * m + 1 - (x + 1) + 1 = 2 * m + 1 - x := by omega
    rw [e] at h1
    have r1 := fold_range (k := k) hk (show 1 ≤ 2 * m + 1 - x by omega)
    have r2 := fold_range (k := k) hk (show 1 ≤ 2 * m + 1 - (x + 1) by omega)
    omega
  · exact fold_adj hk hx1

theorem leafVal_one {m i : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    leafVal k R m 1 i = 1 ∨ leafVal k R m 1 i = 2 * k := by
  unfold leafVal fold; split_ifs <;> omega

theorem leafVal_two_m {m i : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    leafVal k R m (2 * m) i = 1 ∨ leafVal k R m (2 * m) i = 2 * k := by
  unfold leafVal fold; split_ifs <;> omega

/-! ## Ordinary lists -/

/-- Letters are fixed and lie in `[1, 2k]`. -/
def Fixed (k : ℕ) (w : List (Option ℕ)) : Prop := ∀ c ∈ w, ∃ a, c = some a ∧ 1 ≤ a ∧ a ≤ 2 * k

theorem Fixed.append {u v : List (Option ℕ)} (hu : Fixed k u) (hv : Fixed k v) :
    Fixed k (u ++ v) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  exacts [hu c h, hv c h]

theorem Fixed.stars_zero {u : List (Option ℕ)} (hu : Fixed k u) : stars u = 0 :=
  stars_eq_zero_of_some fun c hc => by obtain ⟨a, rfl, -⟩ := hu c hc; simp

theorem Fixed.hit_iff {u : List (Option ℕ)} (_hu : Fixed k u) :
    hit k u = true ↔ ∃ c ∈ u, c = some 1 ∨ c = some (2 * k) := by
  simp [hit]

theorem leaf_cross {m x i : ℕ} (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hx2 : x + 1 ≤ 2 * m) :
    Cross k [[some (leafVal k R m x i)]] [[some (leafVal k R m (x + 1) i)]] := by
  intro u hu v hv
  simp only [List.mem_singleton] at hu hv
  subst hu hv
  simp only [lsep]
  left
  unfold adjL
  have := leafVal_adj (R := R) (i := i) hk hx1 hx2
  omega

/-- All invariants of `L(m, x, i)`. -/
theorem L_props (hk : 1 ≤ k) : ∀ f m x i, 1 ≤ m → k ≤ m + f → 1 ≤ x → x ≤ 2 * m →
    (∀ w ∈ LF k R f m x i, w.length = dF k f m ∧ Fixed k w) ∧
    (LF k R f m x i).length = 2 ^ (dF k f m - 1) ∧
    (LF k R f m x i).Pairwise (lsep k) ∧
    (x + 1 ≤ 2 * m → Cross k (LF k R f m x i) (LF k R f m (x + 1) i)) := by
  intro f
  induction f with
  | zero =>
    intro m x i hm hkm hx1 hx2
    have hle : k ≤ m := by omega
    rw [LF_of_le hle, LF_of_le hle, dF_of_le hle]
    refine ⟨?_, by simp, by simp, fun h => leaf_cross hk hx1 h⟩
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    refine ⟨by simp, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    exact ⟨_, hc, leafVal_range hk hx1 hx2⟩
  | succ f ih =>
    intro m x i hm hkm hx1 hx2
    by_cases hle : k ≤ m
    · rw [LF_of_le hle, LF_of_le hle, dF_of_le hle]
      refine ⟨?_, by simp, by simp, fun h => leaf_cross hk hx1 h⟩
      intro w hw
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨by simp, ?_⟩
      intro c hc
      simp only [List.mem_singleton] at hc
      exact ⟨_, hc, leafVal_range hk hx1 hx2⟩
    set i' := i + dF k f (m + 1)
    have hkL : k ≤ (m + 1) + f := by omega
    have hkR : k ≤ 2 * m + f := by omega
    obtain ⟨A1len, A1c, A1p, A1x⟩ := ih (m + 1) x i (by omega) hkL hx1 (by omega)
    obtain ⟨B1len, B1c, B1p, B1x⟩ := ih (2 * m) (2 * x) i' (by omega) hkR (by omega) (by omega)
    obtain ⟨A2len, A2c, A2p, A2x⟩ := ih (m + 1) (x + 2) i (by omega) hkL (by omega) (by omega)
    obtain ⟨B2len, B2c, B2p, B2x⟩ :=
      ih (2 * m) (2 * x - 1) i' (by omega) hkR (by omega) (by omega)
    have pa := dF_pos k f (m + 1)
    have pb := dF_pos k f (2 * m)
    rw [LF_succ_of_lt hle, dF_succ_of_lt hle]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod.mp hw
        exact ⟨by simp [(A1len u hu).1, (B1len v hv).1], (A1len u hu).2.append (B1len v hv).2⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod.mp hw
        exact ⟨by simp [(A2len u hu).1, (B2len v hv).1], (A2len u hu).2.append (B2len v hv).2⟩
    · rw [List.length_append, length_prod, length_prod, A1c, B1c, A2c, B2c, ← two_mul,
        ← pow_add, ← pow_succ']
      congr 1; omega
    · refine pairwise_append_of_cross (pairwise_prod (fun u hu => (A1len u hu).1) A1p B1p)
        (pairwise_prod (fun u hu => (A2len u hu).1) A2p B2p) ?_
      refine cross_prod_right (fun u hu => (A1len u hu).1) (fun u hu => (A2len u hu).1) ?_
      have := B2x (by omega)
      have e : 2 * x - 1 + 1 = 2 * x := by omega
      rw [e] at this
      exact this.symm
    · intro hx
      -- the neighbour list `L(m, x + 1, i)`
      obtain ⟨C1len, -, -, C1x⟩ := ih (m + 1) (x + 1) i (by omega) hkL (by omega) (by omega)
      obtain ⟨D1len, -, -, -⟩ := ih (2 * m) (2 * (x + 1)) i' (by omega) hkR (by omega) (by omega)
      obtain ⟨C2len, -, -, -⟩ := ih (m + 1) (x + 1 + 2) i (by omega) hkL (by omega) (by omega)
      obtain ⟨D2len, -, -, -⟩ :=
        ih (2 * m) (2 * (x + 1) - 1) i' (by omega) hkR (by omega) (by omega)
      rw [LF_succ_of_lt hle]
      have hA1 := fun u hu => (A1len u hu).1
      have hA2 := fun u hu => (A2len u hu).1
      have hC1 : ∀ u ∈ LF k R f (m + 1) (x + 1) i, u.length = dF k f (m + 1) :=
        fun u hu => (C1len u hu).1
      have hC2 : ∀ u ∈ LF k R f (m + 1) (x + 1 + 2) i, u.length = dF k f (m + 1) :=
        fun u hu => (C2len u hu).1
      refine cross_append_left (cross_append_right ?_ ?_) (cross_append_right ?_ ?_)
      · exact cross_prod_left hA1 hC1 (A1x (by omega))
      · refine cross_prod_right hA1 hC2 ?_
        have := B1x (by omega)
        have e : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
        rw [e]; exact this
      · refine cross_prod_left hA2 hC1 ?_
        have := C1x (by omega)
        have e : x + 1 + 1 = x + 2 := by omega
        rw [e] at this; exact this.symm
      · refine cross_prod_left hA2 hC2 ?_
        have := A2x (by omega)
        have e : x + 2 + 1 = x + 1 + 2 := by omega
        rw [e] at this; exact this

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
