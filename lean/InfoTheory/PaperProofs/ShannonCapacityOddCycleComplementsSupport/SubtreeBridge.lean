import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeFamily
import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Patterns

/-!
# Theorem 2(b): the subtree-freeing recurrence and capacity bound for every `k ≥ 3`

* `coeff k R j` — the coefficient `[X^j] P_k(X)` (number of patterns of `P_k` with `j` stars).
* `subtree_recurrence` — `∑_{j ≤ d_k(4)} [X^j]P_k · a_{n+j} ≤ a_{n + r_k}`.
* `subtree_root_existsUnique` — `X^{r_k} = P_k(X)` has a unique positive root `ρ_k`.
* `subtree_root_le_capacity` — `ρ_k ≤ Θ(C̄_{2k+1})`.
* `subtree_root_gt_zhu` — `ρ_k > z_k`, where `z_k^{r_k} = 2^{r_k} + 1` (Zhu's bound).
* `subtree_capacity_gt_zhu` — `Θ(C̄_{2k+1}) > z_k`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport

variable {k : ℕ} {R : ℕ → Bool}

/-- The pattern over `ZMod q` read off a list. -/
def toPat (q n : ℕ) (w : List (Option ℕ)) : Patterns.Pattern q n :=
  fun j => (w.getD j.val none).map fun a => (a : ZMod q)

theorem stars_toPat (q : ℕ) : ∀ (w : List (Option ℕ)) (n : ℕ), w.length = n →
    Patterns.stars (toPat q n w) = stars w
  | [], n, h => by subst h; simp [Patterns.stars, stars]
  | _ :: _, 0, h => by simp at h
  | c :: w, n + 1, h => by
    have ih := stars_toPat q w n (by simpa using h)
    unfold Patterns.stars at ih ⊢
    rw [Fintype.card_subtype] at ih ⊢
    rw [Fin.card_filter_univ_succ']
    have e : ∀ x : Fin n, toPat q (n + 1) (c :: w) x.succ = toPat q n w x := by
      intro x; simp [toPat]
    simp only [e, ih]
    cases c <;> simp [toPat, stars, List.count_cons] <;> omega

theorem lsep_witness : ∀ u v : List (Option ℕ), lsep k u v →
    ∃ j a b, j < u.length ∧ u.getD j none = some a ∧ v.getD j none = some b ∧ adjL k a b ∧
      some a ∈ u ∧ some b ∈ v
  | [], _, h => by simp [lsep] at h
  | _ :: _, [], h => by simp [lsep] at h
  | c :: u, c' :: v, h => by
    rw [lsep_cons] at h
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | h
    · exact ⟨0, a, b, by simp, rfl, rfl, hab, by simp, by simp⟩
    · obtain ⟨j, a, b, hj, h1, h2, h3, h4, h5⟩ := lsep_witness u v h
      exact ⟨j + 1, a, b, by simp; omega, by simpa using h1, by simpa using h2, h3,
        List.mem_cons_of_mem _ h4, List.mem_cons_of_mem _ h5⟩

theorem zmod_neg_two_k (k : ℕ) : (0 : ZMod (2 * k + 1)) - ((2 * k : ℕ) : ZMod (2 * k + 1)) = 1 := by
  have hq : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  push_cast at hq ⊢
  linear_combination (-1 : ZMod (2 * k + 1)) * hq

theorem adj_of_adjL (hk1 : 1 ≤ k) {a b : ℕ} (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) (h : adjL k a b) :
    (cycleGraph (2 * k + 1)).Adj (a : ZMod (2 * k + 1)) (b : ZMod (2 * k + 1)) := by
  refine ⟨?_, ?_⟩
  · intro he
    have := (ZMod.natCast_eq_natCast_iff' a b (2 * k + 1)).mp he
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    unfold adjL at h; omega
  · unfold adjL at h
    rcases h with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; subst h; push_cast; ring
    · left; subst h; push_cast; ring
    · left; simpa using zmod_neg_two_k k
    · right; simpa using zmod_neg_two_k k

/-- The patterns of `P_k`, indexed by `Fin |P_k|`. -/
def famPat (k : ℕ) (R : ℕ → Bool) (i : Fin (family k R).length) :
    Patterns.Pattern (2 * k + 1) (r k) :=
  toPat (2 * k + 1) (r k) (family k R)[i.1]

theorem famPat_stars (hk : 3 ≤ k) (i : Fin (family k R).length) :
    Patterns.stars (famPat k R i) = stars (family k R)[i.1] :=
  stars_toPat _ _ _ (family_length hk _ (List.getElem_mem _))

theorem fixedSep_of_lsep (hk : 3 ≤ k) {u v : List (Option ℕ)} (hu : u ∈ family k R)
    (hv : v ∈ family k R) (h : lsep k u v) :
    Patterns.FixedSep (toPat (2 * k + 1) (r k) u) (toPat (2 * k + 1) (r k) v) := by
  obtain ⟨j, a, b, hj, h1, h2, h3, h4, h5⟩ := lsep_witness u v h
  have hl := family_length hk u hu
  refine ⟨⟨j, by omega⟩, a, b, ?_, ?_, ?_⟩
  · simp only [toPat, Fin.val_mk, h1]
    try rfl
  · simp only [toPat, Fin.val_mk, h2]
    try rfl
  · exact adj_of_adjL (by omega) (family_letters hk u hu _ h4 a rfl) (family_letters hk v hv _ h5 b rfl) h3

theorem famPat_sep (hk : 3 ≤ k) :
    ∀ i j, i ≠ j → Patterns.FixedSep (famPat k R i) (famPat k R j) := by
  intro i j hij
  have hp := List.pairwise_iff_getElem.mp (family_pairwise (R := R) hk)
  have hi := List.getElem_mem (l := family k R) i.2
  have hj := List.getElem_mem (l := family k R) j.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact fixedSep_of_lsep hk hi hj (hp i j i.2 j.2 h)
  · exact fixedSep_of_lsep hk hi hj (lsep_symm (hp j i j.2 i.2 h))

/-- The coefficient `[X^j] P_k(X)`. -/
def coeff (k : ℕ) (R : ℕ → Bool) (j : ℕ) : ℕ := (family k R).countP fun p => stars p == j

/-- Regrouping a sum over patterns by star count. -/
theorem sum_by_stars {M : Type*} [AddCommMonoid M] (g : ℕ → M) (D : ℕ) :
    ∀ l : List (List (Option ℕ)), (∀ p ∈ l, stars p ≤ D) →
      (l.map fun p => g (stars p)).sum =
        ∑ j ∈ Finset.range (D + 1), (l.countP fun p => stars p == j) • g j
  | [], _ => by simp
  | p :: l, h => by
    rw [List.map_cons, List.sum_cons, sum_by_stars g D l (fun q hq => h q (by simp [hq]))]
    simp only [List.countP_cons, add_smul, Finset.sum_add_distrib, beq_iff_eq]
    rw [add_comm]
    congr 1
    have hp : stars p ∈ Finset.range (D + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h p (by simp)))
    rw [Finset.sum_eq_single_of_mem (stars p) hp]
    · simp
    · intro j _ hj; simp [Ne.symm hj]

theorem family_sum_eq {M : Type*} [AddCommMonoid M] (hk : 3 ≤ k) (g : ℕ → M) :
    ∑ i : Fin (family k R).length, g (stars (family k R)[i.1]) =
      ∑ j ∈ Finset.range (d k 4 + 1), coeff k R j • g j := by
  rw [Fin.sum_univ_fun_getElem (family k R) fun p => g (stars p)]
  exact sum_by_stars g (d k 4) _ (family_stars_le hk)

/-- **Theorem 2(b), recurrence.** `∑_{j ≤ d_k(4)} [X^j]P_k · a_{n+j} ≤ a_{n + r_k}`. -/
theorem subtree_recurrence (hk : 3 ≤ k) (R : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ Finset.range (d k 4 + 1), coeff k R j * Patterns.a (2 * k + 1) (j + n) ≤
      Patterns.a (2 * k + 1) (r k + n) := by
  have h := Patterns.pattern_recurrence (famPat k R) (famPat_sep hk) n
  simp only [famPat_stars hk] at h
  rw [family_sum_eq hk (fun j => Patterns.a (2 * k + 1) (j + n))] at h
  simpa only [smul_eq_mul] using h

theorem family_stars_lt (hk : 3 ≤ k) (i : Fin (family k R).length) :
    stars (family k R)[i.1] < r k :=
  (family_stars_le hk _ (List.getElem_mem _)).trans_lt (d_four_lt_r hk)

theorem family_ne_nil : family k R ≠ [] := by simp [family]

instance famNonempty (k : ℕ) (R : ℕ → Bool) : Nonempty (Fin (family k R).length) :=
  ⟨⟨0, List.length_pos_of_ne_nil family_ne_nil⟩⟩

theorem real_family_sum (hk : 3 ≤ k) (x : ℝ) :
    ∑ i : Fin (family k R).length, x ^ stars (family k R)[i.1] =
      ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * x ^ j := by
  rw [family_sum_eq hk (fun j => x ^ j)]
  simp only [nsmul_eq_mul]

/-- **Theorem 2(b), root.** `X^{r_k} = P_k(X)` has a unique positive root. -/
theorem subtree_root_existsUnique (hk : 3 ≤ k) (R : ℕ → Bool) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ ^ r k = ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * ρ ^ j := by
  obtain ⟨ρ, hρ, hu⟩ := Patterns.exists_unique_pos_root
    (fun i : Fin (family k R).length => stars (family k R)[i.1]) (r k) (family_stars_lt hk)
  refine ⟨ρ, ⟨hρ.1, ?_⟩, fun y hy => hu y ⟨hy.1, ?_⟩⟩
  · rw [← real_family_sum hk]; exact hρ.2
  · rw [real_family_sum hk]; exact hy.2

/-- **Theorem 2(b), capacity.** The positive root `ρ_k` satisfies `ρ_k ≤ Θ(C̄_{2k+1})`. -/
theorem subtree_root_le_capacity (hk : 3 ≤ k) (R : ℕ → Bool) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ r k = ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * ρ ^ j) :
    ρ ≤ shannonCapacity (cycleGraph (2 * k + 1))ᶜ := by
  refine Patterns.le_shannonCapacity_of_pattern (famPat k R) (famPat_sep hk)
    (fun i => by rw [famPat_stars hk]; exact family_stars_lt hk i) hρ ?_
  simp only [famPat_stars hk]
  rw [real_family_sum hk, h]

/-- **Theorem 2(b), comparison with Zhu.** `ρ_k > z_k`, where `z_k^{r_k} = 2^{r_k} + 1`. -/
theorem subtree_root_gt_zhu (hk : 3 ≤ k) (R : ℕ → Bool) {ρ z : ℝ} (hρ : 0 < ρ)
    (h : ρ ^ r k = ∑ j ∈ Finset.range (d k 4 + 1), (coeff k R j : ℝ) * ρ ^ j)
    (hz : 0 < z) (hzr : z ^ r k = 2 ^ r k + 1) : z < ρ := by
  have hz2 : 2 < z := by
    by_contra! hc
    have := pow_le_pow_left₀ hz.le hc (r k)
    linarith
  have h' : ρ ^ r k = ∑ i : Fin (family k R).length, ρ ^ stars (family k R)[i.1] := by
    rw [real_family_sum hk]; exact h
  refine Patterns.lt_root_of_pow_lt _ (r k) (family_stars_lt hk) hρ h' ?_
  have h2 : ∑ i : Fin (family k R).length, (2 : ℝ) ^ stars (family k R)[i.1] = 2 ^ r k + 1 := by
    have := family_weight (R := R) hk
    rw [← Fin.sum_univ_fun_getElem (family k R) fun p => 2 ^ stars p] at this
    exact_mod_cast this
  rw [hzr, ← h2]
  obtain ⟨p, hp, hps⟩ := family_stars_attained (R := R) hk
  obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.mp hp
  apply Finset.sum_lt_sum
  · intro i _; exact pow_le_pow_left₀ (by norm_num) hz2.le _
  · refine ⟨⟨i0, hi0⟩, Finset.mem_univ _, ?_⟩
    have hd : stars (family k R)[i0] ≠ 0 := by rw [hps]; have := d_pos k 4; omega
    exact pow_lt_pow_left₀ hz2 (by norm_num) hd

/-- **Theorem 2(b).** `Θ(C̄_{2k+1}) > z_k = (2^{r_k} + 1)^{1/r_k}` for every `k ≥ 3`. -/
theorem subtree_capacity_gt_zhu (hk : 3 ≤ k) {z : ℝ} (hz : 0 < z) (hzr : z ^ r k = 2 ^ r k + 1) :
    z < shannonCapacity (cycleGraph (2 * k + 1))ᶜ := by
  obtain ⟨ρ, ⟨hρ, h⟩, -⟩ := subtree_root_existsUnique hk (fun _ => false)
  exact (subtree_root_gt_zhu hk _ hρ h hz hzr).trans_le (subtree_root_le_capacity hk _ hρ h)

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
