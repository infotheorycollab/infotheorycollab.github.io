import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Root

/-!
# The classical pairwise procedure

`pw l` tests two fresh items `a, b`; on a positive answer it tests `a` alone. A negative answer on
`a` identifies `b` as defective, a positive one returns `b` to the fresh items. A last lone fresh
item is tested alone. Started at the product prior it identifies every word and costs `P_n`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

/-- The pairwise procedure on the list `l` of fresh items. -/
def pw : List (Fin n) → Tree n
  | [] => .leaf
  | [a] => .node {a} .leaf .leaf
  | a :: b :: l => .node {a, b} (pw l) (.node {a} (pw l) (pw (b :: l)))

/-- The pairwise procedure on all `n` items. -/
def pwTree (n : ℕ) : Tree n := pw (List.finRange n)

/-- With no fresh item and no block, every active coordinate is a forced one. -/
lemma IsPS.card_le_one_of_empty {S : Finset (Word n)} (h : IsPS S ∅ ∅ ∅) : S.card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => funext fun i => ?_
  by_cases hi : i ∈ act S
  · rcases h.cover i hi with h1 | h1 | h1 | h1
    · simp at h1
    · simp [mem2] at h1
    · simp at h1
    · rw [h1 x hx, h1 y hy]
  · rw [not_mem_act hi hx, not_mem_act hi hy]

lemma toFinset_sdiff_pair {a b : Fin n} {l : List (Fin n)} (hnd : (a :: b :: l).Nodup) :
    (a :: b :: l).toFinset \ {a, b} = l.toFinset := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hab, ha⟩, hb, -⟩ := hnd
  ext i
  simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1 | h1 | h1, h2⟩
    · exact absurd (Or.inl h1) h2
    · exact absurd (Or.inr h1) h2
    · exact h1
  · intro hi
    refine ⟨Or.inr (Or.inr hi), ?_⟩
    rintro (rfl | rfl)
    · exact ha hi
    · exact hb hi

lemma pair_state {S : Finset (Word n)} {Fr : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (ha : a ∈ Fr) (hb : b ∈ Fr) (hPS : IsPS S Fr ∅ ∅) :
    IsPS (posS S {a, b}) (Fr \ {a, b}) {(a, b)} ∅ := by
  simpa using hPS.pos_fresh2 hab ha hb

lemma pair_neg {S : Finset (Word n)} {Fr : Finset (Fin n)} {a b : Fin n}
    (hPS : IsPS S Fr {(a, b)} ∅) : IsPS (negS S {a}) Fr ∅ ∅ := by
  simpa using hPS.neg_pair (e := (a, b)) (mem_singleton_self _) (Or.inl ⟨rfl, rfl⟩)

lemma pair_pos {S : Finset (Word n)} {Fr : Finset (Fin n)} {a b : Fin n}
    (hPS : IsPS S Fr {(a, b)} ∅) : IsPS (posS S {a}) (insert b Fr) ∅ ∅ := by
  simpa using hPS.pos_pair (e := (a, b)) (mem_singleton_self _) (Or.inl ⟨rfl, rfl⟩)

/-- The pairwise procedure identifies every block-product state whose fresh items it lists. -/
theorem pw_identifies : ∀ (l : List (Fin n)) (S : Finset (Word n)), l.Nodup →
    IsPS S l.toFinset ∅ ∅ → Identifies S (pw l)
  | [], S, _, hPS => by
      simp only [pw, Identifies]; exact IsPS.card_le_one_of_empty (by simpa using hPS)
  | [a], S, _, hPS => by
      simp only [pw, Identifies]
      have h0 := hPS.neg_fresh (A := {a}) (by simp)
      have h1 := hPS.pos_fresh1 (f := a) (by simp)
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty, sdiff_self,
        erase_singleton] at h0 h1
      exact ⟨h0.card_le_one_of_empty, h1.card_le_one_of_empty⟩
  | a :: b :: l, S, hnd, hPS => by
      have hab : a ≠ b := by
        intro h; subst h; simp at hnd
      have ha : a ∈ (a :: b :: l).toFinset := by simp
      have hb : b ∈ (a :: b :: l).toFinset := by simp
      have hl : l.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
      have hbl : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
      have hsd := toFinset_sdiff_pair hnd
      have h0 := hPS.neg_fresh (A := {a, b}) (by
        intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption)
      rw [hsd] at h0
      have h1 := pair_state hab ha hb hPS
      rw [hsd] at h1
      have h10 := pair_neg h1
      have h11 := pair_pos h1
      have e : insert b l.toFinset = (b :: l).toFinset := by simp
      rw [e] at h11
      exact ⟨pw_identifies l _ hl h0, pw_identifies l _ hl h10, pw_identifies (b :: l) _ hbl h11⟩

/-- The pairwise procedure costs `P_m` (times the mass) on `m` listed fresh items. -/
theorem pw_cost {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (l : List (Fin n)) (S : Finset (Word n)) (Fr : Finset (Fin n)), l.Nodup →
      IsPS S Fr ∅ ∅ → l.toFinset ⊆ Fr → cost p S (pw l) = Pn p l.length * W p S
  | [], S, Fr, _, _, _ => by simp [pw, cost, Pn_zero]
  | [a], S, Fr, _, _, _ => by
      simp [pw, cost, Pn_one (by linarith : p < 2)]
  | a :: b :: l, S, Fr, hnd, hPS, hsub => by
      have hab : a ≠ b := by
        intro h; subst h; simp at hnd
      have ha : a ∈ Fr := hsub (by simp)
      have hb : b ∈ Fr := hsub (by simp)
      have hl : l.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
      have hbl : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
      have hab' : ({a, b} : Finset (Fin n)) ⊆ Fr := by
        intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
      have hlsub : l.toFinset ⊆ Fr \ {a, b} := by
        rw [← toFinset_sdiff_pair hnd]; exact sdiff_subset_sdiff hsub subset_rfl
      have hblsub : (b :: l).toFinset ⊆ insert b (Fr \ {a, b}) := by
        rw [List.toFinset_cons]; exact insert_subset_insert _ hlsub
      have h0 := hPS.neg_fresh hab'
      have h1 := pair_state hab ha hb hPS
      have h10 := pair_neg h1
      have h11 := pair_pos h1
      simp only [pw, cost]
      rw [pw_cost hp0 hp1 l _ _ hl h0 hlsub, pw_cost hp0 hp1 l _ _ hl h10 hlsub,
        pw_cost hp0 hp1 (b :: l) _ _ hbl h11 hblsub]
      -- masses
      have m0 : W p (negS S {a, b}) = (1 - p) ^ 2 * W p S := by
        rw [fresh_pool_mass hp0 hp1 hPS.closed _ fun i hi => hPS.fresh i (hab' hi),
          card_pair hab]
      have m1 : W p (posS S {a, b}) = (1 - (1 - p) ^ 2) * W p S := by
        have := W_split p S {a, b}; rw [m0] at this; linarith
      have m10 : W p (negS (posS S {a, b}) {a}) = uu p * W p (posS S {a, b}) :=
        pair_mass hp0 hp1 h1.closed (h1.pairs (a, b) (mem_singleton_self _))
      have m11 : W p (posS (posS S {a, b}) {a}) = (1 - uu p) * W p (posS S {a, b}) := by
        have := W_split p (posS S {a, b}) {a}; rw [m10] at this; linarith
      rw [m0, m10, m11, m1]
      simp only [List.length_cons]
      rw [Pn_rec (by linarith : p < 2)]
      have hq : (1 + (1 - p)) ≠ 0 := by intro h; linarith
      unfold uu
      field_simp
      ring

/-- The pairwise procedure is a zero-error procedure. -/
theorem pwTree_identifies (n : ℕ) : Identifies (univ : Finset (Word n)) (pwTree n) :=
  pw_identifies _ _ (List.nodup_finRange n) (by simpa using isPS_univ)

/-- The pairwise procedure costs exactly `P_n`. -/
theorem pwTree_cost {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    cost p (univ : Finset (Word n)) (pwTree n) = Pn p n := by
  rw [pwTree, pw_cost hp0 hp1 _ _ univ (List.nodup_finRange n) isPS_univ (subset_univ _),
    List.length_finRange, W_univ, mul_one]

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
