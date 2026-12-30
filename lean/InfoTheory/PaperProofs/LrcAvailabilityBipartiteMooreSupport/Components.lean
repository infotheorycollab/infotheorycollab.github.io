import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Converse

/-! Connected components of the local checks, and Proposition 1. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Two coordinates are adjacent when some local check contains both. The connected components of
this graph are the coordinate sets of the components of the check-coordinate incidence graph. -/
def coordGraph (C : Submodule F (ι → F)) (r : ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ h ∈ localChecks C r, h i ≠ 0 ∧ h j ≠ 0
  symm := ⟨fun _ _ ⟨hne, h, hh, h1, h2⟩ => ⟨hne.symm, h, hh, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Components of the local checks. -/
abbrev Comp (C : Submodule F (ι → F)) (r : ℕ) := (coordGraph C r).ConnectedComponent

noncomputable instance instFintypeComp (C : Submodule F (ι → F)) (r : ℕ) : Fintype (Comp C r) :=
  Fintype.ofFinite _

/-- The coordinates of a component. -/
noncomputable def compSet {C : Submodule F (ι → F)} {r : ℕ} (K : Comp C r) : Finset ι :=
  univ.filter (fun i => (coordGraph C r).connectedComponentMk i = K)

theorem mem_compSet {C : Submodule F (ι → F)} {r : ℕ} {K : Comp C r} {i : ι} :
    i ∈ compSet K ↔ (coordGraph C r).connectedComponentMk i = K := by simp [compSet]

theorem compSet_nonempty {C : Submodule F (ι → F)} {r : ℕ} (K : Comp C r) :
    (compSet K).Nonempty := by
  induction K using SimpleGraph.ConnectedComponent.ind with
  | h i => exact ⟨i, by simp [compSet]⟩

theorem compSet_closed {C : Submodule F (ι → F)} {r : ℕ} (K : Comp C r) :
    Closed C r (compSet K) := by
  intro h hh i hi hhi j hj
  rw [mem_compSet] at hi ⊢
  by_cases hij : j = i
  · rw [hij, hi]
  · rw [← hi]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨hij, h, hh, (mem_supp h j).mp hj, hhi⟩

theorem compSet_minimal {C : Submodule F (ι → F)} {r : ℕ} (K : Comp C r) (S : Finset ι)
    (hS : S ⊆ compSet K) (hne : S.Nonempty) (hcl : Closed C r S) : S = compSet K := by
  refine Finset.Subset.antisymm hS fun j hj => ?_
  obtain ⟨i, hi⟩ := hne
  have h1 := mem_compSet.mp (hS hi)
  have h2 := mem_compSet.mp hj
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
  clear h1 h2 hj
  induction w with
  | nil => exact hi
  | cons hadj _ ih =>
    obtain ⟨-, h, hh, ha, hb⟩ := hadj
    exact ih (hcl h hh _ hi ha ((mem_supp h _).mpr hb))

theorem compSet_disjoint {C : Submodule F (ι → F)} {r : ℕ} {K K' : Comp C r} (h : K ≠ K') :
    Disjoint (compSet K) (compSet K') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact h ((mem_compSet.mp hi).symm.trans (mem_compSet.mp hi'))

theorem sum_card_compSet (C : Submodule F (ι → F)) (r : ℕ) :
    ∑ K : Comp C r, (compSet K).card = Fintype.card ι := by
  rw [← Finset.card_biUnion (fun K _ K' _ h => compSet_disjoint h), ← Finset.card_univ]
  congr 1
  ext i; simp [mem_compSet]

/-- Union of the coordinate sets of some components. -/
noncomputable def compUnion {C : Submodule F (ι → F)} {r : ℕ} (X : Finset (Comp C r)) : Finset ι :=
  X.biUnion compSet

theorem card_compUnion {C : Submodule F (ι → F)} {r : ℕ} (X : Finset (Comp C r)) :
    (compUnion X).card = ∑ K ∈ X, (compSet K).card :=
  Finset.card_biUnion (fun _ _ _ _ h => compSet_disjoint h)

theorem sum_rank_le {C : Submodule F (ι → F)} {r : ℕ} (X : Finset (Comp C r)) :
    ∑ K ∈ X, localRank C r (compSet K) ≤ localRank C r (compUnion X) := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert K X hK ih =>
    rw [Finset.sum_insert hK]
    refine (Nat.add_le_add_left ih _).trans (localRank_add_le C r ?_ ?_ ?_)
    · rw [compUnion, Finset.disjoint_biUnion_right]
      exact fun K' hK' => compSet_disjoint (fun e => hK (e ▸ hK'))
    · exact Finset.subset_biUnion_of_mem _ (Finset.mem_insert_self K X)
    · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert K X)

/-- `M`, the sum of the check ranks of the components. -/
noncomputable def totalRank (C : Submodule F (ι → F)) (r : ℕ) : ℕ :=
  ∑ K : Comp C r, localRank C r (compSet K)

theorem totalRank_le (C : Submodule F (ι → F)) (r : ℕ) :
    totalRank C r ≤ localRank C r univ :=
  (sum_rank_le univ).trans (localRank_mono C r (Finset.subset_univ _))

theorem dim_add_totalRank_le (C : Submodule F (ι → F)) (r : ℕ) :
    finrank F C + totalRank C r ≤ Fintype.card ι := by
  have h1 := totalRank_le C r
  have h2 := localRank_le_dual C r univ
  have h3 := finrank_add_finrank_dualCode C
  omega

/-- Proposition 1. For an `(n, k, r, t)` code with `r, t, k ≥ 2`:
(a) every coordinate lies in a local check; a component with `v` coordinates and check rank `m` has
`2v ≤ (r+2)m` and `v ≤ rm`, and `v = rm` forces `r = 2` and, for every basis `T` of the component
made of local checks, every row has weight 3 with exactly one column of weight one, and all other
columns have weight two;
(b) the total rank `M` satisfies `k ≤ (r-1)M` and `M ≥ j`;
(c) `d ≤ n - k + 2 - j`, and `d ≤ D - 1` if `j` independent dual codewords have union of supports
of size at most `k + j - 1`. -/
theorem proposition_one {C : Submodule F (ι → F)} {n k r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hk2 : 2 ≤ k) (hn : Fintype.card ι = n) (hk : finrank F C = k) (hC : HasAvailability C r t) :
    ((∀ i, ∃ h ∈ localChecks C r, h i ≠ 0) ∧
      ∀ K : Comp C r,
        2 * (compSet K).card ≤ (r + 2) * localRank C r (compSet K) ∧
        (compSet K).card ≤ r * localRank C r (compSet K) ∧
        ((compSet K).card = r * localRank C r (compSet K) →
          r = 2 ∧ ∀ T : Finset (ι → F), ↑T ⊆ checksIn C r (compSet K) →
            LinearIndepOn F id (T : Set (ι → F)) → T.card = localRank C r (compSet K) →
            (∀ h ∈ T, (supp h).card = 3 ∧ (singles T h).card = 1) ∧
              ∀ i ∈ compSet K, colWeight T i = 1 ∨ colWeight T i = 2)) ∧
    (k ≤ (r - 1) * totalRank C r ∧ jPar k r ≤ totalRank C r) ∧
    ((minDist C : ℤ) ≤ boundD n k r ∧
      ∀ T : Finset (ι → F), ↑T ⊆ (dualCode C : Set (ι → F)) →
        LinearIndepOn F id (T : Set (ι → F)) → T.card = jPar k r →
        (cover T).card ≤ k + jPar k r - 1 → (minDist C : ℤ) ≤ boundD n k r - 1) := by
  have hT := hC.twoChecks ht
  refine ⟨⟨fun i => ?_, fun K => ⟨two_mul_card_le hT (compSet_closed K),
    card_le_mul_rank hr hT (compSet_closed K), fun he => ?_⟩⟩, ?_, ?_, ?_⟩
  · obtain ⟨h, hh, -, -, hi, -⟩ := hT i
    exact ⟨h, hh, hi⟩
  · have h1 := two_mul_card_le hT (compSet_closed K)
    have h2 := Finset.card_pos.mpr (compSet_nonempty K)
    have hm : 0 < localRank C r (compSet K) := by
      by_contra h; rw [Nat.eq_zero_of_not_pos h] at he; omega
    have hr2 : r = 2 := by
      have : 2 * r ≤ r + 2 := by
        by_contra h
        have := Nat.mul_lt_mul_of_pos_right (not_le.mp h) hm
        rw [mul_assoc, ← he] at this; omega
      omega
    subst hr2
    refine ⟨rfl, fun T h0 hi hc => ?_⟩
    have := (closed_count hT (compSet_closed K) h0 (span_eq_of_card h0 hi hc)).2 (by
      rw [hc, he]; ring)
    exact this
  · have h1 := dim_add_totalRank_le C r
    have h2 : Fintype.card ι ≤ r * totalRank C r := by
      rw [← sum_card_compSet C r, totalRank, Finset.mul_sum]
      exact Finset.sum_le_sum fun K _ => card_le_mul_rank hr hT (compSet_closed K)
    have h3 : k ≤ (r - 1) * totalRank C r := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_mul, one_mul] at h2
      simp only [Nat.add_sub_cancel]; omega
    exact ⟨h3, (jPar_le hr).mpr ((Nat.sub_le _ _).trans h3)⟩
  · have := converse hr hT hk hk2
    rw [hn] at this; unfold boundD; omega
  · intro T h1 h2 h3 h4
    have := converse_strict hk hk2 h1 h2 (by omega)
    rw [hn] at this; unfold boundD; omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
