import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.LocalChecks

/-! Growing independent local checks with small union, and the common distance converse. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Union of the supports of a finite set of vectors. -/
noncomputable def cover (T : Finset (ι → F)) : Finset ι := T.biUnion supp

theorem mem_cover {T : Finset (ι → F)} {i : ι} : i ∈ cover T ↔ ∃ h ∈ T, h i ≠ 0 := by
  simp [cover]

theorem cover_insert (T : Finset (ι → F)) (h : ι → F) :
    cover (insert h T) = supp h ∪ cover T := by simp [cover, Finset.biUnion_insert]

theorem subset_checksIn {C : Submodule F (ι → F)} {r : ℕ} {T : Finset (ι → F)}
    (hT : ↑T ⊆ localChecks C r) {V : Finset ι} (hV : cover T ⊆ V) : ↑T ⊆ checksIn C r V :=
  fun h hh => ⟨hT hh, fun i hi => hV (mem_cover.mpr ⟨h, hh, by simpa using hi⟩)⟩

theorem insert_indep {T : Finset (ι → F)} {h : ι → F} (hi : LinearIndepOn F id (T : Set (ι → F)))
    (hn : h ∉ Submodule.span F (T : Set (ι → F))) :
    h ∉ T ∧ LinearIndepOn F id ((insert h T : Finset (ι → F)) : Set (ι → F)) := by
  refine ⟨fun hh => hn (Submodule.subset_span hh), ?_⟩
  rw [Finset.coe_insert]
  exact LinearIndepOn.id_insert hi hn

/-- One growth step: either a new independent check meets the current union and adds at most `r`
coordinates, or the union is closed and the current checks span all local checks inside it. -/
theorem grow_step (C : Submodule F (ι → F)) (r : ℕ) {T : Finset (ι → F)}
    (hT : ↑T ⊆ localChecks C r) (hi : LinearIndepOn F id (T : Set (ι → F))) :
    (∃ h ∈ localChecks C r, h ∉ T ∧
        LinearIndepOn F id ((insert h T : Finset (ι → F)) : Set (ι → F)) ∧
        (cover (insert h T)).card ≤ (cover T).card + r ∧ ∃ i ∈ cover T, h i ≠ 0) ∨
      (Closed C r (cover T) ∧ T.card = localRank C r (cover T)) := by
  have hsub := subset_checksIn hT (Finset.Subset.refl _)
  have hcard : ∀ h ∈ localChecks C r, ∀ i ∈ cover T, h i ≠ 0 →
      (cover (insert h T)).card ≤ (cover T).card + r := by
    intro h hh i hiT hhi
    rw [cover_insert, Finset.union_comm, ← Finset.union_sdiff_self_eq_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    have : supp h \ cover T ⊆ (supp h).erase i := fun j hj => by
      rw [Finset.mem_sdiff] at hj
      exact Finset.mem_erase.mpr ⟨fun e => hj.2 (e ▸ hiT), hj.1⟩
    have h1 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (by simpa using hhi)] at h1
    have := hh.2.2
    omega
  by_cases hcl : Closed C r (cover T)
  · by_cases hs : checksIn C r (cover T) ⊆ Submodule.span F (T : Set (ι → F))
    · right
      refine ⟨hcl, le_antisymm (card_le_localRank hsub hi) ?_⟩
      rw [← finrank_span_finset_eq_card hi]
      exact Submodule.finrank_mono (Submodule.span_le.mpr hs)
    · left
      obtain ⟨h, hh, hn⟩ := Set.not_subset.mp hs
      obtain ⟨h1, h2⟩ := insert_indep hi hn
      have : ∃ i, h i ≠ 0 := by
        by_contra hz; push Not at hz; exact hh.1.2.1 (funext hz)
      obtain ⟨i, hi0⟩ := this
      have hiT := hh.2 ((mem_supp h i).mpr hi0)
      exact ⟨h, hh.1, h1, h2, hcard h hh.1 i hiT hi0, i, hiT, hi0⟩
  · left
    unfold Closed at hcl
    push Not at hcl
    obtain ⟨h, hh, i, hiT, hi0, hns⟩ := hcl
    have hn : h ∉ Submodule.span F (T : Set (ι → F)) := fun hsp =>
      hns (supp_subset_of_mem_span (fun g hg => (hsub hg).2) hsp)
    obtain ⟨h1, h2⟩ := insert_indep hi hn
    exact ⟨h, hh, h1, h2, hcard h hh i hiT hi0, i, hiT, hi0⟩

/-- If the union is closed and fully used but local checks remain, a new check adds at most
`r + 1` coordinates. -/
theorem new_component (C : Submodule F (ι → F)) (r : ℕ) {T : Finset (ι → F)}
    (_hT : ↑T ⊆ localChecks C r) (hi : LinearIndepOn F id (T : Set (ι → F)))
    (hlt : T.card < localRank C r univ) :
    ∃ h ∈ localChecks C r, h ∉ T ∧
        LinearIndepOn F id ((insert h T : Finset (ι → F)) : Set (ι → F)) ∧
        (cover (insert h T)).card ≤ (cover T).card + (r + 1) := by
  have : ¬ checksIn C r univ ⊆ Submodule.span F (T : Set (ι → F)) := fun hs => by
    have := Submodule.finrank_mono (Submodule.span_le.mpr hs)
    rw [finrank_span_finset_eq_card hi] at this
    unfold localRank at hlt; omega
  obtain ⟨h, hh, hn⟩ := Set.not_subset.mp this
  obtain ⟨h1, h2⟩ := insert_indep hi hn
  refine ⟨h, hh.1, h1, h2, ?_⟩
  rw [cover_insert, Finset.union_comm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hh.1.2.2 _)

theorem insert_local {C : Submodule F (ι → F)} {r : ℕ} {T : Finset (ι → F)}
    (hT : ↑T ⊆ localChecks C r) {h : ι → F} (hh : h ∈ localChecks C r) :
    ((insert h T : Finset (ι → F)) : Set (ι → F)) ⊆ localChecks C r := by
  rw [Finset.coe_insert]; exact Set.insert_subset hh hT

/-- For every `a` up to the total local rank, some `a` independent local checks cover at most
`ra + 1` coordinates. -/
theorem greedy_checks {C : Submodule F (ι → F)} {r : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r) (a : ℕ)
    (ha : a ≤ localRank C r univ) :
    ∃ T : Finset (ι → F), ↑T ⊆ localChecks C r ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      T.card = a ∧ (cover T).card ≤ r * a + 1 := by
  induction a with
  | zero => exact ⟨∅, by simp, by simp, rfl, by simp [cover]⟩
  | succ a ih =>
    obtain ⟨T, hT, hi, hc, hu⟩ := ih (by omega)
    rcases grow_step C r hT hi with ⟨h, hh, hn, hi', hcard, -⟩ | ⟨hcl, hfull⟩
    · refine ⟨insert h T, insert_local hT hh, hi', by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
      rw [Nat.mul_succ]; omega
    · obtain ⟨h, hh, hn, hi', hcard⟩ := new_component C r hT hi (by omega)
      refine ⟨insert h T, insert_local hT hh, hi', by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
      have := card_le_mul_rank hr hC hcl
      rw [← hfull, hc] at this
      rw [Nat.mul_succ]; omega

/-- A closed set with a deficient coordinate count yields `j` independent local checks that
cover at most `rj` coordinates. -/
theorem deficient_checks {C : Submodule F (ι → F)} {r : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r)
    {V : Finset ι} (hV : Closed C r V) (hdef : V.card < r * localRank C r V) (j : ℕ)
    (hj : localRank C r V ≤ j) (hjM : j ≤ localRank C r univ) :
    ∃ T : Finset (ι → F), ↑T ⊆ localChecks C r ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      T.card = j ∧ (cover T).card ≤ r * j := by
  suffices ∃ T : Finset (ι → F), ↑T ⊆ localChecks C r ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      T.card = j ∧ (cover T).card ≤ r * j ∧ V ⊆ cover T by
    obtain ⟨T, a, b, c, d, -⟩ := this; exact ⟨T, a, b, c, d⟩
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨T, -, h0, hi, hsp, hc⟩ := exists_basis_extend C r V (T₀ := ∅) (by simp) (by simp)
    have hcV : cover T ⊆ V := fun i hi => by
      obtain ⟨h, hh, h1⟩ := mem_cover.mp hi
      exact (h0 hh).2 (by simpa using h1)
    refine ⟨T, fun h hh => (h0 hh).1, hi, hc, (Finset.card_le_card hcV).trans hdef.le, ?_⟩
    intro i hiV
    by_contra hn
    obtain ⟨h, hh, -, -, hhi, -⟩ := hC i
    have hz : ∀ g ∈ (T : Set (ι → F)), g i = 0 * g i := fun g hg => by
      by_contra h1; exact hn (mem_cover.mpr ⟨g, hg, by simpa using h1⟩)
    have : h ∈ Submodule.span F (T : Set (ι → F)) := by
      rw [hsp]; exact Submodule.subset_span ⟨hh, hV h hh i hiV hhi⟩
    exact hhi (by simpa using eval_of_mem_span hz this)
  | succ a haV ih =>
    obtain ⟨T, hT, hi, hc, hu, hVT⟩ := ih (by omega)
    rcases grow_step C r hT hi with ⟨h, hh, hn, hi', hcard, -⟩ | ⟨hcl, hfull⟩
    · refine ⟨insert h T, insert_local hT hh, hi', by rw [Finset.card_insert_of_notMem hn, hc],
        ?_, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [cover_insert]; exact hVT.trans Finset.subset_union_right
    · obtain ⟨h, hh, hn, hi', hcard⟩ := new_component C r hT hi (by omega)
      refine ⟨insert h T, insert_local hT hh, hi', by rw [Finset.card_insert_of_notMem hn, hc],
        ?_, ?_⟩
      · have h1 := card_le_mul_rank hr hC (hcl.sdiff hV)
        have h2 := localRank_add_le C r (V := V) (W := cover T \ V) (X := cover T)
          Finset.disjoint_sdiff hVT Finset.sdiff_subset
        have h3 := Finset.card_sdiff_add_card_eq_card hVT
        rw [← hfull, hc] at h2
        have h4 := Nat.mul_le_mul_left r h2
        rw [Nat.mul_add] at h4
        rw [Nat.mul_succ]; omega
      · rw [cover_insert]; exact hVT.trans Finset.subset_union_right

/-- Independent local checks inside a closed set `K` with no smaller nonempty closed subset
extend to `j < rank K` checks, each adding at most `r` coordinates. -/
theorem extend_in_component {C : Submodule F (ι → F)} {r : ℕ} {K : Finset ι}
    (hK : Closed C r K) (hmin : ∀ S ⊆ K, S.Nonempty → Closed C r S → S = K) {j : ℕ}
    (hj : j < localRank C r K) {T₀ : Finset (ι → F)} (hT₀ : ↑T₀ ⊆ checksIn C r K)
    (hi₀ : LinearIndepOn F id (T₀ : Set (ι → F))) (hne : T₀.Nonempty) (hcj : T₀.card ≤ j)
    (hu₀ : (cover T₀).card ≤ r * T₀.card) :
    ∃ T : Finset (ι → F), ↑T ⊆ localChecks C r ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      T.card = j ∧ (cover T).card ≤ r * j := by
  suffices ∃ T : Finset (ι → F), ↑T ⊆ checksIn C r K ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      T.card = j ∧ (cover T).card ≤ r * j ∧ (cover T).Nonempty by
    obtain ⟨T, a, b, c, d, -⟩ := this; exact ⟨T, fun h hh => (a hh).1, b, c, d⟩
  generalize hm : T₀.card = m at hcj hu₀
  induction j, hcj using Nat.le_induction with
  | base =>
    refine ⟨T₀, hT₀, hi₀, hm, hu₀, ?_⟩
    obtain ⟨h, hh⟩ := hne
    have h0 := (hT₀ hh).1.2.1
    have : (supp h).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; exact fun e => h0 ((supp_eq_empty h).mp e)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, mem_cover.mpr ⟨h, hh, by simpa using hi⟩⟩
  | succ a haV ih =>
    obtain ⟨T, hT, hi, hc, hu, hnT⟩ := ih (by omega)
    have hTK : cover T ⊆ K := fun i hi => by
      obtain ⟨h, hh, h1⟩ := mem_cover.mp hi
      exact (hT hh).2 (by simpa using h1)
    rcases grow_step C r (fun h hh => (hT hh).1) hi with
      ⟨h, hh, hn, hi', hcard, i, hiT, hhi⟩ | ⟨hcl, hfull⟩
    · refine ⟨insert h T, ?_, hi', by rw [Finset.card_insert_of_notMem hn, hc], ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset ⟨hh, hK h hh i (hTK hiT) hhi⟩ hT
      · rw [Nat.mul_succ]; omega
      · rw [cover_insert]; exact hnT.mono Finset.subset_union_right
    · rw [hmin _ hTK hnT hcl] at hfull
      omega

/-- Independent dual vectors whose supports lie in a small set force a light codeword. -/
theorem minDist_add_le {C : Submodule F (ι → F)} {k : ℕ} (hk : finrank F C = k) (hk0 : 0 < k)
    {T : Finset (ι → F)} (hT : ↑T ⊆ (dualCode C : Set (ι → F)))
    (hi : LinearIndepOn F id (T : Set (ι → F))) (hS : (cover T).card ≤ k - 1 + T.card) :
    minDist C + (k - 1 + T.card) ≤ Fintype.card ι := by
  set S := cover T with hSdef
  let ρ : C →ₗ[F] (S → F) := LinearMap.pi fun i => (LinearMap.proj (i : ι)).comp C.subtype
  -- the image of the restriction is annihilated by the restricted checks
  have hrange : finrank F (LinearMap.range ρ) + T.card ≤ S.card := by
    have h1 := finrank_add_finrank_dualCode (LinearMap.range ρ)
    have hsub : ∀ g ∈ Submodule.span F (T : Set (ι → F)), supp g ⊆ S := fun g hg =>
      supp_subset_of_mem_span (fun h hh i hi => mem_cover.mpr ⟨h, hh, by simpa using hi⟩) hg
    have hdual : ∀ g ∈ Submodule.span F (T : Set (ι → F)), g ∈ dualCode C := fun g hg =>
      (Submodule.span_le.mpr hT) hg
    let φ : Submodule.span F (T : Set (ι → F)) →ₗ[F] dualCode (LinearMap.range ρ) :=
      { toFun := fun g => ⟨fun i => (g : ι → F) i, by
          rintro _ ⟨c, rfl⟩
          have h2 := hdual g g.2 c c.2
          rw [← Finset.sum_subset (Finset.subset_univ S)] at h2
          · rw [← Finset.sum_coe_sort S] at h2; exact h2
          · intro i _ hiS
            have : (g : ι → F) i = 0 := by
              by_contra h0; exact hiS (hsub g g.2 (by simpa using h0))
            rw [this, zero_mul]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hφ : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      apply Subtype.ext; funext i
      by_cases hiS : i ∈ S
      · exact congrFun (congrArg Subtype.val hg) ⟨i, hiS⟩
      · by_contra h0; exact hiS (hsub g g.2 (by simpa using h0))
    have h2 := LinearMap.finrank_le_finrank_of_injective hφ
    rw [finrank_span_finset_eq_card hi] at h2
    simp only [Fintype.card_coe] at h1
    omega
  have hker := LinearMap.finrank_range_add_finrank_ker ρ
  rw [hk] at hker
  let D : Submodule F (ι → F) := (LinearMap.ker ρ).map C.subtype
  have hD : finrank F D = finrank F (LinearMap.ker ρ) :=
    Submodule.finrank_map_subtype_eq C _
  have hDS : ∀ c ∈ D, supp c ⊆ univ \ S := by
    rintro _ ⟨c, hc, rfl⟩ i hi
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hiS => (mem_supp _ i).mp hi ?_⟩
    exact congrFun (LinearMap.mem_ker.mp hc) ⟨i, hiS⟩
  obtain ⟨c, hc, h0, hw⟩ := exists_low_weight D _ hDS (by omega)
  have hcC : c ∈ C := by obtain ⟨c', -, rfl⟩ := hc; exact c'.2
  have := minDist_le hcC h0
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hw
  have : S.card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- The threshold `j = ⌈(k-1)/(r-1)⌉`. -/
def jPar (k r : ℕ) : ℕ := (k - 1) ⌈/⌉ (r - 1)

/-- `D = n - k + 2 - ⌈(k-1)/(r-1)⌉`, as an integer. -/
def boundD (n k r : ℕ) : ℤ := (n : ℤ) - k + 2 - jPar k r

theorem jPar_le {k r m : ℕ} (hr : 2 ≤ r) : jPar k r ≤ m ↔ k - 1 ≤ (r - 1) * m :=
  ceilDiv_le_iff_le_mul (by omega)

theorem lt_jPar {k r m : ℕ} (hr : 2 ≤ r) (h : m < jPar k r) : (r - 1) * m < k - 1 := by
  by_contra hn
  exact absurd ((jPar_le hr).mpr (not_lt.mp hn)) (not_le.mpr h)

/-- `k ≤ (r - 1) M` for the rank `M` of all local checks. -/
theorem dim_le_rank {C : Submodule F (ι → F)} {r : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r) :
    finrank F C ≤ (r - 1) * localRank C r univ := by
  have h1 := card_le_mul_rank hr hC (closed_univ C r)
  have h2 := localRank_le_dual C r univ
  have h3 := finrank_add_finrank_dualCode C
  rw [Finset.card_univ] at h1
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_mul, one_mul] at h1
  simp only [Nat.add_sub_cancel]; omega

theorem jPar_le_rank {C : Submodule F (ι → F)} {r k : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r)
    (hk : finrank F C = k) : jPar k r ≤ localRank C r univ := by
  rw [jPar_le hr, ← hk]
  exact (Nat.sub_le _ _).trans (dim_le_rank hr hC)

theorem finrank_le_card (C : Submodule F (ι → F)) : finrank F C ≤ Fintype.card ι := by
  have := finrank_add_finrank_dualCode C; omega

/-- The common converse `d ≤ n - k + 2 - j`, written without truncated subtraction. -/
theorem converse {C : Submodule F (ι → F)} {r k : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r)
    (hk : finrank F C = k) (hk2 : 2 ≤ k) :
    minDist C + k + jPar k r ≤ Fintype.card ι + 2 := by
  have hj := jPar_le_rank hr hC hk
  have hj1 : 1 ≤ jPar k r := by
    by_contra h
    have := (jPar_le (k := k) (m := 0) hr).mp (by omega)
    omega
  obtain ⟨T, hT, hi, hc, hu⟩ := greedy_checks hr hC (jPar k r - 1) (by omega)
  have h1 := lt_jPar (k := k) hr (show jPar k r - 1 < jPar k r by omega)
  have := minDist_add_le hk (by omega) (T := T) (fun h hh => (hT hh).1) hi (by
    rw [hc]
    refine hu.trans ?_
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    rw [Nat.add_mul, one_mul]; omega)
  rw [hc] at this; omega

/-- The refinement: `j` independent dual vectors with small union lower the bound by one. -/
theorem converse_strict {C : Submodule F (ι → F)} {k : ℕ} (hk : finrank F C = k) (hk2 : 2 ≤ k)
    {T : Finset (ι → F)} (hT : ↑T ⊆ (dualCode C : Set (ι → F)))
    (hi : LinearIndepOn F id (T : Set (ι → F))) (hu : (cover T).card + 1 ≤ k + T.card) :
    minDist C + k + T.card ≤ Fintype.card ι + 1 := by
  have := minDist_add_le hk (by omega) hT hi (by omega)
  omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
