import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Code

/-! Local dual checks, closed coordinate sets, local ranks and the column count. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Nonzero dual vectors of weight at most `r + 1`. -/
def localChecks (C : Submodule F (ι → F)) (r : ℕ) : Set (ι → F) :=
  {h | h ∈ dualCode C ∧ h ≠ 0 ∧ (supp h).card ≤ r + 1}

/-- Local checks supported in `V`. -/
def checksIn (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι) : Set (ι → F) :=
  {h | h ∈ localChecks C r ∧ supp h ⊆ V}

/-- Rank of the local checks supported in `V`. -/
noncomputable def localRank (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι) : ℕ :=
  finrank F (Submodule.span F (checksIn C r V))

/-- Every local check that meets `V` is supported in `V`. -/
def Closed (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι) : Prop :=
  ∀ h ∈ localChecks C r, ∀ i ∈ V, h i ≠ 0 → supp h ⊆ V

/-- Every coordinate lies in two local checks that meet only there. -/
def TwoChecks (C : Submodule F (ι → F)) (r : ℕ) : Prop :=
  ∀ i, ∃ h ∈ localChecks C r, ∃ g ∈ localChecks C r, h i ≠ 0 ∧ g i ≠ 0 ∧
    ∀ j, h j ≠ 0 → g j ≠ 0 → j = i

/-- Availability `t` gives `t` local checks through each coordinate, meeting pairwise only there. -/
theorem exists_checks {C : Submodule F (ι → F)} {r t : ℕ} (hC : HasAvailability C r t) (i : ι) :
    ∃ h : Fin t → (ι → F), (∀ s, h s ∈ localChecks C r ∧ h s i ≠ 0) ∧
      ∀ s s', s ≠ s' → ∀ j, h s j ≠ 0 → h s' j ≠ 0 → j = i := by
  obtain ⟨R, hR, hd⟩ := hC i
  choose h hh hi hs using fun s => exists_dual_of_recoverable (hR s).2
  refine ⟨h, fun s => ⟨⟨hh s, fun h0 => hi s (by simp [h0]), ?_⟩, hi s⟩, ?_⟩
  · refine (Finset.card_le_card (hs s)).trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hR s).1)
  · intro s s' hss j hj hj'
    by_contra hne
    have h1 := hs s ((mem_supp _ _).mpr hj)
    have h2 := hs s' ((mem_supp _ _).mpr hj')
    rw [Finset.mem_insert] at h1 h2
    exact Finset.disjoint_left.mp (hd s s' hss) (h1.resolve_left hne) (h2.resolve_left hne)

theorem HasAvailability.twoChecks {C : Submodule F (ι → F)} {r t : ℕ}
    (hC : HasAvailability C r t) (ht : 2 ≤ t) : TwoChecks C r := by
  intro i
  obtain ⟨h, hh, hd⟩ := exists_checks hC i
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  exact ⟨h a, (hh a).1, h b, (hh b).1, (hh a).2, (hh b).2,
    hd a b (by simp [a, b, Fin.ext_iff])⟩

theorem checksIn_mono (C : Submodule F (ι → F)) (r : ℕ) {V W : Finset ι} (h : V ⊆ W) :
    checksIn C r V ⊆ checksIn C r W := fun _ hg => ⟨hg.1, hg.2.trans h⟩

theorem localRank_mono (C : Submodule F (ι → F)) (r : ℕ) {V W : Finset ι} (h : V ⊆ W) :
    localRank C r V ≤ localRank C r W :=
  Submodule.finrank_mono (Submodule.span_mono (checksIn_mono C r h))

theorem localRank_le_dual (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι) :
    localRank C r V ≤ finrank F (dualCode C) :=
  Submodule.finrank_mono (Submodule.span_le.mpr fun _ h => h.1.1)

theorem supp_subset_of_mem_span {T : Set (ι → F)} {V : Finset ι} (hT : ∀ h ∈ T, supp h ⊆ V)
    {g : ι → F} (hg : g ∈ Submodule.span F T) : supp g ⊆ V := by
  intro i hi
  by_contra hV
  refine (mem_supp g i).mp hi ?_
  refine Submodule.span_induction (p := fun g _ => g i = 0) ?_ rfl ?_ ?_ hg
  · intro h hh
    by_contra h0
    exact hV (hT h hh ((mem_supp h i).mpr h0))
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro c a _ ha; simp [ha]

theorem eval_of_mem_span {T : Set (ι → F)} {i j : ι} {c : F} (hT : ∀ h ∈ T, h i = c * h j)
    {g : ι → F} (hg : g ∈ Submodule.span F T) : g i = c * g j := by
  refine Submodule.span_induction (p := fun g _ => g i = c * g j) hT (by simp) ?_ ?_ hg
  · intro a b _ _ ha hb; simp [ha, hb, mul_add]
  · intro d a _ ha; simp [ha, mul_left_comm]

theorem finite_of_linearIndepOn {T : Set (ι → F)} (hT : LinearIndepOn F id T) : T.Finite :=
  LinearIndependent.setFinite hT

/-- An independent set of local checks in `V` extends to a basis of the local span of `V`
made of local checks. -/
theorem exists_basis_extend (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι)
    {T₀ : Finset (ι → F)} (h0 : ↑T₀ ⊆ checksIn C r V) (hi : LinearIndepOn F id (T₀ : Set (ι → F))) :
    ∃ T : Finset (ι → F), T₀ ⊆ T ∧ ↑T ⊆ checksIn C r V ∧ LinearIndepOn F id (T : Set (ι → F)) ∧
      Submodule.span F (T : Set (ι → F)) = Submodule.span F (checksIn C r V) ∧
      T.card = localRank C r V := by
  obtain ⟨b, hb, hsb, hspan, hli⟩ := exists_linearIndepOn_id_extension hi h0
  have hfin : b.Finite := LinearIndependent.setFinite hli
  have he : Submodule.span F b = Submodule.span F (checksIn C r V) :=
    le_antisymm (Submodule.span_mono hb) (Submodule.span_le.mpr hspan)
  have hc : ((hfin.toFinset : Finset (ι → F)) : Set (ι → F)) = b := hfin.coe_toFinset
  have hli' : LinearIndepOn F id ((hfin.toFinset : Finset (ι → F)) : Set (ι → F)) := by
    rw [hc]; exact hli
  refine ⟨hfin.toFinset, ?_, by rwa [hc], hli', by rw [hc, he], ?_⟩
  · intro x hx; simpa using hsb hx
  · rw [← finrank_span_finset_eq_card hli', hc, he]; rfl

theorem card_le_localRank {C : Submodule F (ι → F)} {r : ℕ} {V : Finset ι}
    {T : Finset (ι → F)} (h0 : ↑T ⊆ checksIn C r V) (hi : LinearIndepOn F id (T : Set (ι → F))) :
    T.card ≤ localRank C r V := by
  rw [← finrank_span_finset_eq_card hi]
  exact Submodule.finrank_mono (Submodule.span_mono h0)

theorem span_eq_of_card {C : Submodule F (ι → F)} {r : ℕ} {V : Finset ι}
    {T : Finset (ι → F)} (h0 : ↑T ⊆ checksIn C r V) (hi : LinearIndepOn F id (T : Set (ι → F)))
    (hc : T.card = localRank C r V) :
    Submodule.span F (T : Set (ι → F)) = Submodule.span F (checksIn C r V) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono h0) ?_
  rw [finrank_span_finset_eq_card hi, hc]; rfl

/-- Number of rows of `T` that are nonzero in column `i`. -/
noncomputable def colWeight (T : Finset (ι → F)) (i : ι) : ℕ := (T.filter (fun h => h i ≠ 0)).card

/-- Number of columns of weight one that meet the row `h`. -/
noncomputable def singles (T : Finset (ι → F)) (h : ι → F) : Finset ι :=
  (supp h).filter (fun i => colWeight T i = 1)

theorem eq_of_colWeight_one {T : Finset (ι → F)} {i : ι} (h : colWeight T i = 1)
    {g g' : ι → F} (hg : g ∈ T) (hg' : g' ∈ T) (h1 : g i ≠ 0) (h2 : g' i ≠ 0) : g = g' :=
  Finset.card_le_one.mp h.le g (by simp [hg, h1]) g' (by simp [hg', h2])

/-- The column count behind the component bound, with its equality case. -/
theorem column_count (T : Finset (ι → F)) (V : Finset ι) (r : ℕ)
    (hrow : ∀ h ∈ T, supp h ⊆ V ∧ (supp h).card ≤ r + 1)
    (hcover : ∀ i ∈ V, ∃ h ∈ T, h i ≠ 0)
    (hsep : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ∀ c : F, ∃ h ∈ T, h i ≠ c * h j) :
    2 * V.card ≤ (r + 2) * T.card ∧
      (2 * V.card = (r + 2) * T.card →
        (∀ h ∈ T, (supp h).card = r + 1 ∧ (singles T h).card = 1) ∧
        ∀ i ∈ V, colWeight T i = 1 ∨ colWeight T i = 2) := by
  have hs : ∀ h ∈ T, (singles T h).card ≤ 1 := by
    intro h hh
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [singles, Finset.mem_filter, mem_supp] at hi hj
    by_contra hij
    obtain ⟨g, hg, hne⟩ := hsep i ((hrow h hh).1 (by simpa using hi.1)) j
      ((hrow h hh).1 (by simpa using hj.1)) hij (h i / h j)
    apply hne
    by_cases e : g = h
    · subst e; exact (div_mul_cancel₀ _ hj.1).symm
    · have a1 : g i = 0 := by
        by_contra h1; exact e (eq_of_colWeight_one hi.2 hg hh h1 hi.1)
      have a2 : g j = 0 := by
        by_contra h1; exact e (eq_of_colWeight_one hj.2 hg hh h1 hj.1)
      simp [a1, a2]
  have hcol : ∀ i ∈ V, 2 ≤ colWeight T i + if colWeight T i = 1 then 1 else 0 := by
    intro i hi
    obtain ⟨h, hh, h0⟩ := hcover i hi
    have : 0 < colWeight T i := Finset.card_pos.mpr ⟨h, by simp [hh, h0]⟩
    split <;> omega
  have hsum : ∑ i ∈ V, (colWeight T i + if colWeight T i = 1 then 1 else 0)
      = ∑ h ∈ T, ((supp h).card + (singles T h).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · simp only [colWeight, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, mem_supp, and_iff_right_iff_imp]
      exact fun h0 => (hrow h hh).1 (by simpa using h0)
    · have : ∀ i ∈ V, (if colWeight T i = 1 then 1 else 0)
          = ∑ h ∈ T, if (h i ≠ 0 ∧ colWeight T i = 1) then 1 else 0 := by
        intro i _
        by_cases h1 : colWeight T i = 1
        · simp only [h1, and_true, ite_true]
          rw [← Finset.card_filter]; exact h1.symm
        · simp [h1]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [singles, Finset.mem_filter, mem_supp]
      constructor
      · exact fun h => h.2
      · exact fun h0 => ⟨(hrow h hh).1 (by simpa using h0.1), h0⟩
  have h1 : 2 * V.card ≤ ∑ i ∈ V, (colWeight T i + if colWeight T i = 1 then 1 else 0) := by
    calc 2 * V.card = ∑ _i ∈ V, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hcol
  have hrow' : ∀ h ∈ T, (supp h).card + (singles T h).card ≤ r + 2 := fun h hh => by
    have := (hrow h hh).2; have := hs h hh; omega
  have h2 : ∑ h ∈ T, ((supp h).card + (singles T h).card) ≤ (r + 2) * T.card := by
    calc _ ≤ ∑ _h ∈ T, (r + 2) := Finset.sum_le_sum hrow'
      _ = _ := by simp [mul_comm]
  refine ⟨h1.trans (hsum ▸ h2), fun he => ⟨fun h hh => ?_, fun i hi => ?_⟩⟩
  · have e : ∑ h ∈ T, ((supp h).card + (singles T h).card) = ∑ _h ∈ T, (r + 2) := by
      have : ∑ _h ∈ T, (r + 2) = (r + 2) * T.card := by simp [mul_comm]
      omega
    have := (Finset.sum_eq_sum_iff_of_le hrow').mp e h hh
    have := (hrow h hh).2; have := hs h hh; omega
  · have e : ∑ _i ∈ V, 2 = ∑ i ∈ V, (colWeight T i + if colWeight T i = 1 then 1 else 0) := by
      have : ∑ _i ∈ V, 2 = 2 * V.card := by simp [mul_comm]
      omega
    have := (Finset.sum_eq_sum_iff_of_le hcol).mp e i hi
    split at this <;> omega

/-- A basis of the local span of a closed set satisfies the hypotheses of `column_count`. -/
theorem closed_count {C : Submodule F (ι → F)} {r : ℕ} (hC : TwoChecks C r) {V : Finset ι}
    (hV : Closed C r V) {T : Finset (ι → F)} (h0 : ↑T ⊆ checksIn C r V)
    (hsp : Submodule.span F (T : Set (ι → F)) = Submodule.span F (checksIn C r V)) :
    2 * V.card ≤ (r + 2) * T.card ∧
      (2 * V.card = (r + 2) * T.card →
        (∀ h ∈ T, (supp h).card = r + 1 ∧ (singles T h).card = 1) ∧
        ∀ i ∈ V, colWeight T i = 1 ∨ colWeight T i = 2) := by
  have hmem : ∀ h ∈ checksIn C r V, h ∈ Submodule.span F (T : Set (ι → F)) := fun h hh => by
    rw [hsp]; exact Submodule.subset_span hh
  refine column_count T V r (fun h hh => ⟨(h0 hh).2, (h0 hh).1.2.2⟩) ?_ ?_
  · intro i hi
    obtain ⟨h, hh, -, -, hhi, -⟩ := hC i
    by_contra hn
    push Not at hn
    have := eval_of_mem_span (i := i) (j := i) (c := 0) (fun g hg => by simpa using hn g hg)
      (hmem h ⟨hh, hV h hh i hi hhi⟩)
    exact hhi (by simpa using this)
  · intro i hi j hj hij c
    obtain ⟨h, hh, g, hg, hhi, hgi, hd⟩ := hC i
    have hw : ∃ w ∈ localChecks C r, w i ≠ 0 ∧ w j = 0 := by
      by_cases hj0 : h j = 0
      · exact ⟨h, hh, hhi, hj0⟩
      · refine ⟨g, hg, hgi, ?_⟩
        by_contra hgj
        exact hij (hd j hj0 hgj).symm
    obtain ⟨w, hw, hwi, hwj⟩ := hw
    by_contra hn
    push Not at hn
    have := eval_of_mem_span hn (hmem w ⟨hw, hV w hw i hi hwi⟩)
    exact hwi (by simpa [hwj] using this)

theorem two_mul_card_le {C : Submodule F (ι → F)} {r : ℕ} (hC : TwoChecks C r) {V : Finset ι}
    (hV : Closed C r V) : 2 * V.card ≤ (r + 2) * localRank C r V := by
  obtain ⟨T, -, h0, -, hsp, hc⟩ := exists_basis_extend C r V (T₀ := ∅) (by simp) (by simp)
  exact hc ▸ (closed_count hC hV h0 hsp).1

theorem card_le_mul_rank {C : Submodule F (ι → F)} {r : ℕ} (hr : 2 ≤ r) (hC : TwoChecks C r)
    {V : Finset ι} (hV : Closed C r V) : V.card ≤ r * localRank C r V := by
  have := two_mul_card_le hC hV
  nlinarith

theorem closed_univ (C : Submodule F (ι → F)) (r : ℕ) : Closed C r univ := fun _ _ _ _ _ => by simp

theorem Closed.sdiff {C : Submodule F (ι → F)} {r : ℕ} {V W : Finset ι} (hV : Closed C r V)
    (hW : Closed C r W) : Closed C r (V \ W) := by
  intro h hh i hi hhi j hj
  rw [Finset.mem_sdiff] at hi ⊢
  exact ⟨hV h hh i hi.1 hhi hj, fun hjW => hi.2 (hW h hh j hjW (by simpa using hj)
    (by simpa using hhi))⟩

/-- Local ranks of disjoint sets add up to at most the local rank of a set containing both. -/
theorem localRank_add_le (C : Submodule F (ι → F)) (r : ℕ) {V W X : Finset ι}
    (hd : Disjoint V W) (hV : V ⊆ X) (hW : W ⊆ X) :
    localRank C r V + localRank C r W ≤ localRank C r X := by
  have hb : Submodule.span F (checksIn C r V) ⊓ Submodule.span F (checksIn C r W) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro g ⟨h1, h2⟩
    have a := supp_subset_of_mem_span (T := checksIn C r V) (fun h hh => hh.2) h1
    have b := supp_subset_of_mem_span (T := checksIn C r W) (fun h hh => hh.2) h2
    rw [← supp_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun i hi => Finset.disjoint_left.mp hd (a hi) (b hi)
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (checksIn C r V))
    (Submodule.span F (checksIn C r W))
  rw [hb, finrank_bot, add_zero] at this
  unfold localRank
  rw [← this]
  exact Submodule.finrank_mono (sup_le (Submodule.span_mono (checksIn_mono C r hV))
    (Submodule.span_mono (checksIn_mono C r hW)))

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
