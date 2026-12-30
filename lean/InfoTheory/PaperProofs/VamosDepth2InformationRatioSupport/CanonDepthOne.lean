import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.MaskTools

/-! The averaged depth-one entropies depend only on the canonical key. -/

open InfoTheory
open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

theorem pp_one_mem (c : Case) : 1 ∈ ppSubgroup c := by
  cases c <;> simp [ppSubgroup, Case.dealer]

theorem pp_mul_mem (c : Case) :
    ∀ a ∈ ppSubgroup c, ∀ b ∈ ppSubgroup c, a * b ∈ ppSubgroup c := by
  cases c <;> decide

theorem pp_sq (c : Case) : ∀ a ∈ ppSubgroup c, a * a = 1 := by
  cases c <;> decide

/-- One term of the average over independent per-page symmetries. -/
def hd1Term {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ)
    (ps : Fin (c.layout .depthOne).copies → Equiv.Perm (Fin (c.layout .depthOne).page.length)) : ℝ :=
  avgStab c.dealer fun p =>
    maskEnt (flatCopyDistPerm (c.layout .depthOne) ps (relabelByList p P)) m /
      maskEnt P (2 ^ c.dealer)

def pagePerms (c : Case) :
    Finset (Fin (c.layout .depthOne).copies → Equiv.Perm (Fin (c.layout .depthOne).page.length)) :=
  Fintype.piFinset fun _ => ppSubgroup c

theorem hd1Bar_eq {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) (m : ℕ) :
    hd1Bar c P m = (∑ ps ∈ pagePerms c, hd1Term c P m ps) / ((pagePerms c).card : ℝ) := rfl

theorem pagePerms_card_pos (c : Case) : 0 < ((pagePerms c).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨fun _ => 1, Fintype.mem_piFinset.mpr fun _ => pp_one_mem c⟩)

theorem hd1Term_pagePerm {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (hm : m < 2 ^ (c.layout .depthOne).width) (hm' : m' < 2 ^ (c.layout .depthOne).width)
    (hsp : (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m)
    (σ : Equiv.Perm (Fin (c.layout .depthOne).copies))
    (hσ : ∀ j : Fin (c.layout .depthOne).copies,
      ((c.layout .depthOne).pageMasks m')[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      ((c.layout .depthOne).pageMasks m)[(σ j).val]'(by simp [CopyLayout.pageMasks, (σ j).isLt]))
    (ps : Fin (c.layout .depthOne).copies → Equiv.Perm (Fin (c.layout .depthOne).page.length)) :
    hd1Term c P m' ps = hd1Term c P m (ps ∘ σ.symm) := by
  unfold hd1Term
  refine avgStab_congr fun p _ => ?_
  rw [flatCopyDistPerm_pagePerm_eq _ ps σ (relabelByList p P) m m' hm hm' hsp hσ]

theorem hd1Term_perPage {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (ps qs : Fin (c.layout .depthOne).copies → Equiv.Perm (Fin (c.layout .depthOne).page.length))
    (hsp : (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m)
    (hpg : ∀ j : Fin (c.layout .depthOne).copies,
      ((c.layout .depthOne).pageMasks m')[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permMask (qs j)
        (((c.layout .depthOne).pageMasks m)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]))) :
    hd1Term c P m' ps = hd1Term c P m (fun j => (qs j).trans (ps j)) := by
  unfold hd1Term
  refine avgStab_congr fun p _ => ?_
  rw [flatCopyDistPerm_perPage_eq _ ps qs (relabelByList p P) m m' hsp hpg]

/-- Permutations of the depth-one pages. -/
theorem hd1Bar_pagePerm {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {m m' : ℕ}
    (hm : m < 2 ^ (c.layout .depthOne).width) (hm' : m' < 2 ^ (c.layout .depthOne).width)
    (hsp : (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m)
    (hperm : ((c.layout .depthOne).pageMasks m').Perm ((c.layout .depthOne).pageMasks m)) :
    hd1Bar c P m = hd1Bar c P m' := by
  obtain ⟨σ, hσ⟩ := pages_perm_exists_equiv (pageMasks_length _ m') (pageMasks_length _ m) hperm
  rw [hd1Bar_eq, hd1Bar_eq]
  refine congrArg (· / ((pagePerms c).card : ℝ)) (Eq.symm ?_)
  refine Finset.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) ?_ ?_
  · intro ps
    unfold pagePerms
    rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun h j => h (σ.symm j), fun h j => ?_⟩
    have hj := h (σ j)
    change ps (σ.symm (σ j)) ∈ ppSubgroup c at hj
    rwa [Equiv.symm_apply_apply] at hj
  · intro ps _
    exact hd1Term_pagePerm c P hm hm' hsp σ hσ ps

/-- Independent symmetries on the separate depth-one pages. -/
theorem hd1Bar_perPage {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    (qs : Fin (c.layout .depthOne).copies → Equiv.Perm (Fin (c.layout .depthOne).page.length))
    (hqs : ∀ j, qs j ∈ ppSubgroup c) {m m' : ℕ}
    (hsp : (c.layout .depthOne).spineMask m' = (c.layout .depthOne).spineMask m)
    (hpg : ∀ j : Fin (c.layout .depthOne).copies,
      ((c.layout .depthOne).pageMasks m')[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permMask (qs j)
        (((c.layout .depthOne).pageMasks m)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]))) :
    hd1Bar c P m = hd1Bar c P m' := by
  rw [hd1Bar_eq, hd1Bar_eq]
  refine congrArg (· / ((pagePerms c).card : ℝ)) (Eq.symm ?_)
  refine Finset.sum_equiv (Equiv.mulRight qs) ?_ ?_
  · intro ps
    unfold pagePerms
    rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun h j => pp_mul_mem c _ (h j) _ (hqs j), fun h j => ?_⟩
    have hj := pp_mul_mem c _ (h j) _ (hqs j)
    change ps j * qs j * qs j ∈ ppSubgroup c at hj
    rwa [mul_assoc, pp_sq c _ (hqs j), mul_one] at hj
  · intro ps _
    exact hd1Term_perPage c P ps qs hsp hpg

/-- A page list commuting with the exchange of the last two atoms commutes as a permutation. -/
theorem listToPerm_comm_swap {t : List ℕ} (ht : isPermList 3 t = true)
    (h : compPermList [0, 2, 1] t = compPermList t [0, 2, 1]) (x : Fin 3) :
    listToPerm t ht (Equiv.swap 1 2 x) = Equiv.swap 1 2 (listToPerm t ht x) := by
  have hlen : t.length = 3 := by simpa [isPermList] using (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.mp hlen
  have h0 := isPermList_lt ht (i := 0) (by omega)
  have h1 := isPermList_lt ht (i := 1) (by omega)
  have h2 := isPermList_lt ht (i := 2) (by omega)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  interval_cases a <;> interval_cases b <;> interval_cases d <;>
    first
      | exact absurd ht (by decide)
      | exact absurd h (by decide)
      | (fin_cases x <;> rfl)

theorem depthOneSyms_check (c : Case) (hc : c.depthOneCopies ≠ 0) :
    checkDepthOneSyms c = true := by
  cases c with
  | twoPure => exact absurd rfl hc
  | twoCoupled => exact depthOneSyms_valid.1
  | threeThree => exact depthOneSyms_valid.2.1
  | threeFour => exact depthOneSyms_valid.2.2

/-- Every depth-one symmetry is induced by an element of the dealer stabilizer. -/
theorem depthOneSymmetries_spec (c : Case) (hc : c.depthOneCopies ≠ 0) {st : List ℕ × List ℕ}
    (hst : st ∈ depthOneSymmetries c) :
    isPermList (c.layout .depthOne).spine.length st.1 = true ∧
      isPermList (c.layout .depthOne).page.length st.2 = true ∧
      ∃ q ∈ stabilizer c.dealer, induced q (c.layout .depthOne).spine = some st.1 ∧
        induced q (c.layout .depthOne).page = some st.2 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (depthOneSyms_check c hc)).1 st hst
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨q, hq, h5⟩ := List.any_eq_true.mp h2
  obtain ⟨h6, h7⟩ := Bool.and_eq_true_iff.mp h5
  exact ⟨h3, h4, q, hq, by simpa using h6, by simpa using h7⟩

/-- A global symmetry commutes with all independent per-page symmetries. -/
theorem pp_comm (c : Case) {st : List ℕ × List ℕ} (hst : st ∈ depthOneSymmetries c)
    (ht : isPermList (c.layout .depthOne).page.length st.2 = true) :
    ∀ τ ∈ ppSubgroup c,
      ((listToPerm st.2 ht).symm.trans τ).trans (listToPerm st.2 ht) = τ := by
  intro τ hτ
  have hone : τ = 1 → ((listToPerm st.2 ht).symm.trans τ).trans (listToPerm st.2 ht) = τ := by
    rintro rfl
    ext r
    simp
  have hsw (hc0 : c.dealer = 0)
      (h : ∀ x, listToPerm st.2 ht (τ x) = τ (listToPerm st.2 ht x)) :
      ((listToPerm st.2 ht).symm.trans τ).trans (listToPerm st.2 ht) = τ := by
    ext r
    have hr := h ((listToPerm st.2 ht).symm r)
    rw [Equiv.apply_symm_apply] at hr
    exact congrArg Fin.val hr
  cases c with
  | twoPure => exact hone (by simpa [ppSubgroup, Case.dealer] using hτ)
  | twoCoupled => exact hone (by simpa [ppSubgroup, Case.dealer] using hτ)
  | threeThree =>
    have hcm : compPermList [0, 2, 1] st.2 = compPermList st.2 [0, 2, 1] := by
      simpa using List.all_eq_true.mp (depthOne_perPage_comm .threeThree rfl) st hst
    have hτ' : τ = 1 ∨ τ = Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      simpa [ppSubgroup, Case.dealer] using hτ
    rcases hτ' with h | h
    · exact hone h
    · subst h
      exact hsw rfl (listToPerm_comm_swap ht hcm)
  | threeFour =>
    have hcm : compPermList [0, 2, 1] st.2 = compPermList st.2 [0, 2, 1] := by
      simpa using List.all_eq_true.mp (depthOne_perPage_comm .threeFour rfl) st hst
    have hτ' : τ = 1 ∨ τ = Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      simpa [ppSubgroup, Case.dealer] using hτ
    rcases hτ' with h | h
    · exact hone h
    · subst h
      exact hsw rfl (listToPerm_comm_swap ht hcm)

/-- Global symmetries that preserve the depth-one spine and page. -/
theorem hd1Bar_global {k : ℕ} (c : Case) (hc : c.depthOneCopies ≠ 0)
    (P : ProbDist (Fin 8 → Fin k)) {st : List ℕ × List ℕ} (hst : st ∈ depthOneSymmetries c)
    {m m' : ℕ} (h : ActsOn (c.layout .depthOne) st.1 st.2 m m') :
    hd1Bar c P m = hd1Bar c P m' := by
  obtain ⟨hs, ht, q, hq, hq1, hq2⟩ := depthOneSymmetries_spec c hc hst
  have hqp := stabilizer_perm hq
  rw [hd1Bar_eq, hd1Bar_eq]
  refine congrArg (· / ((pagePerms c).card : ℝ)) ?_
  refine Finset.sum_congr rfl fun ps hps => ?_
  have hps' : ∀ j, ps j ∈ ppSubgroup c := Fintype.mem_piFinset.mp hps
  have hshift := avgStab_shift c P hq hqp fun Q =>
    maskEnt (flatCopyDistPerm (c.layout .depthOne) ps Q) m / maskEnt P (2 ^ c.dealer)
  unfold hd1Term
  refine hshift.symm.trans (avgStab_congr fun p _ => ?_)
  have hg := flatCopyDistPerm_global_equiv (c.layout .depthOne) hqp hs ht
    (induced_perm hq1 hs) (induced_perm hq2 ht) ps (relabelByList p P) m m' h.1 h.page
  rw [show (fun j => ((listToPerm st.2 ht).symm.trans (ps j)).trans (listToPerm st.2 ht)) = ps from
    funext fun j => pp_comm c hst ht (ps j) (hps' j)] at hg
  rw [hg]

/-! ### The canonical key -/

/-- The per-page representative used by `canonicalCopy`. -/
def pgCanon (c : Case) (x : ℕ) : ℕ :=
  (((depthOneSymmetries c).filter fun s =>
    s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd).foldl
      (fun q p => min q (permute p x)) x

theorem canonicalCopy_depthOne (c : Case) (m : ℕ) : canonicalCopy c .depthOne m =
    (depthOneSymmetries c).foldl (fun z st => min z
      (key (permute st.1 ((c.layout .depthOne).spineMask m))
        (((c.layout .depthOne).pageMasks m).map fun x => pgCanon c (permute st.2 x))))
      (key ((c.layout .depthOne).spineMask m)
        (((c.layout .depthOne).pageMasks m).map (pgCanon c))) := rfl

theorem permute_swap_eq : ∀ x : Fin 8,
    permute [0, 2, 1] x.val = permMask (Equiv.swap (1 : Fin 3) 2) x.val := by decide

theorem pgCanon_spec (c : Case) (hc : c.depthOneCopies ≠ 0) {x : ℕ} (hx : x < 8) :
    ∃ τ ∈ ppSubgroup c, pgCanon c x = permMask τ x := by
  have hone : permMask (1 : Equiv.Perm (Fin (c.layout .depthOne).page.length)) x = x :=
    permMask_one (by rw [page_length c (by decide)]; exact hx)
  have hid : permute [0, 1, 2] x = x := permute_range (n := 3) hx
  rcases foldl_min_mem (fun q => permute q x) (((depthOneSymmetries c).filter fun s =>
    s.1 == List.range (c.layout .depthOne).spine.length).map Prod.snd) x with h | ⟨q, hq, h⟩
  · exact ⟨1, pp_one_mem c, h.trans hone.symm⟩
  · cases c with
    | twoPure => exact absurd rfl hc
    | twoCoupled =>
      have hq1 : q = [0, 1, 2] := by
        simpa using List.all_eq_true.mp (depthOne_perPage_dealer4 .twoCoupled rfl) q hq
      subst hq1
      exact ⟨1, pp_one_mem _, (h.trans hid).trans hone.symm⟩
    | threeThree =>
      have hq1 : q = [0, 1, 2] ∨ q = [0, 2, 1] := by
        simpa using List.all_eq_true.mp (depthOne_perPage_dealer0 .threeThree rfl) q hq
      rcases hq1 with rfl | rfl
      · exact ⟨1, pp_one_mem _, (h.trans hid).trans hone.symm⟩
      · exact ⟨Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, by simp [ppSubgroup, Case.dealer],
          h.trans (permute_swap_eq ⟨x, hx⟩)⟩
    | threeFour =>
      have hq1 : q = [0, 1, 2] ∨ q = [0, 2, 1] := by
        simpa using List.all_eq_true.mp (depthOne_perPage_dealer0 .threeFour rfl) q hq
      rcases hq1 with rfl | rfl
      · exact ⟨1, pp_one_mem _, (h.trans hid).trans hone.symm⟩
      · exact ⟨Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, by simp [ppSubgroup, Case.dealer],
          h.trans (permute_swap_eq ⟨x, hx⟩)⟩

theorem hd1Bar_rep {k : ℕ} (c : Case) (hc : c.depthOneCopies ≠ 0)
    (P : ProbDist (Fin 8 → Fin k)) {m : ℕ} (hm : m < 2 ^ (c.layout .depthOne).width) :
    ∃ m' < 2 ^ (c.layout .depthOne).width,
      key ((c.layout .depthOne).spineMask m') ((c.layout .depthOne).pageMasks m') =
        canonicalCopy c .depthOne m ∧ hd1Bar c P m = hd1Bar c P m' := by
  have step : ∃ u < 2 ^ (c.layout .depthOne).width,
      canonicalCopy c .depthOne m = key ((c.layout .depthOne).spineMask u)
        (((c.layout .depthOne).pageMasks u).map (pgCanon c)) ∧
      hd1Bar c P m = hd1Bar c P u := by
    rw [canonicalCopy_depthOne]
    rcases foldl_min_mem (fun st : List ℕ × List ℕ =>
        key (permute st.1 ((c.layout .depthOne).spineMask m))
          (((c.layout .depthOne).pageMasks m).map fun x => pgCanon c (permute st.2 x)))
        (depthOneSymmetries c) (key ((c.layout .depthOne).spineMask m)
          (((c.layout .depthOne).pageMasks m).map (pgCanon c))) with h0 | ⟨st, hst, h⟩
    · exact ⟨m, hm, h0, rfl⟩
    · obtain ⟨h1, h2, _⟩ := depthOneSymmetries_spec c hc hst
      obtain ⟨u, hu, ha⟩ := exists_actsOn (c.layout .depthOne) h1 h2 m
      refine ⟨u, hu, ?_, hd1Bar_global c hc P hst ha⟩
      rw [h, ha.1, ha.2, List.map_map]
      rfl
  obtain ⟨u, hu, hkey, hbar⟩ := step
  have hu8 (j : Fin (c.layout .depthOne).copies) :
      ((c.layout .depthOne).pageMasks u)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) < 8 :=
    pageMasks_lt_eight c (by decide) u _ (List.getElem_mem _)
  choose qs hqs hqe using fun j => pgCanon_spec c hc (hu8 j)
  obtain ⟨m', hm', h1, h2⟩ := exists_mask_of_spine_pages (c.layout .depthOne)
    ((c.layout .depthOne).spineMask u) (((c.layout .depthOne).pageMasks u).map (pgCanon c))
    (spineMask_lt _ u) (by rw [List.length_map, pageMasks_length]) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ, _, hτ⟩ := pgCanon_spec c hc (pageMasks_lt_eight c (by decide) u y hy)
      rw [hτ]
      exact permMask_lt τ y)
  refine ⟨m', hm', by rw [h1, h2, hkey], hbar.trans (hd1Bar_perPage c P qs hqs h1 fun j => ?_)⟩
  simp only [h2, List.getElem_map]
  exact hqe j

theorem hd1Bar_eq_of_canon {k : ℕ} (c : Case) (hc : c.depthOneCopies ≠ 0)
    (P : ProbDist (Fin 8 → Fin k)) {m₁ m₂ : ℕ}
    (hm₁ : m₁ < 2 ^ (c.layout .depthOne).width) (hm₂ : m₂ < 2 ^ (c.layout .depthOne).width)
    (hcan : canonicalCopy c .depthOne m₁ = canonicalCopy c .depthOne m₂) :
    hd1Bar c P m₁ = hd1Bar c P m₂ := by
  obtain ⟨r₁, hr₁, hk₁, hb₁⟩ := hd1Bar_rep c hc P hm₁
  obtain ⟨r₂, hr₂, hk₂, hb₂⟩ := hd1Bar_rep c hc P hm₂
  obtain ⟨hsp, hperm⟩ := key_eq_iff_perm
    ((pageMasks_length _ r₁).trans (pageMasks_length _ r₂).symm)
    (pageMasks_lt_eight c (by decide) r₁) (pageMasks_lt_eight c (by decide) r₂)
    (hk₁.trans (hcan.trans hk₂.symm))
  rw [hb₁, hb₂]
  exact hd1Bar_pagePerm c P hr₁ hr₂ hsp.symm hperm.symm

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
