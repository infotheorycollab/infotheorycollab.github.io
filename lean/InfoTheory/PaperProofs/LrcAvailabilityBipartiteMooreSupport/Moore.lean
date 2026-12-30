import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.K4Block
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Layers

/-! The bipartite Moore converse, Theorem 2(a), necessity. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The bipartite Moore bound `B*(r, t, j)`: for `j = 2s` it is `1 + tr Σ_{i<s} [r(t-1)]^i`, and
for `j = 2s + 1` it is `(r+1) Σ_{i≤s} [r(t-1)]^i`. -/
def Bstar (r t j : ℕ) : ℕ :=
  if j % 2 = 0 then 1 + t * r * ∑ i ∈ range (j / 2), (r * (t - 1)) ^ i
  else (r + 1) * ∑ i ∈ range (j / 2 + 1), (r * (t - 1)) ^ i

theorem jPar_crit {r j : ℕ} (hr : 2 ≤ r) : jPar (1 + j * (r - 1)) r = j := by
  refine le_antisymm ((jPar_le hr).mpr (by rw [mul_comm]; omega)) ?_
  by_contra h
  have h1 := (jPar_le (k := 1 + j * (r - 1)) hr).mp le_rfl
  have h2 := Nat.mul_lt_mul_of_pos_left (not_le.mp h) (show 0 < r - 1 by omega)
  rw [mul_comm (r - 1) j] at h2
  omega

/-- No `j` independent local checks cover at most `rj` coordinates. -/
def NoSaving (C : Submodule F (ι → F)) (r j : ℕ) : Prop :=
  ∀ T : Finset (ι → F), ↑T ⊆ localChecks C r → LinearIndepOn F id (T : Set (ι → F)) →
    T.card = j → r * j < (cover T).card

theorem noSaving_of_optimal {C : Submodule F (ι → F)} {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (hk : finrank F C = 1 + j * (r - 1))
    (hd : (minDist C : ℤ) = boundD (Fintype.card ι) (1 + j * (r - 1)) r) : NoSaving C r j := by
  intro T hT hi hc
  by_contra hlt
  have hp : 1 ≤ j * (r - 1) := Nat.mul_pos hj (by omega)
  have e : r * j = j * (r - 1) + j := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have := converse_strict hk (by omega) (fun h hh => (hT hh).1) hi (by rw [hc]; omega)
  rw [boundD, jPar_crit hr] at hd
  omega

/-- A dependent finite set contains a circuit: a set all of whose rows can be deleted to leave an
independent set, and in which every covered column has weight at least two. -/
theorem exists_circuit {T₀ : Finset (ι → F)} (hd : ¬ LinearIndepOn F id (T₀ : Set (ι → F))) :
    ∃ T ⊆ T₀, T.Nonempty ∧ (∀ h ∈ T, LinearIndepOn F id ((T.erase h : Finset (ι → F)) : Set (ι → F))) ∧
      ∀ i ∈ cover T, 2 ≤ colWeight T i := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
    (T₀.powerset.filter (fun T : Finset (ι → F) => ¬ LinearIndepOn F id (T : Set (ι → F)))) Finset.card
    ⟨T₀, by simp [hd]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have herase : ∀ h ∈ T, LinearIndepOn F id ((T.erase h : Finset (ι → F)) : Set (ι → F)) := by
    intro h hh
    by_contra hn
    have := hmin (T.erase h) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset _ _).trans hT.1, hn⟩)
    have := Finset.card_erase_lt_of_mem hh
    omega
  have hdep := hT.2
  rw [linearIndepOn_finset_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg, x, hx, hgx⟩ := hdep
  refine ⟨T, hT.1, ⟨x, hx⟩, herase, fun i hi => ?_⟩
  obtain ⟨y, hy, hyi⟩ := mem_cover.mp hi
  by_contra hlt
  have hone : colWeight T i = 1 := by
    have : 0 < colWeight T i := Finset.card_pos.mpr ⟨y, by simp [hy, hyi]⟩
    omega
  have hg' : ∑ z ∈ T, g z • z = 0 := by simpa using hg
  have h1 : (∑ z ∈ T, g z • z) i = g y * y i := by
    rw [Finset.sum_apply, Finset.sum_eq_single y]
    · rfl
    · intro z hz hzy
      have : z i = 0 := by by_contra h; exact hzy (eq_of_colWeight_one hone hz hy h hyi)
      simp [this]
    · exact fun h => absurd hy h
  rw [hg'] at h1
  have hgy : g y = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hyi
  have hxy : x ≠ y := fun e => hgx (e ▸ hgy)
  refine hgx ((linearIndepOn_finset_iff.mp (herase y hy)) g ?_ x (Finset.mem_erase.mpr ⟨hxy, hx⟩))
  rw [← Finset.add_sum_erase T _ hy, hgy, zero_smul, zero_add] at hg'
  simpa using hg'

section Large

variable {C : Submodule F (ι → F)} {r t j : ℕ} (hr : 2 ≤ r) (hns : NoSaving C r j) (hj1 : 1 ≤ j)
  (K : Comp C r) (hK : j < localRank C r (compSet K))

include hns hK in
/-- No independent set of at most `j` checks of a large component saves a coordinate. -/
theorem large_no_saving {T₀ : Finset (ι → F)} (hT₀ : ↑T₀ ⊆ checksIn C r (compSet K))
    (hi₀ : LinearIndepOn F id (T₀ : Set (ι → F))) (hne : T₀.Nonempty) (hc : T₀.card ≤ j) :
    r * T₀.card < (cover T₀).card := by
  by_contra hlt
  obtain ⟨T, h1, h2, h3, h4⟩ := extend_in_component (compSet_closed K) (compSet_minimal K) hK hT₀
    hi₀ hne hc (not_lt.mp hlt)
  exact absurd (hns T h1 h2 h3) (not_lt.mpr h4)

include hns hK hj1 in
theorem large_weight {h : ι → F} (hh : h ∈ checksIn C r (compSet K)) : (supp h).card = r + 1 := by
  refine le_antisymm hh.1.2.2 ?_
  have := large_no_saving hns K hK (T₀ := {h}) (by simpa using hh)
    (by simpa using (LinearIndepOn.singleton (R := F) (v := id) (i := h) hh.1.2.1)) (by simp)
    (by simpa using hj1)
  have e : cover {h} = supp h := by simp [cover]
  rw [e] at this; simp at this; omega

/-- The supports of the local checks of a component. -/
abbrev Supports (C : Submodule F (ι → F)) (r : ℕ) (V : Finset ι) :=
  {S : Finset ι // ∃ h ∈ checksIn C r V, supp h = S}

include hr hns hK hj1 in
theorem large_sparse : Sparse (fun S : Supports C r (compSet K) => (S : Finset ι)) r j := by
  intro U hU hUj
  choose g hg hgs using fun S : Supports C r (compSet K) => S.2
  have hinj : Function.Injective g := fun S S' h => Subtype.ext (by rw [← hgs S, ← hgs S', h])
  have key : ∀ X : Finset (Supports C r (compSet K)), cover (X.image g) =
      nbhd (fun S : Supports C r (compSet K) => (S : Finset ι)) X := by
    intro X; ext i
    rw [mem_cover, mem_nbhd]
    constructor
    · rintro ⟨h, hh, hi⟩
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨S, hS, by rw [← hgs S]; simpa using hi⟩
    · rintro ⟨S, hS, hi⟩
      exact ⟨g S, Finset.mem_image_of_mem g hS, by rw [← hgs S] at hi; simpa using hi⟩
  have hsub : ∀ X : Finset (Supports C r (compSet K)),
      ((X.image g : Finset (ι → F)) : Set (ι → F)) ⊆ checksIn C r (compSet K) := by
    intro X h hh
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
    exact hg S
  by_cases hli : LinearIndepOn F id ((U.image g : Finset (ι → F)) : Set (ι → F))
  · have := large_no_saving hns K hK (hsub U) hli (hU.image g)
      (by rwa [Finset.card_image_of_injective _ hinj])
    rw [key, Finset.card_image_of_injective _ hinj] at this
    omega
  · exfalso
    obtain ⟨T, hTU, ⟨x, hx⟩, herase, hcol⟩ := exists_circuit hli
    have hTc : ∀ h ∈ T, h ∈ checksIn C r (compSet K) := fun h hh => hsub U (hTU hh)
    have hTcard : T.card ≤ j := (Finset.card_le_card hTU).trans
      (by rwa [Finset.card_image_of_injective _ hinj])
    have hxw := large_weight hns hj1 K hK (hTc x hx)
    -- another row meets `x`
    have hthree : 3 ≤ T.card := by
      by_contra hlt
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (supp x).card by omega)
      have hi' := (mem_supp x i).mp hi
      have h2 := hcol i (mem_cover.mpr ⟨x, hx, hi'⟩)
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (show 1 < (T.filter (fun h => h i ≠ 0)).card from h2) x
      have hyT := (Finset.mem_filter.mp hy).1
      have hall : ∀ l, (x l ≠ 0 ∨ y l ≠ 0) → x l ≠ 0 ∧ y l ≠ 0 := by
        intro l hl
        have h3 := hcol l (mem_cover.mpr (hl.elim (fun h => ⟨x, hx, h⟩) (fun h => ⟨y, hyT, h⟩)))
        have h4 : T.filter (fun h => h l ≠ 0) = T :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by unfold colWeight at h3; omega)
        exact ⟨(Finset.mem_filter.mp (h4.symm.subset hx)).2,
          (Finset.mem_filter.mp (h4.symm.subset hyT)).2⟩
      have hs : supp x = supp y := by
        ext l; rw [mem_supp, mem_supp]
        exact ⟨fun h => (hall l (Or.inl h)).2, fun h => (hall l (Or.inr h)).1⟩
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp (hTU hx)
      obtain ⟨S', -, rfl⟩ := Finset.mem_image.mp (hTU hyT)
      rw [hgs, hgs] at hs
      exact hyx (by rw [Subtype.ext hs])
    have hcount : 2 * (cover T).card ≤ (r + 1) * T.card := by
      have h1 : ∑ i ∈ cover T, colWeight T i = ∑ h ∈ T, (supp h).card := by
        have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := T) (t := cover T) (fun h i => h i ≠ 0)
        simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
        refine this.symm.trans (Finset.sum_congr rfl fun h hh => congrArg Finset.card ?_)
        ext i
        simp only [Finset.mem_filter, mem_supp, and_iff_right_iff_imp]
        exact fun hi => mem_cover.mpr ⟨h, hh, hi⟩
      calc 2 * (cover T).card = ∑ _i ∈ cover T, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ cover T, colWeight T i := Finset.sum_le_sum hcol
        _ = ∑ h ∈ T, (supp h).card := h1
        _ ≤ ∑ _h ∈ T, (r + 1) := Finset.sum_le_sum fun h hh => (hTc h hh).1.2.2
        _ = (r + 1) * T.card := by simp [mul_comm]
    have hec := Finset.card_erase_of_mem hx
    have h5 := large_no_saving hns K hK (T₀ := T.erase x)
      (fun h hh => hTc h (Finset.mem_of_mem_erase (Finset.mem_coe.mp hh))) (herase x hx)
      (Finset.card_pos.mp (by omega)) (by omega)
    have h6 : (cover (T.erase x)).card ≤ (cover T).card := Finset.card_le_card fun i hi => by
      obtain ⟨h, hh, hi'⟩ := mem_cover.mp hi
      exact mem_cover.mpr ⟨h, Finset.mem_of_mem_erase hh, hi'⟩
    obtain ⟨a, ha⟩ : ∃ a, T.card = a + 3 := ⟨T.card - 3, by omega⟩
    rw [hec, ha, show a + 3 - 1 = a + 2 by omega] at h5
    rw [ha] at hcount
    nlinarith

include hr hns hK hj1 in
/-- A component of rank more than `j` has at least `B*(r, t, j)` coordinates. -/
theorem large_card (hC : HasAvailability C r t) (ht : 2 ≤ t) :
    Bstar r t j ≤ Fintype.card ι := by
  set A := fun S : Supports C r (compSet K) => (S : Finset ι) with hAdef
  have hA : ∀ S, (A S).card = r + 1 := fun S => by
    obtain ⟨h, hh, hS⟩ := S.2
    show (S : Finset ι).card = r + 1
    rw [← hS]; exact large_weight hns hj1 K hK hh
  have hS := large_sparse hr hns hj1 K hK
  have hdeg : ∀ v ∈ compSet K, t ≤ deg A v := by
    intro v hv
    obtain ⟨c, hc, hd⟩ := exists_checks hC v
    have hcK : ∀ s, c s ∈ checksIn C r (compSet K) := fun s =>
      ⟨(hc s).1, compSet_closed K _ (hc s).1 v hv (hc s).2⟩
    have hinj : Function.Injective
        (fun s => (⟨supp (c s), c s, hcK s, rfl⟩ : Supports C r (compSet K))) := by
      intro s s' hs
      by_contra hne
      have hs' : supp (c s) = supp (c s') := congrArg Subtype.val hs
      have : supp (c s) ⊆ {v} := fun l hl => by
        simpa using hd s s' hne l ((mem_supp _ _).mp hl) ((mem_supp _ _).mp (hs' ▸ hl))
      have h1 := Finset.card_le_card this
      rw [large_weight hns hj1 K hK (hcK s)] at h1
      simp at h1; omega
    have := Finset.card_le_card_of_injOn (s := univ) (t := univ.filter (fun S => v ∈ A S)) _
      (fun s _ => by simpa [A] using (hc s).2) hinj.injOn
    simpa [deg] using this
  have hτ : ∀ v, 0 < deg A v → t ≤ deg A v := by
    intro v hv
    obtain ⟨S, hS'⟩ := Finset.card_pos.mp hv
    refine hdeg v ?_
    obtain ⟨h, hh, hs⟩ := S.2
    refine hh.2 ?_
    rw [hs]; simpa using hS'
  obtain ⟨v, hv⟩ := compSet_nonempty K
  unfold Bstar
  split_ifs with hpar
  · have := coords_total (B := ∅) (N₀ := {v}) hA (by simp [nbhd]) (by simp) hS hτ
      (by intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact lt_of_lt_of_le (by omega) (hdeg _ hv))
      (j / 2) (by simp; omega)
    refine le_trans (le_of_eq ?_) (this.trans (Finset.card_le_univ _))
    rw [Finset.card_singleton, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  · obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < t) (hdeg v hv))
    have := coords_total (B := {S₀}) (N₀ := A S₀) hA (by simp [nbhd]) (by rw [hA]; simp) hS hτ
      (by
        intro u hu
        exact Finset.card_pos.mpr ⟨S₀, by simpa using hu⟩)
      (j / 2) (by simp; omega)
    refine le_trans (le_of_eq ?_) (this.trans (Finset.card_le_univ _))
    rw [hA, Finset.sum_range_succ', mul_add, pow_zero, mul_one, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_singleton, pow_succ]; ring

end Large

/-- Theorem 2(a), necessity: below `B*(r, t, j)` an optimal code has `r = t = 2`, `6 ∣ n`,
`k ≤ n/2` and `3 ∤ j`. -/
theorem moore_necessity {C : Submodule F (ι → F)} {n r t j : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hj : 1 ≤ j) (hn : Fintype.card ι = n) (hk : finrank F C = 1 + j * (r - 1))
    (hC : HasAvailability C r t) (hd : (minDist C : ℤ) = boundD n (1 + j * (r - 1)) r)
    (hB : n < Bstar r t j) :
    r = 2 ∧ t = 2 ∧ 6 ∣ n ∧ 2 * (1 + j * (r - 1)) ≤ n ∧ ¬ 3 ∣ j := by
  subst hn
  have hT := hC.twoChecks ht
  have hns := noSaving_of_optimal hr hj hk hd
  have hjM : j ≤ localRank C r univ := by
    have := jPar_le_rank hr hT hk; rwa [jPar_crit hr] at this
  have hsmall : ∀ K : Comp C r, localRank C r (compSet K) ≤ j := fun K => by
    by_contra h
    exact absurd (large_card hr hns hj K (not_le.mp h) hC ht) (not_le.mpr hB)
  have hfull : ∀ K : Comp C r, (compSet K).card = r * localRank C r (compSet K) := fun K => by
    by_contra h
    obtain ⟨T, h1, h2, h3, h4⟩ := deficient_checks hr hT (compSet_closed K)
      (lt_of_le_of_ne (card_le_mul_rank hr hT (compSet_closed K)) h) j (hsmall K) hjM
    exact absurd (hns T h1 h2 h3) (not_lt.mpr h4)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := finrank_le_card C
    rw [hk, Fintype.card_eq_zero] at this; omega
  obtain ⟨i₀⟩ := hne
  have hr2 : r = 2 := by
    let K := (coordGraph C r).connectedComponentMk i₀
    have h1 := two_mul_card_le hT (compSet_closed K)
    have h2 := Finset.card_pos.mpr (compSet_nonempty K)
    rw [hfull K] at h1 h2
    by_contra hne
    have h3 : 0 < localRank C r (compSet K) := Nat.pos_of_mul_pos_left h2 |> fun h => by
      rcases Nat.eq_zero_or_pos (localRank C r (compSet K)) with h0 | h0
      · rw [h0] at h2; simp at h2
      · exact h0
    nlinarith [show 3 ≤ r by omega]
  subst hr2
  have hK4 := fun K : Comp C 2 => k4_classification ht hC K (hfull K)
  have ht2 : t = 2 := (hK4 ((coordGraph C 2).connectedComponentMk i₀)).2.2.1
  have hcard : 6 * Fintype.card (Comp C 2) = Fintype.card ι := by
    rw [← sum_card_compSet C 2, Finset.sum_congr rfl (fun K _ => (hK4 K).1)]
    simp [mul_comm]
  have htot : totalRank C 2 = 3 * Fintype.card (Comp C 2) := by
    rw [totalRank, Finset.sum_congr rfl (fun K _ => (hK4 K).2.1)]
    simp [mul_comm]
  have hdim := dim_add_totalRank_le C 2
  refine ⟨rfl, ht2, ⟨_, hcard.symm⟩, by rw [hk] at hdim; omega, ?_⟩
  rintro ⟨a, rfl⟩
  have hkM : 1 + 3 * a * (2 - 1) ≤ (2 - 1) * totalRank C 2 := by
    have := dim_le_rank (le_refl 2) hT
    rw [hk] at this hdim
    omega
  obtain ⟨X, -, hX⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Comp C 2))) (n := a)
    (by rw [Finset.card_univ]; omega)
  have h1 : (compUnion X).card = 6 * a := by
    rw [card_compUnion, Finset.sum_congr rfl (fun K _ => (hK4 K).1)]; simp [hX, mul_comm]
  have h2 : 3 * a ≤ localRank C 2 (compUnion X) := by
    refine le_trans (le_of_eq ?_) (sum_rank_le X)
    rw [Finset.sum_congr rfl (fun K _ => (hK4 K).2.1)]; simp [hX, mul_comm]
  obtain ⟨T, -, t2, t3, -, t5⟩ := exists_basis_extend C 2 (compUnion X) (T₀ := ∅) (by simp)
    (by simp)
  obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (h2.trans t5.ge)
  have h3 := hns T' (fun h hh => (t2 (hT' hh)).1) (t3.mono (by exact_mod_cast hT')) hT'c
  have h4 : (cover T').card ≤ 6 * a := by
    rw [← h1]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h, hh, hi'⟩ := mem_cover.mp hi
    exact (t2 (hT' hh)).2 ((mem_supp _ _).mpr hi')
  omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
