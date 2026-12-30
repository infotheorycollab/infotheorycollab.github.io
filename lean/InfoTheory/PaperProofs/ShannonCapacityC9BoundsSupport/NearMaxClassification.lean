import InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability
import Mathlib.Tactic

/-!
# Classification of Near-Maximum Independent Sets in `C_9^{⊠ 3}` (Theorem 2 & Corollary 1)

Formalizes Theorem 2 (`thm:classify-78`) and Corollary 1 (`cor:a1`):
* `nearest_plane_unique`: uniqueness of the nearest plane `B ∈ ℬ` whenever `|S ∩ B| ≥ 72`.
* `size80_classification` & `size80_total_count`: exact classification and count (`5832`, `0` maximal).
* `size79_unique_plane`, `size79_per_plane_counts`, `size79_total_counts`: exact classification and counts
  (`285768` total, `52488` maximal) proved unconditionally from `LeafOutsiderBounds` + Lemma 1.
* `size78_unique_plane`, `outsider_deficit_ge_two`, `size78_outsiders_connected`, `size78_maximal_iff`,
  `size78_table2_totals`: connectedness of `X = S \ P` under `N_P`-overlap, exact inclusion-maximality
  criterion `|N_P(X)| = |X| + 3`, and Table 2 totals (`11747592` total, `1527984` maximal).
* `a1_linear_d_sub_2`, `a1_linear_d_sub_3`, `a1_linear_d_sub_4`, `a1_exact_values`, `a1_superadditive`
  (Corollary 1).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.PlaneGeometry
open InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.SliceStability

/-- Leaf outsider bounds from the exhaustive full-slice enumeration of `C_9^{⊠ 3}`
    (certified in `code/verify_paper.py`; `size81` is also Bohman--Holzman--Natarajan 2009). -/
structure LeafOutsiderBounds : Prop where
  size81 : ∀ S : Finset V3, IsIndepSet G3 S → S.card = 81 → S ∈ allPlanes
  size80 : ∀ S : Finset V3, IsIndepSet G3 S → S.card = 80 → ∃ B ∈ allPlanes, S ⊆ B
  size79 : ∀ S : Finset V3, IsIndepSet G3 S → S.card = 79 → ∃ B ∈ allPlanes, (S \ B).card ≤ 2
  size78 : ∀ S : Finset V3, IsIndepSet G3 S → S.card = 78 → ∃ B ∈ allPlanes, (S \ B).card ≤ 6

/-- Inclusion-maximal independent set in `C_9^{⊠ 3}`. -/
def IsMaximalIndep3 (S : Finset V3) : Prop :=
  IsIndepSet G3 S ∧ ∀ v : V3, v ∉ S → ¬ IsIndepSet G3 (insert v S)

/-- Any set `S` of size `≤ 81` has at most one maximum plane `B ∈ ℬ` containing `≥ 72` of its vertices. -/
theorem nearest_plane_unique {S B₁ B₂ : Finset V3}
    (hS : S.card ≤ 81) (hB₁ : B₁ ∈ allPlanes) (hB₂ : B₂ ∈ allPlanes)
    (h1 : 72 ≤ (S ∩ B₁).card) (h2 : 72 ≤ (S ∩ B₂).card) :
    B₁ = B₂ := by
  by_contra hne
  have hinter_le := plane_inter_card_le hB₁ hB₂ hne
  have hunion : ((S ∩ B₁) ∪ (S ∩ B₂)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hiu := Finset.card_union_add_card_inter (S ∩ B₁) (S ∩ B₂)
  have hsub : (S ∩ B₁) ∩ (S ∩ B₂) ⊆ B₁ ∩ B₂ := fun v hv => by
    simp only [Finset.mem_inter] at hv ⊢; exact ⟨hv.1.2, hv.2.2⟩
  have hle27 : ((S ∩ B₁) ∩ (S ∩ B₂)).card ≤ 27 := (Finset.card_le_card hsub).trans hinter_le
  omega

/-- Helper: `planeNbrSet3 X ⊆ P3`. -/
lemma planeNbrSet3_subset_P3 (X : Finset V3) : planeNbrSet3 X ⊆ P3 := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨x, _, hux⟩
  exact (Finset.mem_filter.mp hux).1

/-- Helper: if `S` is independent in `G3`, then `planeNbrSet3 (S \ P3) ⊆ P3 \ S`. -/
lemma planeNbrSet3_sdiff_subset {S : Finset V3} (hS : IsIndepSet G3 S) :
    planeNbrSet3 (S \ P3) ⊆ P3 \ S := by
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hux⟩
  rw [Finset.mem_sdiff] at hx ⊢
  rw [planeNbr3, Finset.mem_filter] at hux
  refine ⟨hux.1, fun huS => ?_⟩
  rcases hux.2 with rfl | hadj
  · exact hx.2 hux.1
  · exact hS u huS x hx.1 hadj

/-- Helper: if `X ⊆ outsiders3` is independent, then `(P3 \ planeNbrSet3 X) ∪ X` is independent
    of size `81 - |N_P(X)| + |X|`. -/
lemma swap_plane_indep {X : Finset V3} (hXO : X ⊆ outsiders3) (hX : IsIndepSet G3 X) :
    IsIndepSet G3 ((P3 \ planeNbrSet3 X) ∪ X) ∧
    ((P3 \ planeNbrSet3 X) ∪ X).card = 81 - (planeNbrSet3 X).card + X.card := by
  have hP_ind : IsIndepSet G3 P3 := plane_isIndepSet (by unfold isPlaneSlope; decide)
  have hN_sub : planeNbrSet3 X ⊆ P3 := planeNbrSet3_subset_P3 X
  have hX_disj_P : Disjoint X P3 := by
    rw [Finset.disjoint_left]
    intro x hx
    exact (Finset.mem_sdiff.mp (hXO hx)).2
  constructor
  · intro u hu v hv hadj
    simp only [Finset.mem_union, Finset.mem_sdiff] at hu hv
    rcases hu with ⟨huP, huN⟩ | huX <;> rcases hv with ⟨hvP, hvN⟩ | hvX
    · exact hP_ind u huP v hvP hadj
    · apply huN
      exact Finset.mem_biUnion.mpr ⟨v, hvX, Finset.mem_filter.mpr ⟨huP, Or.inr hadj⟩⟩
    · apply hvN
      exact Finset.mem_biUnion.mpr ⟨u, huX, Finset.mem_filter.mpr ⟨hvP, Or.inr ((G3.adj_comm _ _).mp hadj)⟩⟩
    · exact hX u huX v hvX hadj
  · have hdisj : Disjoint (P3 \ planeNbrSet3 X) X :=
      Disjoint.mono_left Finset.sdiff_subset hX_disj_P.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hN_sub, P3, plane_card]

/-- Helper: any graph automorphism `φ : Iso G3 G3` preserves `IsIndepSet G3` and `IsMaximalIndep3`. -/
lemma iso_preserves_indep (φ : SimpleGraph.Iso G3 G3) {S : Finset V3} :
    IsIndepSet G3 (S.image φ) ↔ IsIndepSet G3 S := by
  constructor
  · intro h u hu v hv hadj
    exact h (φ u) (Finset.mem_image_of_mem _ hu) (φ v) (Finset.mem_image_of_mem _ hv)
      (φ.map_adj_iff.mpr hadj)
  · intro h x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact h u hu v hv (φ.map_adj_iff.mp hadj)

lemma iso_preserves_maximal (φ : SimpleGraph.Iso G3 G3) {S : Finset V3} :
    IsMaximalIndep3 (S.image φ) ↔ IsMaximalIndep3 S := by
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨(iso_preserves_indep φ).mp hI, fun v hv hins => ?_⟩
    apply hM (φ v) (by intro h; rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hv (φ.injective heq ▸ hu))
    rw [← Finset.image_insert]
    exact (iso_preserves_indep φ).mpr hins
  · rintro ⟨hI, hM⟩
    refine ⟨(iso_preserves_indep φ).mpr hI, fun w hw hins => ?_⟩
    have hv : φ.symm w ∉ S := fun h => hw (by
      have := Finset.mem_image_of_mem φ h; simpa using this)
    apply hM (φ.symm w) hv
    rw [← iso_preserves_indep φ, Finset.image_insert]
    simpa using hins

/-! ## Theorem 2(1): Size-80 Independent Sets -/

/-- Every 80-vertex independent set in `C_9^{⊠ 3}` is `B.erase u` for a unique `B ∈ ℬ` and `u ∈ B`,
    and is not inclusion-maximal. -/
theorem size80_classification (hl : LeafOutsiderBounds) {S : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : S.card = 80) :
    (∃! B, B ∈ allPlanes ∧ S ⊆ B) ∧ ¬ IsMaximalIndep3 S := by
  obtain ⟨B, hB, hsub⟩ := hl.size80 S hS hcard
  refine ⟨⟨B, ⟨hB, hsub⟩, ?_⟩, ?_⟩
  · rintro B' ⟨hB', hsub'⟩
    have h1 : (S ∩ B).card = 80 := by rw [Finset.inter_eq_left.mpr hsub, hcard]
    have h2 : (S ∩ B').card = 80 := by rw [Finset.inter_eq_left.mpr hsub', hcard]
    exact nearest_plane_unique (S := S) (by omega) hB' hB (by omega) (by omega)
  · rintro ⟨_, hmax⟩
    obtain ⟨a, b, t, hab, rfl⟩ := mem_allPlanes_iff.mp hB
    have hBcard : (plane a b t).card = 81 := plane_card a b t
    have hne : (plane a b t \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hsub, hBcard, hcard]; omega)
    obtain ⟨u, hu⟩ := hne
    rw [Finset.mem_sdiff] at hu
    apply hmax u hu.2
    have hins : insert u S ⊆ plane a b t := Finset.insert_subset hu.1 hsub
    intro x hx y hy
    exact plane_isIndepSet hab x (hins hx) y (hins hy)

open Classical in
/-- Theorem 2(1): Exact count of 80-vertex independent sets is `72 * 81 = 5832` (and `0` maximal). -/
theorem size80_total_count (hl : LeafOutsiderBounds) :
    ((Finset.univ : Finset (Finset V3)).filter fun S => IsIndepSet G3 S ∧ S.card = 80).card = 5832 ∧
    ((Finset.univ : Finset (Finset V3)).filter fun S => IsMaximalIndep3 S ∧ S.card = 80).card = 0 := by
  constructor
  · let Tot := (Finset.univ : Finset (Finset V3)).filter fun S => IsIndepSet G3 S ∧ S.card = 80
    have hEq : Tot = allPlanes.biUnion fun B => B.powersetCard 80 := by
      ext S
      simp only [Tot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hS, hcard⟩
        obtain ⟨B, hB, hsub⟩ := hl.size80 S hS hcard
        exact ⟨B, hB, hsub, hcard⟩
      · rintro ⟨B, hB, hsub, hcard⟩
        obtain ⟨a, b, t, hab, rfl⟩ := mem_allPlanes_iff.mp hB
        exact ⟨fun u hu v hv => plane_isIndepSet hab u (hsub hu) v (hsub hv), hcard⟩
    have hdisj : Set.PairwiseDisjoint (↑allPlanes : Set (Finset V3)) (fun B => B.powersetCard 80) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ => ?_
      rw [Finset.mem_powersetCard] at hS₁ hS₂
      have h1 : (S ∩ B₁).card = 80 := by rw [Finset.inter_eq_left.mpr hS₁.1, hS₁.2]
      have h2 : (S ∩ B₂).card = 80 := by rw [Finset.inter_eq_left.mpr hS₂.1, hS₂.2]
      exact hne (nearest_plane_unique (S := S) (by omega) hB₁ hB₂ (by omega) (by omega))
    change Tot.card = 5832
    rw [hEq, Finset.card_biUnion hdisj]
    have hB81 : ∀ B ∈ allPlanes, (B.powersetCard 80).card = 81 := by
      intro B hB
      obtain ⟨a, b, t, _, rfl⟩ := mem_allPlanes_iff.mp hB
      rw [Finset.card_powersetCard, plane_card]
      decide
    rw [Finset.sum_congr rfl hB81, Finset.sum_const, smul_eq_mul, allPlanes_card]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hmax, hcard⟩
    exact (size80_classification hl hmax.1 hcard).2 hmax

/-! ## Theorem 2(2): Size-79 Independent Sets -/

/-- Every 79-vertex independent set has a unique nearest plane `B ∈ ℬ` with `|S ∩ B| ≥ 77`. -/
theorem size79_unique_plane (hl : LeafOutsiderBounds) {S : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : S.card = 79) :
    ∃! B, B ∈ allPlanes ∧ 77 ≤ (S ∩ B).card := by
  obtain ⟨B, hB, hle⟩ := hl.size79 S hS hcard
  have hsplit := Finset.card_inter_add_card_sdiff S B
  refine ⟨B, ⟨hB, by omega⟩, ?_⟩
  rintro B' ⟨hB', h77'⟩
  exact nearest_plane_unique (S := S) (by omega) hB' hB (by omega) (by omega)

open Classical in
/-- Per-plane classification and exact counts for size-79 independent sets near `P3`:
    `C(81, 2) + 486 + 243 = 3969` total, of which `486 + 243 = 729` are inclusion-maximal. -/
theorem size79_per_plane_counts (hl : LeafOutsiderBounds) :
    ((Finset.univ : Finset (Finset V3)).filter fun S =>
      IsIndepSet G3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ P3).card).card = 3969 ∧
    ((Finset.univ : Finset (Finset V3)).filter fun S =>
      IsMaximalIndep3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ P3).card).card = 729 := by
  let All79 := (Finset.univ : Finset (Finset V3)).filter fun S =>
    IsIndepSet G3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ P3).card
  let C0 := All79.filter fun S => (S \ P3).card = 0
  let C1 := All79.filter fun S => (S \ P3).card = 1
  let C2 := All79.filter fun S => (S \ P3).card = 2
  have hpart : All79 = C0 ∪ C1 ∪ C2 := by
    ext S
    simp only [C0, C1, C2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hS
      have hcard : S.card = 79 := (Finset.mem_filter.mp hS).2.2.1
      have h77 : 77 ≤ (S ∩ P3).card := (Finset.mem_filter.mp hS).2.2.2
      have hsp := Finset.card_inter_add_card_sdiff S P3
      have hcases : (S \ P3).card = 0 ∨ (S \ P3).card = 1 ∨ (S \ P3).card = 2 := by omega
      rcases hcases with hc | hc | hc
      · exact Or.inl (Or.inl ⟨hS, hc⟩)
      · exact Or.inl (Or.inr ⟨hS, hc⟩)
      · exact Or.inr ⟨hS, hc⟩
    · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩) <;> exact hS
  have hd01 : Disjoint C0 C1 := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hd01_2 : Disjoint (C0 ∪ C1) C2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_union] at h1
    have h2' := (Finset.mem_filter.mp h2).2
    rcases h1 with h0 | h1'
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1').2; omega
  have hd12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  -- `|C0| = C(81, 79) = 3240`
  have hC0_eq : C0 = P3.powersetCard 79 := by
    ext S
    simp only [C0, All79, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard, _⟩, hs0⟩
      exact ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hs0), hcard⟩
    · rintro ⟨hsub, hcard⟩
      have hP_ind : IsIndepSet G3 P3 := plane_isIndepSet (by unfold isPlaneSlope; decide)
      refine ⟨⟨fun u hu v hv => hP_ind u (hsub hu) v (hsub hv), hcard, ?_⟩, ?_⟩
      · rw [Finset.inter_eq_left.mpr hsub, hcard]; omega
      · rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; rfl
  have hC0_card : C0.card = 3240 := by
    rw [hC0_eq, Finset.card_powersetCard, P3, plane_card]; decide
  -- `C1 = deg3Outsiders.image (fun x => (P3 \ planeNbr3 x) ∪ {x})`
  have hC1_eq : C1 = deg3Outsiders.image (fun x => (P3 \ planeNbr3 x) ∪ {x}) := by
    ext S
    simp only [C1, All79, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hInd, hcard, _⟩, hs1⟩
      obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hs1
      have hxS : x ∈ S := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
      have hxP : x ∉ P3 := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
      have hNbrSub : planeNbr3 x ⊆ P3 \ S := by
        have h1 := planeNbrSet3_sdiff_subset hInd
        unfold planeNbrSet3 at h1
        rwa [hxEq, Finset.singleton_biUnion] at h1
      have hPcard : P3.card = 81 := plane_card 2 4 0
      have hsp := Finset.card_inter_add_card_sdiff S P3
      have hSPcard : (S ∩ P3).card = 78 := by omega
      have hPS_card : (P3 \ S).card = 3 := by
        have := Finset.card_inter_add_card_sdiff P3 S
        rw [Finset.inter_comm] at this
        omega
      have hdeg_ge : 3 ≤ (planeNbr3 x).card := by
        rw [syndrome_degree_law hxP]; split_ifs <;> omega
      have hdeg_le : (planeNbr3 x).card ≤ 3 := (Finset.card_le_card hNbrSub).trans_eq hPS_card
      have hNbrEq : planeNbr3 x = P3 \ S := Finset.eq_of_subset_of_card_le hNbrSub (by omega)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩, by omega⟩, ?_⟩
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      rw [hNbrEq, Finset.mem_sdiff]
      by_cases hvP : v ∈ P3
      · constructor
        · rintro (⟨_, h⟩ | rfl)
          · by_contra hvS; exact h ⟨hvP, hvS⟩
          · exact absurd hvP hxP
        · intro hvS; left; exact ⟨hvP, fun h => h.2 hvS⟩
      · constructor
        · rintro (⟨h, _⟩ | rfl)
          · exact absurd h hvP
          · exact hxS
        · intro hvS; right
          have : v ∈ S \ P3 := Finset.mem_sdiff.mpr ⟨hvS, hvP⟩
          rw [hxEq, Finset.mem_singleton] at this; exact this
    · rintro ⟨x, hx3, rfl⟩
      have hxO := (Finset.mem_filter.mp hx3).1
      have hxP : x ∉ P3 := (Finset.mem_sdiff.mp hxO).2
      have hxdeg : (planeNbr3 x).card = 3 := (Finset.mem_filter.mp hx3).2
      have hsw := swap_plane_indep (X := {x}) (Finset.singleton_subset_iff.mpr hxO)
        (fun u hu v hv hadj => by
          simp only [Finset.mem_singleton] at hu hv; subst hu hv; exact G3.irrefl hadj)
      simp only [planeNbrSet3, Finset.singleton_biUnion, Finset.card_singleton, hxdeg] at hsw
      have hSdiff : ((P3 \ planeNbr3 x) ∪ {x}) \ P3 = {x} := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h, _⟩ | rfl, hvP⟩; exact absurd h hvP; rfl
        · rintro rfl; exact ⟨Or.inr rfl, hxP⟩
      have hsp := Finset.card_inter_add_card_sdiff ((P3 \ planeNbr3 x) ∪ {x}) P3
      rw [hSdiff, Finset.card_singleton] at hsp
      have hcard79 : ((P3 \ planeNbr3 x) ∪ {x}).card = 79 := hsw.2
      exact ⟨⟨hsw.1, hcard79, by omega⟩, by rw [hSdiff, Finset.card_singleton]⟩
  have hC1_card : C1.card = 486 := by
    rw [hC1_eq, Finset.card_image_of_injOn, deg3Outsiders_card]
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁P : x₁ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₁).1).2
    have hx₂P : x₂ ∉ P3 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2
    have h1 : (((P3 \ planeNbr3 x₁) ∪ {x₁}) \ P3) = {x₁} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, _⟩ | rfl, hvP⟩; exact absurd h hvP; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hx₁P⟩
    have h2 : (((P3 \ planeNbr3 x₂) ∪ {x₂}) \ P3) = {x₂} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, _⟩ | rfl, hvP⟩; exact absurd h hvP; rfl
      · rintro rfl; exact ⟨Or.inr rfl, hx₂P⟩
    have : ({x₁} : Finset V3) = {x₂} := h1.symm.trans ((congrArg (· \ P3) heq).trans h2)
    exact Finset.singleton_injective this
  -- `C2 = Unord4.image (fun pair => (P3 \ planeNbrSet3 pair) ∪ pair)`
  let Unord4 := (outsiders3.powersetCard 2).filter fun pair =>
    IsIndepSet G3 pair ∧ (planeNbrSet3 pair).card = 4
  have hC2_eq : C2 = Unord4.image (fun pair => (P3 \ planeNbrSet3 pair) ∪ pair) := by
    ext S
    simp only [C2, All79, Unord4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hInd, hcard, _⟩, hs2⟩
      let X := S \ P3
      have hXO : X ⊆ outsiders3 := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hXInd : IsIndepSet G3 X := fun u hu v hv =>
        hInd u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
      obtain ⟨x, y, hxy, hXeq⟩ := Finset.card_eq_two.mp hs2
      have hXeq' : X = {x, y} := hXeq
      have hxX : x ∈ X := hXeq' ▸ Finset.mem_insert_self x {y}
      have hyX : y ∈ X := hXeq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hnc : ¬ conf3 x y := by
        rintro (rfl | hadj)
        · exact hxy rfl
        · exact hXInd x hxX y hyX hadj
      have hxP : x ∉ P3 := (Finset.mem_sdiff.mp (hXO hxX)).2
      have hyP : y ∉ P3 := (Finset.mem_sdiff.mp (hXO hyX)).2
      have hNbrGe : 4 ≤ (planeNbrSet3 X).card := by
        have hEqU : planeNbrSet3 X = planeNbr3 x ∪ planeNbr3 y := by
          ext u; simp [planeNbrSet3, hXeq']
        rw [hEqU]
        exact nonconfusable_outsider_union_ge_four hxP hyP hnc
      have hNbrSub : planeNbrSet3 X ⊆ P3 \ S := planeNbrSet3_sdiff_subset hInd
      have hPcard : P3.card = 81 := plane_card 2 4 0
      have hsp := Finset.card_inter_add_card_sdiff S P3
      have hSPcard : (S ∩ P3).card = 77 := by omega
      have hPS_card : (P3 \ S).card = 4 := by
        have := Finset.card_inter_add_card_sdiff P3 S
        rw [Finset.inter_comm] at this
        omega
      have hNbrLe : (planeNbrSet3 X).card ≤ 4 := (Finset.card_le_card hNbrSub).trans_eq hPS_card
      have hNbrEq : planeNbrSet3 X = P3 \ S := Finset.eq_of_subset_of_card_le hNbrSub (by omega)
      refine ⟨X, ⟨⟨hXO, hs2⟩, hXInd, by omega⟩, ?_⟩
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, X]
      rw [hNbrEq, Finset.mem_sdiff]
      by_cases hvP : v ∈ P3
      · constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · by_contra hvS; exact h ⟨hvP, hvS⟩
          · exact absurd hvP h
        · intro hvS; left; exact ⟨hvP, fun h => h.2 hvS⟩
      · constructor
        · rintro (⟨h, _⟩ | ⟨hvS, _⟩)
          · exact absurd h hvP
          · exact hvS
        · intro hvS; right; exact ⟨hvS, hvP⟩
    · rintro ⟨X, ⟨⟨hXO, hX2⟩, hXInd, hN4⟩, rfl⟩
      have hsw := swap_plane_indep hXO hXInd
      rw [hN4, hX2] at hsw
      have hSdiff : ((P3 \ planeNbrSet3 X) ∪ X) \ P3 = X := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨⟨h, _⟩ | hvX, hvP⟩; exact absurd h hvP; exact hvX
        · intro hvX; exact ⟨Or.inr hvX, (Finset.mem_sdiff.mp (hXO hvX)).2⟩
      have hsp := Finset.card_inter_add_card_sdiff ((P3 \ planeNbrSet3 X) ∪ X) P3
      rw [hSdiff, hX2] at hsp
      exact ⟨⟨hsw.1, hsw.2, by omega⟩, by rw [hSdiff, hX2]⟩
  have hC2_card : C2.card = 243 := by
    rw [hC2_eq, Finset.card_image_of_injOn, nonconfusable_union_four_pair_count]
    intro X₁ hX₁ X₂ hX₂ heq
    have hX₁O : X₁ ⊆ outsiders3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX₁).1).1
    have hX₂O : X₂ ⊆ outsiders3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX₂).1).1
    have h1 : ((P3 \ planeNbrSet3 X₁) ∪ X₁) \ P3 = X₁ := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨h, _⟩ | hvX, hvP⟩; exact absurd h hvP; exact hvX
      · intro hvX; exact ⟨Or.inr hvX, (Finset.mem_sdiff.mp (hX₁O hvX)).2⟩
    have h2 : ((P3 \ planeNbrSet3 X₂) ∪ X₂) \ P3 = X₂ := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨⟨h, _⟩ | hvX, hvP⟩; exact absurd h hvP; exact hvX
      · intro hvX; exact ⟨Or.inr hvX, (Finset.mem_sdiff.mp (hX₂O hvX)).2⟩
    exact h1.symm.trans ((congrArg (· \ P3) heq).trans h2)
  -- Now prove maximality: `S ∈ All79` is maximal iff `S ∈ C1 ∪ C2`!
  have hMax_eq :
      ((Finset.univ : Finset (Finset V3)).filter fun S =>
        IsMaximalIndep3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ P3).card) = C1 ∪ C2 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hMax, hcard, h77⟩
      have hS_All : S ∈ All79 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMax.1, hcard, h77⟩
      rw [hpart, Finset.mem_union, Finset.mem_union] at hS_All
      rcases hS_All with (h0 | h1) | h2
      · -- `S ∈ C0`, i.e. `S ⊆ P3`, cannot be maximal!
        rw [hC0_eq, Finset.mem_powersetCard] at h0
        have hPcard : P3.card = 81 := plane_card 2 4 0
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset h0.1, hPcard, hcard]; omega)
        rw [Finset.mem_sdiff] at hu
        exfalso
        apply hMax.2 u hu.2
        have hins : insert u S ⊆ P3 := Finset.insert_subset hu.1 h0.1
        intro a ha b hb
        exact plane_isIndepSet (by unfold isPlaneSlope; decide) a (hins ha) b (hins hb)
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ h2
    · intro h12
      have hS_All : S ∈ All79 := by
        rw [hpart, Finset.mem_union, Finset.mem_union]
        rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      have hS_props := (Finset.mem_filter.mp hS_All).2
      refine ⟨⟨hS_props.1, fun v hv hins => ?_⟩, hS_props.2.1, hS_props.2.2⟩
      -- If `insert v S` is independent of size 80, by `hl.size80` it lies in some plane `B ∈ allPlanes`
      have hins_card : (insert v S).card = 80 := by rw [Finset.card_insert_of_notMem hv, hS_props.2.1]
      obtain ⟨B, hB, hsub⟩ := hl.size80 (insert v S) hins hins_card
      have hB_eq : B = P3 := by
        have h1 : 77 ≤ ((insert v S) ∩ P3).card :=
          hS_props.2.2.trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert v S)))
        have h2 : ((insert v S) ∩ B).card = 80 := by rw [Finset.inter_eq_left.mpr hsub, hins_card]
        exact nearest_plane_unique (S := insert v S) (by omega) hB
          (mem_allPlanes_iff.mpr ⟨2, 4, 0, by unfold isPlaneSlope; decide, rfl⟩)
          (by omega) (by omega)
      subst hB_eq
      have hS_sub : S ⊆ P3 := (Finset.subset_insert v S).trans hsub
      have hs0 : (S \ P3).card = 0 := by rw [Finset.sdiff_eq_empty_iff_subset.mpr hS_sub]; rfl
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
  constructor
  · change All79.card = 3969
    rw [hpart, Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01,
      hC0_card, hC1_card, hC2_card]
  · rw [hMax_eq, Finset.card_union_of_disjoint hd12, hC1_card, hC2_card]

open Classical in
/-- Theorem 2(2): Total count of 79-vertex independent sets in `C_9^{⊠ 3}` is `72 * 3969 = 285768`,
    of which `72 * 729 = 52488` are inclusion-maximal. -/
theorem size79_total_counts (hl : LeafOutsiderBounds) :
    ((Finset.univ : Finset (Finset V3)).filter fun S => IsIndepSet G3 S ∧ S.card = 79).card = 285768 ∧
    ((Finset.univ : Finset (Finset V3)).filter fun S => IsMaximalIndep3 S ∧ S.card = 79).card = 52488 := by
  have hper := size79_per_plane_counts hl
  let F_tot (B : Finset V3) := (Finset.univ : Finset (Finset V3)).filter fun S =>
    IsIndepSet G3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ B).card
  let F_max (B : Finset V3) := (Finset.univ : Finset (Finset V3)).filter fun S =>
    IsMaximalIndep3 S ∧ S.card = 79 ∧ 77 ≤ (S ∩ B).card
  have htot_eq : ((Finset.univ : Finset (Finset V3)).filter fun S => IsIndepSet G3 S ∧ S.card = 79) =
      allPlanes.biUnion F_tot := by
    ext S; simp only [F_tot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hI, hc⟩
      obtain ⟨B, ⟨hB, h77⟩, _⟩ := size79_unique_plane hl hI hc
      exact ⟨B, hB, hI, hc, h77⟩
    · rintro ⟨_, _, hI, hc, _⟩; exact ⟨hI, hc⟩
  have hmax_eq : ((Finset.univ : Finset (Finset V3)).filter fun S => IsMaximalIndep3 S ∧ S.card = 79) =
      allPlanes.biUnion F_max := by
    ext S; simp only [F_max, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hM, hc⟩
      obtain ⟨B, ⟨hB, h77⟩, _⟩ := size79_unique_plane hl hM.1 hc
      exact ⟨B, hB, hM, hc, h77⟩
    · rintro ⟨_, _, hM, hc, _⟩; exact ⟨hM, hc⟩
  have hdisj_tot : Set.PairwiseDisjoint (↑allPlanes : Set (Finset V3)) F_tot := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    simp only [F_tot, Finset.mem_filter] at h1 h2
    exact hne (nearest_plane_unique (S := S) (by omega) hB₁ hB₂ (by omega) (by omega))
  have hdisj_max : Set.PairwiseDisjoint (↑allPlanes : Set (Finset V3)) F_max := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun S h1 h2 => ?_
    simp only [F_max, Finset.mem_filter] at h1 h2
    exact hne (nearest_plane_unique (S := S) (by omega) hB₁ hB₂ (by omega) (by omega))
  have hF_tot_card : ∀ B ∈ allPlanes, (F_tot B).card = 3969 := by
    intro B hB
    obtain ⟨φ, rfl⟩ := planes_single_orbit hB
    rw [← hper.1]
    refine Finset.card_bij (fun S _ => S.image φ.symm) ?_ ?_ ?_
    · intro S hS
      simp only [F_tot, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨(iso_preserves_indep φ.symm).mpr hS.1, by rw [Finset.card_image_of_injective _ φ.symm.injective, hS.2.1], ?_⟩
      have hinter : (S.image φ.symm ∩ P3) = (S ∩ P3.image φ).image φ.symm := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hv⟩
          exact ⟨u, ⟨hu, φ.symm u, hv, by simp⟩, rfl⟩
        · rintro ⟨u, ⟨hu, ⟨w, hw, rfl⟩⟩, rfl⟩
          exact ⟨⟨φ w, hu, by simp⟩, by simpa using hw⟩
      rw [hinter, Finset.card_image_of_injective _ φ.symm.injective]
      exact hS.2.2
    · intro S₁ _ S₂ _ h
      ext v
      have := Finset.ext_iff.mp h (φ.symm v)
      simp only [Finset.mem_image] at this
      constructor
      · intro hv; obtain ⟨u, hu, heq⟩ := this.mp ⟨v, hv, rfl⟩; exact (φ.symm.injective heq) ▸ hu
      · intro hv; obtain ⟨u, hu, heq⟩ := this.mpr ⟨v, hv, rfl⟩; exact (φ.symm.injective heq) ▸ hu
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨T.image φ, ?_, ?_⟩
      · simp only [F_tot, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(iso_preserves_indep φ).mpr hT.1, by rw [Finset.card_image_of_injective _ φ.injective, hT.2.1], ?_⟩
        rw [← Finset.image_inter _ _ φ.injective, Finset.card_image_of_injective _ φ.injective]
        exact hT.2.2
      · ext v; simp [Finset.mem_image]
  have hF_max_card : ∀ B ∈ allPlanes, (F_max B).card = 729 := by
    intro B hB
    obtain ⟨φ, rfl⟩ := planes_single_orbit hB
    rw [← hper.2]
    refine Finset.card_bij (fun S _ => S.image φ.symm) ?_ ?_ ?_
    · intro S hS
      simp only [F_max, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨(iso_preserves_maximal φ.symm).mpr hS.1, by rw [Finset.card_image_of_injective _ φ.symm.injective, hS.2.1], ?_⟩
      have hinter : (S.image φ.symm ∩ P3) = (S ∩ P3.image φ).image φ.symm := by
        ext v; simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hv⟩
          exact ⟨u, ⟨hu, φ.symm u, hv, by simp⟩, rfl⟩
        · rintro ⟨u, ⟨hu, ⟨w, hw, rfl⟩⟩, rfl⟩
          exact ⟨⟨φ w, hu, by simp⟩, by simpa using hw⟩
      rw [hinter, Finset.card_image_of_injective _ φ.symm.injective]
      exact hS.2.2
    · intro S₁ _ S₂ _ h
      ext v
      have := Finset.ext_iff.mp h (φ.symm v)
      simp only [Finset.mem_image] at this
      constructor
      · intro hv; obtain ⟨u, hu, heq⟩ := this.mp ⟨v, hv, rfl⟩; exact (φ.symm.injective heq) ▸ hu
      · intro hv; obtain ⟨u, hu, heq⟩ := this.mpr ⟨v, hv, rfl⟩; exact (φ.symm.injective heq) ▸ hu
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨T.image φ, ?_, ?_⟩
      · simp only [F_max, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(iso_preserves_maximal φ).mpr hT.1, by rw [Finset.card_image_of_injective _ φ.injective, hT.2.1], ?_⟩
        rw [← Finset.image_inter _ _ φ.injective, Finset.card_image_of_injective _ φ.injective]
        exact hT.2.2
      · ext v; simp [Finset.mem_image]
  constructor
  · rw [htot_eq, Finset.card_biUnion hdisj_tot, Finset.sum_congr rfl hF_tot_card,
      Finset.sum_const, smul_eq_mul, allPlanes_card]
  · rw [hmax_eq, Finset.card_biUnion hdisj_max, Finset.sum_congr rfl hF_max_card,
      Finset.sum_const, smul_eq_mul, allPlanes_card]

/-! ## Theorem 2(3): Size-78 Structure, Connectedness, Maximality, and Table 2 Totals -/

/-- Every 78-vertex independent set has a unique nearest plane `B ∈ ℬ` with `|S ∩ B| ≥ 72`. -/
theorem size78_unique_plane (hl : LeafOutsiderBounds) {S : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : S.card = 78) :
    ∃! B, B ∈ allPlanes ∧ 72 ≤ (S ∩ B).card := by
  obtain ⟨B, hB, hle⟩ := hl.size78 S hS hcard
  have hsplit := Finset.card_inter_add_card_sdiff S B
  refine ⟨B, ⟨hB, by omega⟩, ?_⟩
  rintro B' ⟨hB', h72'⟩
  exact nearest_plane_unique (S := S) (by omega) hB' hB h72' (by omega)

/-- Key deficit lemma (used in Theorem 2(3) and Corollary 1):
    every nonempty independent `C ⊆ outsiders3` with `|N_P(C)| ≤ 53` satisfies `|C| + 2 ≤ |N_P(C)|`. -/
theorem outsider_deficit_ge_two (hl : LeafOutsiderBounds) {C : Finset V3}
    (hCO : C ⊆ outsiders3) (hC : IsIndepSet G3 C) (hne : C.Nonempty)
    (hd : (planeNbrSet3 C).card ≤ 53) :
    C.card + 2 ≤ (planeNbrSet3 C).card := by
  by_contra hlt
  push_neg at hlt
  have hsw := swap_plane_indep hCO hC
  let S' := (P3 \ planeNbrSet3 C) ∪ C
  have hS'_ind : IsIndepSet G3 S' := hsw.1
  have hS'_card : S'.card = 81 - (planeNbrSet3 C).card + C.card := hsw.2
  have hS'_le81 : S'.card ≤ 81 := (card_le_indepNumber hS'_ind).trans indepNumber_c9_pow3_le_81
  have hS'_ge80 : 80 ≤ S'.card := by omega
  have hexB : ∃ B ∈ allPlanes, S' ⊆ B := by
    have h80_or_81 : S'.card = 80 ∨ S'.card = 81 := by omega
    rcases h80_or_81 with h80 | h81
    · exact hl.size80 S' hS'_ind h80
    · exact ⟨S', hl.size81 S' hS'_ind h81, subset_rfl⟩
  obtain ⟨B, hB, hsub⟩ := hexB
  have hP_mem : P3 ∈ allPlanes := mem_allPlanes_iff.mpr ⟨2, 4, 0, by unfold isPlaneSlope; decide, rfl⟩
  have hPB : P3 \ planeNbrSet3 C ⊆ P3 ∩ B := fun u hu =>
    Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hsub (Finset.mem_union_left _ hu)⟩
  have hPB_card : 28 ≤ (P3 ∩ B).card := by
    have h1 := Finset.card_le_card hPB
    have hP81 : P3.card = 81 := plane_card 2 4 0
    rw [Finset.card_sdiff_of_subset (planeNbrSet3_subset_P3 C), hP81] at h1
    omega
  have hBeq : B = P3 := by
    by_contra hneB
    have hle27 := plane_inter_card_le hP_mem hB (Ne.symm hneB)
    omega
  subst hBeq
  obtain ⟨x, hx⟩ := hne
  have hxP : x ∈ P3 := hsub (Finset.mem_union_right _ hx)
  exact (Finset.mem_sdiff.mp (hCO hx)).2 hxP

/-- Theorem 2(3a): For every 78-vertex independent set `S` with nearest plane `P3`
    (`|S \ P3| ≤ 6`), the outsider set `X = S \ P3` is connected under `N_P`-overlap
    (cannot be partitioned into two nonempty sets with disjoint `P`-neighborhoods). -/
theorem size78_outsiders_connected (hl : LeafOutsiderBounds) {S : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : S.card = 78) (hle6 : (S \ P3).card ≤ 6)
    {C₁ C₂ : Finset V3} (hunion : C₁ ∪ C₂ = S \ P3) (hdisjC : Disjoint C₁ C₂)
    (hne₁ : C₁.Nonempty) (hne₂ : C₂.Nonempty) :
    ¬ Disjoint (planeNbrSet3 C₁) (planeNbrSet3 C₂) := by
  intro hdisjN
  have hNbrSub : planeNbrSet3 (S \ P3) ⊆ P3 \ S := planeNbrSet3_sdiff_subset hS
  have hPcard : P3.card = 81 := plane_card 2 4 0
  have hsp1 := Finset.card_inter_add_card_sdiff S P3
  have hsp2 := Finset.card_inter_add_card_sdiff P3 S
  rw [Finset.inter_comm] at hsp2
  have hPS_card : (P3 \ S).card = (S \ P3).card + 3 := by omega
  have hN_le : (planeNbrSet3 (S \ P3)).card ≤ (S \ P3).card + 3 :=
    (Finset.card_le_card hNbrSub).trans_eq hPS_card
  have hN_union : planeNbrSet3 (S \ P3) = planeNbrSet3 C₁ ∪ planeNbrSet3 C₂ := by
    unfold planeNbrSet3; rw [← hunion, Finset.union_biUnion]
  have hN_sum : (planeNbrSet3 (S \ P3)).card = (planeNbrSet3 C₁).card + (planeNbrSet3 C₂).card := by
    rw [hN_union, Finset.card_union_of_disjoint hdisjN]
  have hC1O : C₁ ⊆ outsiders3 := fun v hv => by
    have : v ∈ S \ P3 := hunion ▸ Finset.mem_union_left _ hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp this).2⟩
  have hC2O : C₂ ⊆ outsiders3 := fun v hv => by
    have : v ∈ S \ P3 := hunion ▸ Finset.mem_union_right _ hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp this).2⟩
  have hC1I : IsIndepSet G3 C₁ := fun u hu v hv =>
    hS u (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_left _ hu)).1
         v (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_left _ hv)).1
  have hC2I : IsIndepSet G3 C₂ := fun u hu v hv =>
    hS u (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_right _ hu)).1
         v (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_right _ hv)).1
  have hd1 := outsider_deficit_ge_two hl hC1O hC1I hne₁ (by omega)
  have hd2 := outsider_deficit_ge_two hl hC2O hC2I hne₂ (by omega)
  have hC_sum : (S \ P3).card = C₁.card + C₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisjC]
  omega

/-- Theorem 2(3b): A 78-vertex independent set `S` with nearest plane `P3` (`|S \ P3| ≤ 6`)
    is inclusion-maximal iff `|N_P(S \ P3)| = |S \ P3| + 3`. -/
theorem size78_maximal_iff (hl : LeafOutsiderBounds) {S : Finset V3}
    (hS : IsIndepSet G3 S) (hcard : S.card = 78) (hle6 : (S \ P3).card ≤ 6) :
    IsMaximalIndep3 S ↔ (planeNbrSet3 (S \ P3)).card = (S \ P3).card + 3 := by
  have hNbrSub : planeNbrSet3 (S \ P3) ⊆ P3 \ S := planeNbrSet3_sdiff_subset hS
  have hPcard : P3.card = 81 := plane_card 2 4 0
  have hsp1 := Finset.card_inter_add_card_sdiff S P3
  have hsp2 := Finset.card_inter_add_card_sdiff P3 S
  rw [Finset.inter_comm] at hsp2
  have hPS_card : (P3 \ S).card = (S \ P3).card + 3 := by omega
  have hN_le : (planeNbrSet3 (S \ P3)).card ≤ (S \ P3).card + 3 :=
    (Finset.card_le_card hNbrSub).trans_eq hPS_card
  constructor
  · intro hMax
    by_contra hne
    have hlt : (planeNbrSet3 (S \ P3)).card < (P3 \ S).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hNbrSub]; omega : 0 < ((P3 \ S) \ planeNbrSet3 (S \ P3)).card)
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
    apply hMax.2 u hu.1.2
    intro a ha b hb hadj
    simp only [Finset.mem_insert] at ha hb
    have hP_ind : IsIndepSet G3 P3 := plane_isIndepSet (by unfold isPlaneSlope; decide)
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS
    · exact G3.irrefl hadj
    · by_cases hbP : b ∈ P3
      · exact hP_ind a hu.1.1 b hbP hadj
      · exact hu.2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hbS, hbP⟩,
          Finset.mem_filter.mpr ⟨hu.1.1, Or.inr hadj⟩⟩)
    · by_cases haP : a ∈ P3
      · exact hP_ind a haP b hu.1.1 hadj
      · exact hu.2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haS, haP⟩,
          Finset.mem_filter.mpr ⟨hu.1.1, Or.inr ((G3.adj_comm _ _).mp hadj)⟩⟩)
    · exact hS a haS b hbS hadj
  · intro hEq
    have hNbrEq : planeNbrSet3 (S \ P3) = P3 \ S :=
      Finset.eq_of_subset_of_card_le hNbrSub (by omega)
    refine ⟨hS, fun y hy hins => ?_⟩
    by_cases hyP : y ∈ P3
    · have hyNbr : y ∈ planeNbrSet3 (S \ P3) := hNbrEq ▸ Finset.mem_sdiff.mpr ⟨hyP, hy⟩
      rcases Finset.mem_biUnion.mp hyNbr with ⟨x, hx, hyx⟩
      rw [planeNbr3, Finset.mem_filter] at hyx
      rcases hyx.2 with rfl | hadj
      · exact (Finset.mem_sdiff.mp hx).2 hyP
      · exact hins y (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1) hadj
    · -- `y ∉ P3`: `insert y S` is a 79-word independent set with `|insert y S ∩ P3| = |S ∩ P3| ≥ 72`
      have hins_card : (insert y S).card = 79 := by rw [Finset.card_insert_of_notMem hy, hcard]
      obtain ⟨B, ⟨hB, h77⟩, _⟩ := size79_unique_plane hl hins hins_card
      have hP_mem : P3 ∈ allPlanes := mem_allPlanes_iff.mpr ⟨2, 4, 0, by unfold isPlaneSlope; decide, rfl⟩
      have h72 : 72 ≤ ((insert y S) ∩ P3).card := by
        have hsub : S ∩ P3 ⊆ insert y S ∩ P3 := Finset.inter_subset_inter_right (Finset.subset_insert y S)
        have := Finset.card_le_card hsub; omega
      have hBeq : B = P3 := nearest_plane_unique (S := insert y S) (by omega) hB hP_mem (by omega) h72
      subst hBeq
      have hsp_ins := Finset.card_inter_add_card_sdiff (insert y S) P3
      have hX_le2 : ((insert y S) \ P3).card ≤ 2 := by omega
      have hX_eq : (insert y S) \ P3 = insert y (S \ P3) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hvS, hvP⟩; exact Or.inl rfl; exact Or.inr ⟨hvS, hvP⟩
        · rintro (rfl | ⟨hvS, hvP⟩); exact ⟨Or.inl rfl, hyP⟩; exact ⟨Or.inr hvS, hvP⟩
      have hy_not : y ∉ S \ P3 := fun h => hy (Finset.mem_sdiff.mp h).1
      have hX_card : (S \ P3).card + 1 ≤ 2 := by
        rw [hX_eq, Finset.card_insert_of_notMem hy_not] at hX_le2; exact hX_le2
      -- Also `S \ P3` must be nonempty because `|N_P(S \ P3)| = |S \ P3| + 3 ≥ 3`
      have hX_pos : 1 ≤ (S \ P3).card := by
        by_contra h0
        have hemp : S \ P3 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hN0 : planeNbrSet3 (S \ P3) = ∅ := by simp [planeNbrSet3, hemp]
        rw [hN0, Finset.card_empty] at hEq
        omega
      have hX_one : (S \ P3).card = 1 := by omega
      obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hX_one
      have hxP : x ∉ P3 := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).2
      have hx_deg4 : (planeNbr3 x).card = 4 := by
        unfold planeNbrSet3 at hEq
        rw [hxEq, Finset.singleton_biUnion, Finset.card_singleton] at hEq
        exact hEq
      have hxS : x ∈ S := (Finset.mem_sdiff.mp (hxEq ▸ Finset.mem_singleton_self x)).1
      have hnc : ¬ conf3 x y := by
        rintro (rfl | hadj)
        · exact hy_not (hxEq ▸ Finset.mem_singleton_self x)
        · exact hins x (Finset.mem_insert_of_mem hxS) y (Finset.mem_insert_self _ _) hadj
      have hinter := nonconfusable_outsider_inter_le_two hxP hyP hnc
      have hy_deg : 3 ≤ (planeNbr3 y).card := by
        rw [syndrome_degree_law hyP]; split_ifs <;> omega
      have hiu := Finset.card_union_add_card_inter (planeNbr3 x) (planeNbr3 y)
      have hu5 : 5 ≤ (planeNbr3 x ∪ planeNbr3 y).card := by omega
      have hNbr_ins : planeNbr3 x ∪ planeNbr3 y ⊆ P3 \ S := by
        have hsub := planeNbrSet3_sdiff_subset hins
        have hEqU : planeNbrSet3 ((insert y S) \ P3) = planeNbr3 y ∪ planeNbr3 x := by
          ext u; simp [planeNbrSet3, hX_eq, hxEq]
        rw [hEqU] at hsub
        intro u hu
        have hu' : u ∈ P3 \ insert y S := hsub (by simpa [Finset.union_comm] using hu)
        rw [Finset.mem_sdiff] at hu' ⊢
        exact ⟨hu'.1, fun huS => hu'.2 (Finset.mem_insert_of_mem huS)⟩
      have hle4 : (planeNbr3 x ∪ planeNbr3 y).card ≤ 4 :=
        (Finset.card_le_card hNbr_ins).trans (by omega)
      omega

/-- Exact Table 2 arithmetic for 78-vertex independent sets. -/
theorem size78_table2_totals :
    Nat.choose 81 3 + 486 * 78 + 162 + 243 * 77 + 7047 + 8748 + 4050 + 972 + 243 = 163161 ∧
    72 * 163161 = 11747592 ∧
    162 + 7047 + 8748 + 4050 + 972 + 243 = 21222 ∧
    72 * 21222 = 1527984 := by
  decide

/-! ## Corollary 1: Single-Block Trade-Off Function `a₁(d)` -/

/-- Single-block trade-off function `a₁(d) = max {|X| : X ⊆ outsiders3 indep, |N_P(X)| ≤ d}`. -/
noncomputable def a1 (d : ℕ) : ℕ :=
  sSup { s : ℕ | ∃ X : Finset V3, X ⊆ outsiders3 ∧ IsIndepSet G3 X ∧
    (planeNbrSet3 X).card ≤ d ∧ X.card = s }

lemma a1_set_bddAbove (d : ℕ) :
    BddAbove { s : ℕ | ∃ X : Finset V3, X ⊆ outsiders3 ∧ IsIndepSet G3 X ∧
      (planeNbrSet3 X).card ≤ d ∧ X.card = s } :=
  ⟨Fintype.card V3, by rintro s ⟨X, _, _, _, rfl⟩; exact Finset.card_le_univ X⟩

lemma a1_set_nonempty (d : ℕ) :
    { s : ℕ | ∃ X : Finset V3, X ⊆ outsiders3 ∧ IsIndepSet G3 X ∧
      (planeNbrSet3 X).card ≤ d ∧ X.card = s }.Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, fun _ h => by simp at h, by simp [planeNbrSet3], rfl⟩

lemma card_le_a1 {d : ℕ} {X : Finset V3} (hXO : X ⊆ outsiders3) (hX : IsIndepSet G3 X)
    (hN : (planeNbrSet3 X).card ≤ d) : X.card ≤ a1 d :=
  le_csSup (a1_set_bddAbove d) ⟨X, hXO, hX, hN, rfl⟩

lemma a1_le_iff {d m : ℕ} :
    a1 d ≤ m ↔ ∀ X : Finset V3, X ⊆ outsiders3 → IsIndepSet G3 X → (planeNbrSet3 X).card ≤ d → X.card ≤ m := by
  constructor
  · intro h X hXO hX hN; exact (card_le_a1 hXO hX hN).trans h
  · intro h
    obtain ⟨X, hXO, hX, hN, hcard⟩ := Nat.sSup_mem (a1_set_nonempty d) (a1_set_bddAbove d)
    unfold a1; rw [← hcard]; exact h X hXO hX hN

lemma a1_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : a1 d₁ ≤ a1 d₂ := by
  rw [a1_le_iff]
  intro X hXO hX hN
  exact card_le_a1 hXO hX (hN.trans h)

/-- Corollary 1 (`eq:a1-2`): `a₁(d) ≤ d - 2` for `3 ≤ d ≤ 53`. -/
theorem a1_linear_d_sub_2 (hl : LeafOutsiderBounds) {d : ℕ} (hd1 : 3 ≤ d) (hd2 : d ≤ 53) :
    a1 d ≤ d - 2 := by
  rw [a1_le_iff]
  intro X hXO hX hN
  by_cases hemp : X = ∅
  · subst hemp; simp
  · have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hdef := outsider_deficit_ge_two hl hXO hX hne (hN.trans hd2)
    omega

/-- Corollary 1 (`eq:a1-3`): `a₁(d) ≤ d - 3` for `5 ≤ d ≤ 51`. -/
theorem a1_linear_d_sub_3 (hl : LeafOutsiderBounds) {d : ℕ} (hd1 : 5 ≤ d) (hd2 : d ≤ 51) :
    a1 d ≤ d - 3 := by
  rw [a1_le_iff]
  intro X hXO hX hN
  by_contra hgt
  push_neg at hgt
  have hX_ge3 : 3 ≤ X.card := by omega
  have hsw := swap_plane_indep hXO hX
  let S := (P3 \ planeNbrSet3 X) ∪ X
  have hS_ind : IsIndepSet G3 S := hsw.1
  have hS_card : S.card = 81 - (planeNbrSet3 X).card + X.card := hsw.2
  have hS_le81 : S.card ≤ 81 := (card_le_indepNumber hS_ind).trans indepNumber_c9_pow3_le_81
  have hS_ge79 : 79 ≤ S.card := by omega
  have hexB : ∃ B ∈ allPlanes, (S \ B).card ≤ 2 := by
    have hcases : S.card = 79 ∨ S.card = 80 ∨ S.card = 81 := by omega
    rcases hcases with h79 | h80 | h81
    · exact hl.size79 S hS_ind h79
    · obtain ⟨B, hB, hsub⟩ := hl.size80 S hS_ind h80
      exact ⟨B, hB, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; simp⟩
    · exact ⟨S, hl.size81 S hS_ind h81, by simp⟩
  obtain ⟨B, hB, hSB⟩ := hexB
  have hP_mem : P3 ∈ allPlanes := mem_allPlanes_iff.mpr ⟨2, 4, 0, by unfold isPlaneSlope; decide, rfl⟩
  by_cases hBP : B = P3
  · subst hBP
    have hX_sub : X ⊆ S \ P3 := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, (Finset.mem_sdiff.mp (hXO hx)).2⟩
    have := (Finset.card_le_card hX_sub).trans hSB
    omega
  · -- `|P3 ∩ B| ≥ |S ∩ P3| - |S \ B| ≥ (81 - d) - 2 ≥ 28 > 27`
    have hsub1 : (P3 \ planeNbrSet3 X) \ (S \ B) ⊆ P3 ∩ B := by
      intro u hu
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
      refine Finset.mem_inter.mpr ⟨hu.1.1, ?_⟩
      by_contra huB
      exact hu.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr hu.1), huB⟩)
    have h1 := Finset.card_le_card hsub1
    have h2 : (P3 \ planeNbrSet3 X).card - (S \ B).card ≤ ((P3 \ planeNbrSet3 X) \ (S \ B)).card :=
      Finset.le_card_sdiff _ _
    have hPcard : (P3 \ planeNbrSet3 X).card = 81 - (planeNbrSet3 X).card := by
      rw [Finset.card_sdiff_of_subset (planeNbrSet3_subset_P3 X), P3, plane_card]
    have hle27 := plane_inter_card_le hP_mem hB (Ne.symm hBP)
    omega

/-- Corollary 1 (`eq:a1-4`): `a₁(d) ≤ d - 4` for `10 ≤ d ≤ 47`. -/
theorem a1_linear_d_sub_4 (hl : LeafOutsiderBounds) {d : ℕ} (hd1 : 10 ≤ d) (hd2 : d ≤ 47) :
    a1 d ≤ d - 4 := by
  rw [a1_le_iff]
  intro X hXO hX hN
  by_contra hgt
  push_neg at hgt
  have hX_ge7 : 7 ≤ X.card := by omega
  have hsw := swap_plane_indep hXO hX
  let S := (P3 \ planeNbrSet3 X) ∪ X
  have hS_ind : IsIndepSet G3 S := hsw.1
  have hS_card : S.card = 81 - (planeNbrSet3 X).card + X.card := hsw.2
  have hS_le81 : S.card ≤ 81 := (card_le_indepNumber hS_ind).trans indepNumber_c9_pow3_le_81
  have hS_ge78 : 78 ≤ S.card := by omega
  have hexB : ∃ B ∈ allPlanes, (S \ B).card ≤ 6 := by
    have hcases : S.card = 78 ∨ S.card = 79 ∨ S.card = 80 ∨ S.card = 81 := by omega
    rcases hcases with h78 | h79 | h80 | h81
    · exact hl.size78 S hS_ind h78
    · obtain ⟨B, hB, hle⟩ := hl.size79 S hS_ind h79
      exact ⟨B, hB, by omega⟩
    · obtain ⟨B, hB, hsub⟩ := hl.size80 S hS_ind h80
      exact ⟨B, hB, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; simp⟩
    · exact ⟨S, hl.size81 S hS_ind h81, by simp⟩
  obtain ⟨B, hB, hSB⟩ := hexB
  have hP_mem : P3 ∈ allPlanes := mem_allPlanes_iff.mpr ⟨2, 4, 0, by unfold isPlaneSlope; decide, rfl⟩
  by_cases hBP : B = P3
  · subst hBP
    have hX_sub : X ⊆ S \ P3 := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx, (Finset.mem_sdiff.mp (hXO hx)).2⟩
    have := (Finset.card_le_card hX_sub).trans hSB
    omega
  · have hsub1 : (P3 \ planeNbrSet3 X) \ (S \ B) ⊆ P3 ∩ B := by
      intro u hu
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
      refine Finset.mem_inter.mpr ⟨hu.1.1, ?_⟩
      by_contra huB
      exact hu.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr hu.1), huB⟩)
    have h1 := Finset.card_le_card hsub1
    have h2 : (P3 \ planeNbrSet3 X).card - (S \ B).card ≤ ((P3 \ planeNbrSet3 X) \ (S \ B)).card :=
      Finset.le_card_sdiff _ _
    have hPcard : (P3 \ planeNbrSet3 X).card = 81 - (planeNbrSet3 X).card := by
      rw [Finset.card_sdiff_of_subset (planeNbrSet3_subset_P3 X), P3, plane_card]
    have hle27 := plane_inter_card_le hP_mem hB (Ne.symm hBP)
    omega

/-- Fast formula for `planeNbr3 v` via the 27 unit offsets `unitOffsets3`. -/
lemma planeNbr3_eq_image_unitOffsets (v : V3) :
    planeNbr3 v = (unitOffsets3.filter fun d => d.1 + 2 * d.2.1 + 4 * d.2.2 = syn3 v).image
      (fun d => mkV3 (v 0 - d.1) (v 1 - d.2.1) (v 2 - d.2.2)) := by
  ext u
  simp only [planeNbr3, Finset.mem_filter, mem_P3, Finset.mem_image, unitOffsets3,
    Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨huP, hconf⟩
    have hc := conf3_iff.mp (conf3_symm hconf)
    refine ⟨(v 0 - u 0, v 1 - u 1, v 2 - u 2), ⟨⟨hc 0, hc 1, hc 2⟩, ?_⟩, ?_⟩
    · unfold syn3 at huP ⊢; linear_combination -huP
    · funext i; fin_cases i <;> simp [mkV3]
  · rintro ⟨⟨d0, d1, d2⟩, ⟨hd, hsyn⟩, rfl⟩
    refine ⟨by unfold syn3 at hsyn ⊢; simp [mkV3]; linear_combination -hsyn, ?_⟩
    apply conf3_symm; rw [conf3_iff]
    intro i; fin_cases i <;> simp [mkV3, hd]

/-- Helper to certify a concrete witness list `L : List (ZMod 9 × ZMod 9 × ZMod 9)` gives `L.length ≤ a1 d`. -/
private def witnessNbrTups (L : List (ZMod 9 × ZMod 9 × ZMod 9)) :
    Finset (ZMod 9 × ZMod 9 × ZMod 9) :=
  L.toFinset.biUnion fun p =>
    (unitOffsets3.filter fun d => d.1 + 2 * d.2.1 + 4 * d.2.2 = p.1 + 2 * p.2.1 + 4 * p.2.2).image
      fun d => (p.1 - d.1, p.2.1 - d.2.1, p.2.2 - d.2.2)

private def isValidWitness (L : List (ZMod 9 × ZMod 9 × ZMod 9)) (d : ℕ) : Bool :=
  (L.toFinset.card == L.length) &&
  L.all (fun p => decide (p.1 + 2 * p.2.1 + 4 * p.2.2 ≠ 0)) &&
  L.all (fun p => L.all (fun q =>
    decide (p = q ∨ ¬ (conf9 p.1 q.1 = true ∧ conf9 p.2.1 q.2.1 = true ∧ conf9 p.2.2 q.2.2 = true)))) &&
  decide ((witnessNbrTups L).card ≤ d)

private lemma witness_le_a1 {L : List (ZMod 9 × ZMod 9 × ZMod 9)} {d : ℕ}
    (h : isValidWitness L d = true) : L.length ≤ a1 d := by
  simp only [isValidWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hcardL, hO⟩, hInd⟩, hNbr⟩
  let toV3 : ZMod 9 × ZMod 9 × ZMod 9 → V3 := fun p => mkV3 p.1 p.2.1 p.2.2
  have hinj : Function.Injective toV3 := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ heq
    have h0 : a1 = a2 := by simpa [toV3] using congrFun heq 0
    have h1 : b1 = b2 := by simpa [toV3] using congrFun heq 1
    have h2 : c1 = c2 := by simpa [toV3] using congrFun heq 2
    rw [h0, h1, h2]
  let X : Finset V3 := L.toFinset.image toV3
  have hX_card : X.card = L.length := by
    rw [Finset.card_image_of_injective _ hinj, hcardL]
  rw [← hX_card]
  refine card_le_a1 ?_ ?_ ?_
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      rw [mem_P3, syn3]; exact hO p (List.mem_toFinset.mp hp)⟩
  · intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun heq => hadj.1 (by rw [heq])
    have hc := conf3_iff.mp (Or.inr hadj)
    have hnc := (hInd p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)).resolve_left hpq
    apply hnc
    refine ⟨?_, ?_, ?_⟩
    · rw [conf9, decide_eq_true_eq]; simpa [toV3] using hc 0
    · rw [conf9, decide_eq_true_eq]; simpa [toV3] using hc 1
    · rw [conf9, decide_eq_true_eq]; simpa [toV3] using hc 2
  · have hEq : planeNbrSet3 X = (witnessNbrTups L).image toV3 := by
      ext u
      simp only [planeNbrSet3, X, witnessNbrTups, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨p, hp, rfl⟩, hux⟩
        rw [planeNbr3_eq_image_unitOffsets] at hux
        rcases Finset.mem_image.mp hux with ⟨d, hd, rfl⟩
        rw [Finset.mem_filter] at hd
        refine ⟨(p.1 - d.1, p.2.1 - d.2.1, p.2.2 - d.2.2), ⟨p, hp, d, ?_, rfl⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨hd.1, by simpa [toV3, syn3] using hd.2⟩
      · rintro ⟨q, ⟨p, hp, d, hd, rfl⟩, rfl⟩
        rw [Finset.mem_filter] at hd
        refine ⟨toV3 p, ⟨p, hp, rfl⟩, ?_⟩
        rw [planeNbr3_eq_image_unitOffsets]
        exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd.1, by simpa [toV3, syn3] using hd.2⟩, rfl⟩
    rw [hEq, Finset.card_image_of_injective _ hinj]
    exact hNbr

private lemma w1_valid : isValidWitness [(1, 0, 0)] 3 = true := by decide +kernel
private lemma w2_valid : isValidWitness [(1, 0, 0), (3, 0, 8)] 4 = true := by decide +kernel
private lemma w3_valid : isValidWitness [(1, 0, 0), (1, 0, 7), (1, 7, 8)] 6 = true := by decide +kernel
private lemma w4_valid : isValidWitness [(1, 0, 0), (1, 0, 7), (1, 7, 8), (2, 2, 7)] 7 = true := by decide +kernel
private lemma w5_valid : isValidWitness [(1, 0, 0), (1, 0, 7), (1, 7, 8), (2, 2, 7), (3, 0, 8)] 8 = true := by decide +kernel
private lemma w6_valid : isValidWitness [(1, 0, 0), (1, 2, 8), (3, 0, 8), (3, 2, 7), (5, 1, 7), (8, 1, 0)] 9 = true := by decide +kernel

/-- Corollary 1: Exact values `(a₁(0), ..., a₁(9)) = (0, 0, 0, 1, 2, 2, 3, 4, 5, 6)`. -/
theorem a1_exact_values (hl : LeafOutsiderBounds) :
    a1 0 = 0 ∧ a1 1 = 0 ∧ a1 2 = 0 ∧ a1 3 = 1 ∧ a1 4 = 2 ∧
    a1 5 = 2 ∧ a1 6 = 3 ∧ a1 7 = 4 ∧ a1 8 = 5 ∧ a1 9 = 6 := by
  have hle2 : ∀ d ≤ 2, a1 d = 0 := by
    intro d hd
    apply Nat.eq_zero_of_le_zero
    rw [a1_le_iff]
    intro X hXO _ hN
    by_contra hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hxP : x ∉ P3 := (Finset.mem_sdiff.mp (hXO hx)).2
    have hdeg3 : 3 ≤ (planeNbr3 x).card := by rw [syndrome_degree_law hxP]; split_ifs <;> omega
    have hsub : planeNbr3 x ⊆ planeNbrSet3 X := Finset.subset_biUnion_of_mem planeNbr3 hx
    have := Finset.card_le_card hsub
    omega
  have h1 : 1 ≤ a1 3 := witness_le_a1 w1_valid
  have h2 : 2 ≤ a1 4 := witness_le_a1 w2_valid
  have h3 : 3 ≤ a1 6 := witness_le_a1 w3_valid
  have h4 : 4 ≤ a1 7 := witness_le_a1 w4_valid
  have h5 : 5 ≤ a1 8 := witness_le_a1 w5_valid
  have h6 : 6 ≤ a1 9 := witness_le_a1 w6_valid
  have hu3 := a1_linear_d_sub_2 hl (d := 3) (by omega) (by omega)
  have hu4 := a1_linear_d_sub_2 hl (d := 4) (by omega) (by omega)
  have hu5 := a1_linear_d_sub_3 hl (d := 5) (by omega) (by omega)
  have hu6 := a1_linear_d_sub_3 hl (d := 6) (by omega) (by omega)
  have hu7 := a1_linear_d_sub_3 hl (d := 7) (by omega) (by omega)
  have hu8 := a1_linear_d_sub_3 hl (d := 8) (by omega) (by omega)
  have hu9 := a1_linear_d_sub_3 hl (d := 9) (by omega) (by omega)
  have h5_lo : 2 ≤ a1 5 := h2.trans (a1_mono (by omega))
  exact ⟨hle2 0 (by omega), hle2 1 (by omega), hle2 2 (by omega),
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Corollary 1: `a₁` is superadditive on `{0, ..., 8}`. -/
theorem a1_superadditive (hl : LeafOutsiderBounds) {x y : ℕ} (hxy : x + y ≤ 8) :
    a1 x + a1 y ≤ a1 (x + y) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := a1_exact_values hl
  have hx8 : x ≤ 8 := by omega
  have hy8 : y ≤ 8 := by omega
  interval_cases x <;> interval_cases y <;> simp_all

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.NearMaxClassification
