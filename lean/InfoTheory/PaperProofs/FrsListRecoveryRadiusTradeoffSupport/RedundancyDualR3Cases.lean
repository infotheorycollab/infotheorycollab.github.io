import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3Geom

/-!
# Affine-Redundancy Dual Theorem for `r = 3`: Shared Lemmas and `d_W ∈ {1, 2, 3, 5}`

This file proves the general helper lemmas for `r = 3` (`|S_R| ≤ 9`) together with
the `d_W ≤ 2`, `d_W = 3`, and `d_W = 5` (Appendix A.1) cases of Theorem 3(1).
The `d_W = 4` (Appendix A.2) case and the combined `theorem_redundancy_dual_r3`
follow in `RedundancyDualR3D4.lean`.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open scoped BigOperators Classical
open Module

noncomputable section

section R3Shared

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma deltaInf_eq_card_sub_mk (T : Finset V) (K : Submodule F V) :
    deltaInf T K = T.card - (T.image (Submodule.Quotient.mk (p := K))).card := rfl

/-- If `deltaInf T K ≥ 1`, then `(phiK F T K).range` has dimension at least `1`. -/
lemma one_le_finrank_phiK_range_of_deltaInf_pos (T : Finset V) (K : Submodule F V)
    (hpos : 1 ≤ deltaInf T K) :
    1 ≤ finrank F (LinearMap.range (phiK F T K)) := by
  have hlt : (T.image (Submodule.Quotient.mk (p := K))).card < T.card := by
    rw [deltaInf_eq_card_sub_mk] at hpos
    have hle : (T.image (Submodule.Quotient.mk (p := K))).card ≤ T.card := Finset.card_image_le
    omega
  have hnotinj : ¬ Set.InjOn (Submodule.Quotient.mk (p := K)) (T : Set V) := fun hinj => by
    have := Finset.card_image_of_injOn hinj; omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨p, hpT, q, hqT, hmk, hpq⟩
  have hpT' : p ∈ T := hpT
  have hqT' : q ∈ T := hqT
  let cfn : T → F := fun x => (if x.val = p then (1 : F) else 0) - (if x.val = q then 1 else 0)
  have hc_bal : cfn ∈ LinearMap.ker (aggregate F (cosetMap T K)) := by
    rw [LinearMap.mem_ker]
    ext y
    change (∑ x : T with cosetMap T K x = y, cfn x) = 0
    simp only [cfn, Finset.sum_sub_distrib]
    have h1 : (∑ x : T with cosetMap T K x = y, if x.val = p then (1 : F) else 0) =
        if cosetMap T K ⟨p, hpT'⟩ = y then 1 else 0 := by
      by_cases hy : cosetMap T K ⟨p, hpT'⟩ = y
      · rw [if_pos hy, Finset.sum_eq_single ⟨p, hpT'⟩]
        · simp
        · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨p, hpT'⟩ : T), hy⟩) hnot
      · rw [if_neg hy]
        apply Finset.sum_eq_zero; intro x hx
        exact if_neg fun h => hy (by have : x = ⟨p, hpT'⟩ := Subtype.ext h; rw [← this]; exact (Finset.mem_filter.mp hx).2)
    have h2 : (∑ x : T with cosetMap T K x = y, if x.val = q then (1 : F) else 0) =
        if cosetMap T K ⟨q, hqT'⟩ = y then 1 else 0 := by
      by_cases hy : cosetMap T K ⟨q, hqT'⟩ = y
      · rw [if_pos hy, Finset.sum_eq_single ⟨q, hqT'⟩]
        · simp
        · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨q, hqT'⟩ : T), hy⟩) hnot
      · rw [if_neg hy]
        apply Finset.sum_eq_zero; intro x hx
        exact if_neg fun h => hy (by have : x = ⟨q, hqT'⟩ := Subtype.ext h; rw [← this]; exact (Finset.mem_filter.mp hx).2)
    have hcm : cosetMap T K ⟨p, hpT'⟩ = cosetMap T K ⟨q, hqT'⟩ := Subtype.ext hmk
    rw [h1, h2, hcm, sub_self]
  have hphi : phiK F T K ⟨cfn, hc_bal⟩ = p - q := by
    change ∑ x : T, cfn x • x.val = p - q
    simp only [cfn, sub_smul, Finset.sum_sub_distrib]
    have h1 : (∑ x : T, (if x.val = p then (1 : F) else 0) • x.val) = p := by
      rw [Finset.sum_eq_single ⟨p, hpT'⟩]
      · simp
      · intro x _ hne; simp [show x.val ≠ p from fun h => hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ x : T, (if x.val = q then (1 : F) else 0) • x.val) = q := by
      rw [Finset.sum_eq_single ⟨q, hqT'⟩]
      · simp
      · intro x _ hne; simp [show x.val ≠ q from fun h => hne (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
  have hne0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hne_bot : LinearMap.range (phiK F T K) ≠ ⊥ := fun h => by
    have hmem : p - q ∈ LinearMap.range (phiK F T K) := ⟨⟨cfn, hc_bal⟩, hphi⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hne0 hmem
  haveI : Nontrivial ↥(LinearMap.range (phiK F T K)) := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
  exact Module.finrank_pos_iff.mpr inferInstance

/-- If `deltaInf T K ≥ 1`, then `finrank(affRelK F T K) ≤ deltaInf T K - 1`. -/
lemma finrank_affRelK_le_deltaInf_sub_one (T : Finset V) (K : Submodule F V)
    (hpos : 1 ≤ deltaInf T K) :
    finrank F (affRelK F T K) ≤ deltaInf T K - 1 := by
  have hid := (lemma_rank_nullity_identity (F := F) T K).2.1
  have him := one_le_finrank_phiK_range_of_deltaInf_pos T K hpos
  omega

/-- If `deltaInf T K ≤ 2`, then `finrank(affRelK F T K) ≤ 1`. -/
lemma finrank_affRelK_le_one_of_deltaInf_le_two (T : Finset V) (K : Submodule F V)
    (h : deltaInf T K ≤ 2) :
    finrank F (affRelK F T K) ≤ 1 := by
  by_cases h0 : deltaInf T K = 0
  · have hid := (lemma_rank_nullity_identity (F := F) T K).2.1; omega
  · have := finrank_affRelK_le_deltaInf_sub_one T K (by omega); omega

/-- If `deltaInf T K ≤ 3`, then `finrank(affRelK F T K) ≤ 2`. -/
lemma finrank_affRelK_le_two_of_deltaInf_le_three (T : Finset V) (K : Submodule F V)
    (h : deltaInf T K ≤ 3) :
    finrank F (affRelK F T K) ≤ 2 := by
  by_cases h0 : deltaInf T K = 0
  · have hid := (lemma_rank_nullity_identity (F := F) T K).2.1; omega
  · have := finrank_affRelK_le_deltaInf_sub_one T K (by omega); omega

/-- If `finrank (phiK F T K).range ≤ 1` and `1 ≤ finrank (affRelK F T K)`, then
`L := (phiK F T K).range` is a 1D subspace of `K` with `finrank(affRelK F T L) = finrank(affRelK F T K)`. -/
lemma exists_line_same_affRelK_of_im_le_one (T : Finset V) (K : Submodule F V)
    (him : finrank F (LinearMap.range (phiK F T K)) ≤ 1)
    (hpos : 1 ≤ finrank F (affRelK F T K)) :
    ∃ L : Submodule F V, L ≤ K ∧ finrank F L = 1 ∧
      finrank F (affRelK F T L) = finrank F (affRelK F T K) := by
  let L := LinearMap.range (phiK F T K)
  have hL_le : L ≤ K := (lemma_rank_nullity_identity (F := F) T K).1
  have hdelta_pos : 1 ≤ deltaInf T K := by
    have hid := (lemma_rank_nullity_identity (F := F) T K).2.1; omega
  have hL_ge1 : 1 ≤ finrank F L := one_le_finrank_phiK_range_of_deltaInf_pos T K hdelta_pos
  have hL_dim : finrank F L = 1 := by dsimp [L] at hL_ge1 ⊢; omega
  have hcoset_iff : ∀ p ∈ T, ∀ q ∈ T,
      Submodule.Quotient.mk (p := K) p = Submodule.Quotient.mk (p := K) q ↔
      Submodule.Quotient.mk (p := L) p = Submodule.Quotient.mk (p := L) q := by
    intro p hpT q hqT
    constructor
    · intro hmk
      rw [Submodule.Quotient.eq]
      by_cases hpq : p = q
      · subst hpq; simp
      · let cfn : T → F := fun x => (if x.val = p then (1 : F) else 0) - (if x.val = q then 1 else 0)
        have hc_bal : cfn ∈ LinearMap.ker (aggregate F (cosetMap T K)) := by
          rw [LinearMap.mem_ker]; ext y
          change (∑ x : T with cosetMap T K x = y, cfn x) = 0
          simp only [cfn, Finset.sum_sub_distrib]
          have h1 : (∑ x : T with cosetMap T K x = y, if x.val = p then (1 : F) else 0) =
              if cosetMap T K ⟨p, hpT⟩ = y then 1 else 0 := by
            by_cases hy : cosetMap T K ⟨p, hpT⟩ = y
            · rw [if_pos hy, Finset.sum_eq_single ⟨p, hpT⟩]
              · simp
              · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨p, hpT⟩ : T), hy⟩) hnot
            · rw [if_neg hy]; apply Finset.sum_eq_zero; intro x hx
              exact if_neg fun h => hy (by have : x = ⟨p, hpT⟩ := Subtype.ext h; rw [← this]; exact (Finset.mem_filter.mp hx).2)
          have h2 : (∑ x : T with cosetMap T K x = y, if x.val = q then (1 : F) else 0) =
              if cosetMap T K ⟨q, hqT⟩ = y then 1 else 0 := by
            by_cases hy : cosetMap T K ⟨q, hqT⟩ = y
            · rw [if_pos hy, Finset.sum_eq_single ⟨q, hqT⟩]
              · simp
              · intro x _ hne; exact if_neg (fun h => hne (Subtype.ext h))
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨q, hqT⟩ : T), hy⟩) hnot
            · rw [if_neg hy]; apply Finset.sum_eq_zero; intro x hx
              exact if_neg fun h => hy (by have : x = ⟨q, hqT⟩ := Subtype.ext h; rw [← this]; exact (Finset.mem_filter.mp hx).2)
          have hcm : cosetMap T K ⟨p, hpT⟩ = cosetMap T K ⟨q, hqT⟩ := Subtype.ext hmk
          rw [h1, h2, hcm, sub_self]
        refine ⟨⟨cfn, hc_bal⟩, ?_⟩
        change ∑ x : T, cfn x • x.val = p - q
        simp only [cfn, sub_smul, Finset.sum_sub_distrib]
        have h1 : (∑ x : T, (if x.val = p then (1 : F) else 0) • x.val) = p := by
          rw [Finset.sum_eq_single ⟨p, hpT⟩]; simp
          · intro x _ hne; simp [show x.val ≠ p from fun h => hne (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : (∑ x : T, (if x.val = q then (1 : F) else 0) • x.val) = q := by
          rw [Finset.sum_eq_single ⟨q, hqT⟩]; simp
          · intro x _ hne; simp [show x.val ≠ q from fun h => hne (Subtype.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
    · intro hmk; exact (Submodule.Quotient.eq K).mpr (hL_le ((Submodule.Quotient.eq L).mp hmk))
  have hsurj : Function.Surjective (affRelK_mono_map (F := F) T hL_le) := by
    intro c
    refine ⟨⟨⟨c.val.val, ?_⟩, c.property⟩, rfl⟩
    rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
    rcases Finset.mem_image.mp hy with ⟨p, hpT, rfl⟩
    have hfilt : (Finset.univ.filter fun x : T => cosetMap T L x = ⟨L.mkQ p, hy⟩) =
        (Finset.univ.filter fun x : T => cosetMap T K x = ⟨K.mkQ p, Finset.mem_image_of_mem _ hpT⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cosetMap, Subtype.mk.injEq]
      exact (hcoset_iff x.val x.property p hpT).symm
    change (∑ x : T with cosetMap T L x = ⟨L.mkQ p, hy⟩, c.val.val x) = 0
    rw [hfilt]
    have hbal := LinearMap.mem_ker.mp c.val.property
    exact congrFun hbal ⟨K.mkQ p, Finset.mem_image_of_mem _ hpT⟩
  have hinj : Function.Injective (affRelK_mono_map (F := F) T hL_le) :=
    affRelK_mono_injective T hL_le
  exact ⟨L, hL_le, hL_dim, (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq⟩

/-- When `L ≤ P`, `deltaInf T L` decomposes as the sum over `P`-cosets of `deltaInf C L`. -/
lemma deltaInf_eq_sum_over_cosets (T : Finset V) {L P : Submodule F V} (hLP : L ≤ P) :
    deltaInf T L = ∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
      deltaInf (T.filter fun p => Submodule.Quotient.mk (p := P) p = y) L := by
  simp_rw [deltaInf_eq_card_sub_mk]
  have hcard : T.card = ∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
      (T.filter fun p => Submodule.Quotient.mk (p := P) p = y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Submodule.Quotient.mk (p := P))
      (fun _ hp => Finset.mem_image_of_mem _ hp)]
  have himg : (T.image (Submodule.Quotient.mk (p := L))).card =
      ∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
        ((T.filter fun p => Submodule.Quotient.mk (p := P) p = y).image (Submodule.Quotient.mk (p := L))).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z
      simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Submodule.Quotient.mk (p := P) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
      · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hsubL : p₂ - p₁ ∈ L := (Submodule.Quotient.eq L).mp hp₂eq
      have hmkP : Submodule.Quotient.mk (p := P) p₂ = Submodule.Quotient.mk (p := P) p₁ :=
        (Submodule.Quotient.eq P).mpr (hLP hsubL)
      exact hne (h1.symm.trans (hmkP.symm.trans h2))
  have hle : ∀ y ∈ T.image (Submodule.Quotient.mk (p := P)),
      ((T.filter fun p => Submodule.Quotient.mk (p := P) p = y).image (Submodule.Quotient.mk (p := L))).card ≤
      (T.filter fun p => Submodule.Quotient.mk (p := P) p = y).card := fun _ _ => Finset.card_image_le
  rw [hcard, himg]
  have hadd : (∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
      ((T.filter fun p => Submodule.Quotient.mk (p := P) p = y).card -
       ((T.filter fun p => Submodule.Quotient.mk (p := P) p = y).image (Submodule.Quotient.mk (p := L))).card)) +
      (∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
       ((T.filter fun p => Submodule.Quotient.mk (p := P) p = y).image (Submodule.Quotient.mk (p := L))).card) =
      ∑ y ∈ T.image (Submodule.Quotient.mk (p := P)),
       (T.filter fun p => Submodule.Quotient.mk (p := P) p = y).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy)
  omega

/-- For any finite set `C` of size `2` and two disjoint subspaces `L₁, L₂` (`L₁ ⊓ L₂ = ⊥`),
`deltaInf C L₁ + deltaInf C L₂ ≤ 1`. -/
lemma deltaInf_add_le_one_of_card_eq_two {C : Finset V} (hC : C.card = 2)
    {L₁ L₂ : Submodule F V} (hdisj : L₁ ⊓ L₂ = ⊥) :
    deltaInf C L₁ + deltaInf C L₂ ≤ 1 := by
  rcases Finset.card_eq_two.mp hC with ⟨a, b, hab, rfl⟩
  by_cases h1 : Submodule.Quotient.mk (p := L₁) a = Submodule.Quotient.mk (p := L₁) b
  · have h2 : Submodule.Quotient.mk (p := L₂) a ≠ Submodule.Quotient.mk (p := L₂) b := fun h2 => by
      have hmem : a - b ∈ L₁ ⊓ L₂ := ⟨(Submodule.Quotient.eq L₁).mp h1, (Submodule.Quotient.eq L₂).mp h2⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      exact hab (sub_eq_zero.mp hmem)
    have hd1 : deltaInf ({a, b} : Finset V) L₁ ≤ 1 := by
      rw [deltaInf_eq_card_sub_mk]
      have hne : (({a, b} : Finset V).image (Submodule.Quotient.mk (p := L₁))).Nonempty :=
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self a {b})⟩
      have hpos := Finset.Nonempty.card_pos hne
      have hc : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      omega
    have hd2 : deltaInf ({a, b} : Finset V) L₂ = 0 := by
      rw [deltaInf_eq_card_sub_mk]
      have hc : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      have hi : (({a, b} : Finset V).image (Submodule.Quotient.mk (p := L₂))).card = 2 := by
        rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h2]
      omega
    omega
  · have hd1 : deltaInf ({a, b} : Finset V) L₁ = 0 := by
      rw [deltaInf_eq_card_sub_mk]
      have hc : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      have hi : (({a, b} : Finset V).image (Submodule.Quotient.mk (p := L₁))).card = 2 := by
        rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair h1]
      omega
    have hd2 : deltaInf ({a, b} : Finset V) L₂ ≤ 1 := by
      rw [deltaInf_eq_card_sub_mk]
      have hne : (({a, b} : Finset V).image (Submodule.Quotient.mk (p := L₂))).Nonempty :=
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self a {b})⟩
      have hpos := Finset.Nonempty.card_pos hne
      have hc : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
      omega
    omega

/-- For any finite set `C` of size `3` and two disjoint subspaces `L₁, L₂` (`L₁ ⊓ L₂ = ⊥`),
`deltaInf C L₁ + deltaInf C L₂ ≤ 2`. -/
lemma deltaInf_add_le_two_of_card_eq_three {C : Finset V} (hC : C.card = 3)
    {L₁ L₂ : Submodule F V} (hdisj : L₁ ⊓ L₂ = ⊥) :
    deltaInf C L₁ + deltaInf C L₂ ≤ 2 := by
  have hmul := card_le_mul_image_mkQ_of_disjoint (S := C) hdisj
  have h1le : (C.image (Submodule.Quotient.mk (p := L₁))).card ≤ 3 := by
    calc _ ≤ C.card := Finset.card_image_le
      _ = 3 := hC
  have h2le : (C.image (Submodule.Quotient.mk (p := L₂))).card ≤ 3 := by
    calc _ ≤ C.card := Finset.card_image_le
      _ = 3 := hC
  rw [deltaInf_eq_card_sub_mk, deltaInf_eq_card_sub_mk]
  rw [hC] at hmul ⊢
  have hsum4 : 4 ≤ (C.image (Submodule.Quotient.mk (p := L₁))).card +
      (C.image (Submodule.Quotient.mk (p := L₂))).card := by
    by_cases ha : (C.image (Submodule.Quotient.mk (p := L₁))).card ≤ 1
    · have : (C.image (Submodule.Quotient.mk (p := L₁))).card = 1 := by nlinarith
      nlinarith
    · by_cases hb : (C.image (Submodule.Quotient.mk (p := L₂))).card ≤ 1
      · have : (C.image (Submodule.Quotient.mk (p := L₂))).card = 1 := by nlinarith
        nlinarith
      · omega
  omega

/-- If `L ⊓ P = ⊥` and `T` is partitioned into `P`-cosets `C₁, C₂`,
then `deltaInf T L ≤ min C₁.card C₂.card`. -/
lemma deltaInf_le_min_of_two_cosets {T : Finset V} {L P : Submodule F V} (hLP : L ⊓ P = ⊥)
    (y₁ y₂ : V ⧸ P) (hyne : y₁ ≠ y₂)
    (hcover : T.image (Submodule.Quotient.mk (p := P)) ⊆ {y₁, y₂}) :
    deltaInf T L ≤ min (T.filter fun p => Submodule.Quotient.mk (p := P) p = y₁).card
                       (T.filter fun p => Submodule.Quotient.mk (p := P) p = y₂).card := by
  let C₁ := T.filter fun p => Submodule.Quotient.mk (p := P) p = y₁
  let C₂ := T.filter fun p => Submodule.Quotient.mk (p := P) p = y₂
  have hT_eq : T = C₁ ∪ C₂ := by
    ext p; simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hmem := hcover (Finset.mem_image_of_mem _ hp)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · left; exact ⟨hp, h1⟩
      · right; exact ⟨hp, Finset.mem_singleton.mp h2⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hyne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hcard : T.card = C₁.card + C₂.card := by rw [hT_eq, Finset.card_union_of_disjoint hdisj]
  have hinj1 : Set.InjOn (Submodule.Quotient.mk (p := L)) (C₁ : Set V) := by
    intro a ha b hb hab
    have hL : a - b ∈ L := (Submodule.Quotient.eq L).mp hab
    have hP : a - b ∈ P := (Submodule.Quotient.eq P).mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have h0 : a - b ∈ L ⊓ P := ⟨hL, hP⟩
    rw [hLP, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
  have hinj2 : Set.InjOn (Submodule.Quotient.mk (p := L)) (C₂ : Set V) := by
    intro a ha b hb hab
    have hL : a - b ∈ L := (Submodule.Quotient.eq L).mp hab
    have hP : a - b ∈ P := (Submodule.Quotient.eq P).mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have h0 : a - b ∈ L ⊓ P := ⟨hL, hP⟩
    rw [hLP, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
  have himg1 : C₁.card ≤ (T.image (Submodule.Quotient.mk (p := L))).card := by
    rw [← Finset.card_image_of_injOn hinj1]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have himg2 : C₂.card ≤ (T.image (Submodule.Quotient.mk (p := L))).card := by
    rw [← Finset.card_image_of_injOn hinj2]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  rw [deltaInf_eq_card_sub_mk]
  dsimp [C₁, C₂] at hcard himg1 himg2
  omega

/-- If `L ⊓ P = ⊥` and `T` lies inside a single `P`-coset, then `deltaInf T L = 0`. -/
lemma deltaInf_eq_zero_of_one_coset {T : Finset V} {L P : Submodule F V} (hLP : L ⊓ P = ⊥)
    (h1 : (T.image (Submodule.Quotient.mk (p := P))).card ≤ 1) :
    deltaInf T L = 0 := by
  have hinj : Set.InjOn (Submodule.Quotient.mk (p := L)) (T : Set V) := by
    intro a ha b hb hab
    have hL : a - b ∈ L := (Submodule.Quotient.eq L).mp hab
    have hPmk : Submodule.Quotient.mk (p := P) a = Submodule.Quotient.mk (p := P) b :=
      Finset.card_le_one.mp h1 _ (Finset.mem_image_of_mem (Submodule.Quotient.mk (p := P)) (Finset.mem_coe.mp ha))
        _ (Finset.mem_image_of_mem (Submodule.Quotient.mk (p := P)) (Finset.mem_coe.mp hb))
    have hP : a - b ∈ P := (Submodule.Quotient.eq P).mp hPmk
    have h0 : a - b ∈ L ⊓ P := ⟨hL, hP⟩
    rw [hLP, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
  rw [deltaInf_eq_card_sub_mk, Finset.card_image_of_injOn hinj, Nat.sub_self]

/-- For `r = 3`, `relSupportUnion S` is nonempty and `finrank (affRel F SR) = 3`. -/
lemma r3_supportUnion_props {S : Finset V} (hr : finrank F (affRel F S) = 3) :
    (relSupportUnion (F := F) S).Nonempty ∧
    finrank F (affRel F (relSupportUnion (F := F) S)) = 3 ∧
    (relSupportUnion (F := F) S).card = finrank F (affDiffSpan F (relSupportUnion (F := F) S)) + 4 := by
  have hSR_ne : (relSupportUnion (F := F) S).Nonempty := by
    haveI : FiniteDimensional F ↥(affRel F S) := instFiniteDimensionalAffRelK S ⊤
    haveI : Nontrivial ↥(affRel F S) := Module.finrank_pos_iff (R := F) |>.mp (by omega)
    obtain ⟨c, hc⟩ := exists_ne (0 : affRel F S)
    have h3 := three_le_card_relSupport c hc
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (relSupport c).card)
    exact ⟨p, relSupport_subset_relSupportUnion c hp⟩
  have hcard := affDim_supportUnion_add_redundancy (F := F) S hSR_ne
  have hR_SR : finrank F (affRel F (relSupportUnion (F := F) S)) = 3 := by
    have h3 := finrank_affRel_eq_redundancy (F := F) hSR_ne
    unfold affRedundancy affDim at h3
    have hle : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) ≤ (relSupportUnion (F := F) S).card - 1 := by
      have h4 := image_mkQ_card_ge_affDim_sub hSR_ne (⊥ : Submodule F V)
      have hbot : finrank F ↥((⊥ : Submodule F V) ⊓ affDiffSpan F (relSupportUnion (F := F) S)) = 0 := by
        rw [bot_inf_eq, finrank_bot]
      have himg : ((relSupportUnion (F := F) S).image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card =
          (relSupportUnion (F := F) S).card :=
        Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
      rw [hbot, Nat.sub_zero, himg] at h4; omega
    omega
  exact ⟨hSR_ne, hR_SR, by omega⟩

/-- Upper bound `finrank(affRelK F SR K') ≤ 3` whenever `finrank (affRel F S) = 3`. -/
lemma finrank_affRelK_le_three {S : Finset V} (hr : finrank F (affRel F S) = 3)
    (K' : Submodule F V) :
    finrank F (affRelK F (relSupportUnion (F := F) S) K') ≤ 3 := by
  have hR_SR := (r3_supportUnion_props hr).2.1
  calc finrank F (affRelK F (relSupportUnion (F := F) S) K')
      ≤ finrank F (affRelK F (relSupportUnion (F := F) S) ⊤) := finrank_affRelK_mono _ le_top
    _ = 3 := hR_SR

/-- For `K' = ⊥`, `finrank(affRelK F T ⊥) = 0`. -/
lemma finrank_affRelK_bot (T : Finset V) : finrank F (affRelK F T ⊥) = 0 := by
  have hid := (lemma_rank_nullity_identity (F := F) T ⊥).2.1
  have hd : deltaInf T (⊥ : Submodule F V) = 0 := by
    rw [deltaInf_eq_card_sub_mk]
    have himg : (T.image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card = T.card :=
      Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
    rw [himg, Nat.sub_self]
  omega

/-- Two-term helper for `cblInf_le_of_weights_on_W` (avoids dependent-type `![...]` issues). -/
lemma cblInf_le_of_two_weights_on_W (S : Finset V) (hSne : S.Nonempty) (B : ℝ)
    (U₀ U₁ : Submodule F V) (μ₀ μ₁ : ℝ)
    (hU₀ : U₀ ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hU₁ : U₁ ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hcost : μ₀ * (finrank F U₀ : ℝ) + μ₁ * (finrank F U₁ : ℝ) ≤ B)
    (hcov : ∀ K' : Submodule F V, K' ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      (finrank F (affRelK F (relSupportUnion (F := F) S) K') : ℝ) ≤
        μ₀ * (finrank F ↥(K' ⊓ U₀) : ℝ) + μ₁ * (finrank F ↥(K' ⊓ U₁) : ℝ)) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + B := by
  refine cblInf_le_of_weights_on_W S hSne B 2
    (fun j => if j = 0 then U₀ else U₁) (fun j => if j = 0 then μ₀ else μ₁)
    (fun j => by fin_cases j <;> simp [hU₀, hU₁])
    (fun j => by fin_cases j <;> simp [hμ₀, hμ₁]) ?_ ?_
  · rw [Fin.sum_univ_two]; simp only [ite_true, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ite_false]; exact hcost
  · intro K' hK'
    rw [Fin.sum_univ_two]; simp only [ite_true, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ite_false]
    exact hcov K' hK'

end R3Shared

/-! ### Case `d_W ≤ 2` -/

section R3CaseLe2

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma r3_dW_le_2 {S : Finset V} (hSne : S.Nonempty) (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) ≤ 2) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let W := affDiffSpan F (relSupportUnion (F := F) S)
  refine cblInf_le_of_weights_on_W S hSne 6 1 (fun _ => W) (fun _ => 3)
    (fun _ => le_rfl) (fun _ => by norm_num) ?_ ?_
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hd : (finrank F W : ℝ) ≤ 2 := by exact_mod_cast hdW
    linarith
  · intro K' hK'
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [inf_eq_left.mpr hK']
    by_cases h0 : finrank F K' = 0
    · have hbot : K' = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hbot, finrank_affRelK_bot]; simp
    · have h1 : (1 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 1 ≤ finrank F K')
      have h3 : (finrank F (affRelK F (relSupportUnion (F := F) S) K') : ℝ) ≤ 3 := by
        exact_mod_cast finrank_affRelK_le_three hr K'
      linarith

end R3CaseLe2

/-! ### Case `d_W = 3` (`|S_R| = 7`) -/

section R3Case3

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

lemma r3_dW_eq_3 {S : Finset V} (hSne : S.Nonempty) (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 3) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR7 : SR.card = 7 := by dsimp [SR]; omega
  by_cases hex : ∃ L : Submodule F V, L ≤ W ∧ finrank F L = 1 ∧ finrank F (affRelK F SR L) = 3
  · rcases hex with ⟨L, hL_le, hL_dim, hRL⟩
    have hfibL : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p).card :=
      all_fibers_ge_two_of_full_affRelK (by rw [hR_SR]; exact hRL)
    have himgL_le3 : (SR.image (Submodule.Quotient.mk (p := L))).card ≤ 3 := by
      have h := image_mkQ_card_le_half hfibL; omega
    have himgL_ge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := L))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne L
      change 3 ≤ (SR.image (Submodule.Quotient.mk (p := L))).card
      rw [inf_eq_left.mpr hL_le, hL_dim] at h; dsimp [SR, W] at *; omega
    have himgL_eq3 : (SR.image (Submodule.Quotient.mk (p := L))).card = 3 := by omega
    refine cblInf_le_of_two_weights_on_W S hSne 6 W L 1 2 le_rfl hL_le
      (by norm_num) (by norm_num) ?_ ?_
    · have hW3 : (finrank F W : ℝ) = 3 := by exact_mod_cast hdW
      have hL1 : (finrank F L : ℝ) = 1 := by exact_mod_cast hL_dim
      linarith
    · intro K' hK'
      rw [inf_eq_left.mpr hK']
      by_cases h0 : finrank F K' = 0
      · rw [Submodule.finrank_eq_zero.mp h0, finrank_affRelK_bot]; simp
      · by_cases h1 : finrank F K' = 1
        · by_cases hKL : K' = L
          · subst hKL; rw [inf_idem, hL_dim]
            have h3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
            norm_num at *; linarith
          · have hdisj : K' ⊓ L = ⊥ := by
              have hle := Submodule.finrank_mono (inf_le_left : K' ⊓ L ≤ K')
              by_contra hne
              haveI : Nontrivial ↥(K' ⊓ L) := Submodule.nontrivial_iff_ne_bot.mpr hne
              have hpos : 1 ≤ finrank F ↥(K' ⊓ L) := Module.finrank_pos_iff.mpr inferInstance
              have heq1 : K' ⊓ L = K' := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
              have heq2 : K' ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
              exact hKL (heq1.symm.trans heq2)
            let U := K' ⊔ L
            have hU_le : U ≤ W := sup_le hK' hL_le
            have hU_dim : finrank F U = 2 := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq K' L
              rw [hdisj, finrank_bot] at h; dsimp [U]; omega
            have himgU_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := U))).card := by
              have h := image_mkQ_card_ge_affDim_sub hSR_ne U
              rw [inf_eq_left.mpr hU_le, hU_dim] at h; dsimp [SR, W] at *; omega
            have hsum := deltaInf_eq_sum_over_cosets SR (le_sup_left : K' ≤ U)
            have hsum_L : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
                ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
                  (Submodule.Quotient.mk (p := L))).card = 3 := by
              rw [← himgL_eq3, ← Finset.card_biUnion]
              · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                constructor
                · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := U) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
              · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                have h12 : Submodule.Quotient.mk (p := L) p₂ = Submodule.Quotient.mk (p := L) p₁ :=
                  hp₂eq.trans hp₁eq.symm
                exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                  (((Submodule.Quotient.eq U).mpr ((le_sup_right : L ≤ U) ((Submodule.Quotient.eq L).mp h12))).symm.trans
                    (Finset.mem_filter.mp hp₂).2))
            have hpos_L : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
                1 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
                  (Submodule.Quotient.mk (p := L))).card := fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
              exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
            have hdelta_le2 : deltaInf SR K' ≤ 2 := by
              rw [hsum]
              by_cases hgt : ∃ y₀ ∈ SR.image (Submodule.Quotient.mk (p := U)),
                  2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
                    (Submodule.Quotient.mk (p := L))).card
              · rcases hgt with ⟨y₀, hy₀, h2L⟩
                have hrest_eq1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U)), y ≠ y₀ →
                    ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
                      (Submodule.Quotient.mk (p := L))).card = 1 := by
                  intro y hy hne
                  have hge1 := hpos_L y hy
                  have hsum_pair : ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image (Submodule.Quotient.mk (p := L))).card +
                      ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image (Submodule.Quotient.mk (p := L))).card ≤ 3 := by
                    rw [← hsum_L]
                    have hsub : ({y₀, y} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := U)) :=
                      Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy)
                    calc _ = ∑ z ∈ ({y₀, y} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := L))).card := by
                          rw [Finset.sum_pair hne.symm]
                      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
                  omega
                have hcard_y0_le5 : (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).card ≤ 5 := by
                  obtain ⟨y₁, hy₁, hy₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.image (Submodule.Quotient.mk (p := U))).card) y₀
                  rcases Finset.mem_image.mp hy₁ with ⟨p₁, hp₁, rfl⟩
                  have hge2 : 2 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁).card := by
                    calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p₁).card := hfibL p₁ hp₁
                      _ ≤ _ := Finset.card_le_card fun q hq => by
                          rcases Finset.mem_filter.mp hq with ⟨hqSR, hqL⟩
                          exact Finset.mem_filter.mpr ⟨hqSR, (Submodule.Quotient.eq U).mpr ((le_sup_right : L ≤ U) ((Submodule.Quotient.eq L).mp hqL))⟩
                  have hdisj_y : Disjoint (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀)
                      (SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁) := by
                    rw [Finset.disjoint_left]; intro p hp1 hp2
                    exact hy₁ne ((Finset.mem_filter.mp hp2).2.symm.trans (Finset.mem_filter.mp hp1).2)
                  have hle7 : (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).card +
                      (SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁).card ≤ SR.card := by
                    rw [← Finset.card_union_of_disjoint hdisj_y]
                    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                  omega
                have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
                    (Submodule.Quotient.mk (p := L))).card = 2 := by
                  obtain ⟨y₁, hy₁, hy₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.image (Submodule.Quotient.mk (p := U))).card) y₀
                  have h1 := hpos_L y₁ hy₁
                  have hsum_pair : ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image (Submodule.Quotient.mk (p := L))).card +
                      ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₁).image (Submodule.Quotient.mk (p := L))).card ≤ 3 := by
                    rw [← hsum_L]
                    have hsub : ({y₀, y₁} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := U)) :=
                      Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy₁)
                    calc _ = ∑ z ∈ ({y₀, y₁} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := L))).card := by
                          rw [Finset.sum_pair hy₁ne.symm]
                      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
                  omega
                rw [Finset.sum_eq_single y₀]
                · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
                  have hmin := deltaInf_le_min_of_two_cosets hdisj z₁ z₂ hzne (by rw [hzimg])
                  let C₀ := SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀
                  have hsum2 : (C₀.filter fun p => Submodule.Quotient.mk (p := L) p = z₁).card +
                      (C₀.filter fun p => Submodule.Quotient.mk (p := L) p = z₂).card = C₀.card := by
                    rw [← Finset.card_union_of_disjoint]
                    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
                      constructor
                      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
                      · intro hp
                        have hm : Submodule.Quotient.mk (p := L) p ∈ ({z₁, z₂} : Finset _) := by
                          rw [← hzimg]; exact Finset.mem_image_of_mem _ hp
                        rcases Finset.mem_insert.mp hm with h1 | h2
                        · left; exact ⟨hp, h1⟩
                        · right; exact ⟨hp, Finset.mem_singleton.mp h2⟩
                    · rw [Finset.disjoint_left]; intro p hp1 hp2
                      exact hzne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
                  dsimp [C₀] at hsum2; omega
                · intro y hy hne
                  exact deltaInf_eq_zero_of_one_coset hdisj (le_of_eq (hrest_eq1 y hy hne))
                · intro hnot; exact absurd hy₀ hnot
              · push Not at hgt
                have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
                    deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y) K' = 0 :=
                  Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj (by have := hgt y hy; omega)
                rw [hzero]; omega
            have hR_le1 : finrank F (affRelK F SR K') ≤ 1 :=
              finrank_affRelK_le_one_of_deltaInf_le_two SR K' hdelta_le2
            have hR1 : (finrank F (affRelK F SR K') : ℝ) ≤ 1 := by exact_mod_cast hR_le1
            have hK1 : (finrank F K' : ℝ) = 1 := by exact_mod_cast h1
            have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
            linarith
        · by_cases h2 : finrank F K' = 2
          · by_cases hKL_bot : K' ⊓ L = ⊥
            · have hR_le2 : finrank F (affRelK F SR K') ≤ 2 := by
                by_contra hgt; push Not at hgt
                have hR3 : finrank F (affRelK F SR K') = 3 := by
                  have := finrank_affRelK_le_three hr K'; dsimp [SR] at *; omega
                have hcoset_le3 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := K')),
                    (SR.filter fun p => Submodule.Quotient.mk (p := K') p = y).card ≤ 3 := fun y _ => by
                  have hinj : Set.InjOn (Submodule.Quotient.mk (p := L))
                      ((SR.filter fun p => Submodule.Quotient.mk (p := K') p = y) : Set V) := by
                    intro a ha b hb hab
                    have hL : a - b ∈ L := (Submodule.Quotient.eq L).mp hab
                    have hK : a - b ∈ K' := (Submodule.Quotient.eq K').mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
                    have h0 : a - b ∈ K' ⊓ L := ⟨hK, hL⟩
                    rw [hKL_bot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
                  rw [← Finset.card_image_of_injOn hinj]
                  calc _ ≤ (SR.image (Submodule.Quotient.mk (p := L))).card :=
                        Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
                    _ = 3 := himgL_eq3
                have himgK_ge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := K'))).card := by
                  have hsum := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := K'))
                    (t := SR.image (Submodule.Quotient.mk (p := K'))) (fun _ hp => Finset.mem_image_of_mem _ hp)
                  have hle := Finset.sum_le_sum hcoset_le3
                  simp only [Finset.sum_const, smul_eq_mul] at hle
                  omega
                have hdelta_le4 : deltaInf SR K' ≤ 4 := by rw [deltaInf_eq_card_sub_mk]; omega
                have hid := (lemma_rank_nullity_identity (F := F) SR K').2.1
                have him_le1 : finrank F (LinearMap.range (phiK F SR K')) ≤ 1 := by omega
                obtain ⟨K'', hK''_le, hK''_dim, hK''_R⟩ :=
                  exists_line_same_affRelK_of_im_le_one SR K' him_le1 (by omega)
                have hfibK'' : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := K'') q = Submodule.Quotient.mk (p := K'') p).card :=
                  all_fibers_ge_two_of_full_affRelK (by rw [hR_SR, hK''_R]; exact hR3)
                have hdisj'' : K'' ⊓ L = ⊥ := by
                  rw [eq_bot_iff]; exact le_trans (inf_le_inf_right L hK''_le) (le_of_eq hKL_bot)
                let U'' := K'' ⊔ L
                have hU''_le : U'' ≤ W := sup_le (le_trans hK''_le hK') hL_le
                have hU''_dim : finrank F U'' = 2 := by
                  have h := Submodule.finrank_sup_add_finrank_inf_eq K'' L
                  rw [hdisj'', finrank_bot] at h; dsimp [U'']; omega
                have himgU''_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := U''))).card := by
                  have h := image_mkQ_card_ge_affDim_sub hSR_ne U''
                  rw [inf_eq_left.mpr hU''_le, hU''_dim] at h; dsimp [SR, W] at *; omega
                have hU''_ge4 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U'')),
                    4 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := U'') p = y).card := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                  let C := SR.filter fun q => Submodule.Quotient.mk (p := U'') q = Submodule.Quotient.mk (p := U'') p
                  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by have := hfibL p hp; omega : 1 < (SR.filter fun r => Submodule.Quotient.mk (p := L) r = Submodule.Quotient.mk (p := L) p).card) p
                  rcases Finset.mem_filter.mp hq with ⟨hqSR, hqL⟩
                  have hCp : (SR.filter fun r => Submodule.Quotient.mk (p := K'') r = Submodule.Quotient.mk (p := K'') p) ⊆ C := by
                    intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrSR, hrK⟩
                    exact Finset.mem_filter.mpr ⟨hrSR, (Submodule.Quotient.eq U'').mpr ((le_sup_left : K'' ≤ U'') ((Submodule.Quotient.eq K'').mp hrK))⟩
                  have hCq : (SR.filter fun r => Submodule.Quotient.mk (p := K'') r = Submodule.Quotient.mk (p := K'') q) ⊆ C := by
                    intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrSR, hrK⟩
                    have h1 : r - q ∈ U'' := (le_sup_left : K'' ≤ U'') ((Submodule.Quotient.eq K'').mp hrK)
                    have h2 : q - p ∈ U'' := (le_sup_right : L ≤ U'') ((Submodule.Quotient.eq L).mp hqL)
                    have h3 : r - p ∈ U'' := by convert U''.add_mem h1 h2 using 1; abel
                    exact Finset.mem_filter.mpr ⟨hrSR, (Submodule.Quotient.eq U'').mpr h3⟩
                  have hdisj_pq : Disjoint (SR.filter fun r => Submodule.Quotient.mk (p := K'') r = Submodule.Quotient.mk (p := K'') p)
                      (SR.filter fun r => Submodule.Quotient.mk (p := K'') r = Submodule.Quotient.mk (p := K'') q) := by
                    rw [Finset.disjoint_left]; intro r hr1 hr2
                    have h1 : r - p ∈ K'' := (Submodule.Quotient.eq K'').mp (Finset.mem_filter.mp hr1).2
                    have h2 : r - q ∈ K'' := (Submodule.Quotient.eq K'').mp (Finset.mem_filter.mp hr2).2
                    have h3 : q - p ∈ K'' := by convert K''.sub_mem h1 h2 using 1; abel
                    have h4 : q - p ∈ L := (Submodule.Quotient.eq L).mp hqL
                    have h0 : q - p ∈ K'' ⊓ L := ⟨h3, h4⟩
                    rw [hdisj'', Submodule.mem_bot] at h0
                    exact hqp (sub_eq_zero.mp h0)
                  have h1 := hfibK'' p hp
                  have h2 := hfibK'' q hqSR
                  have hu := Finset.card_le_card (Finset.union_subset hCp hCq)
                  rw [Finset.card_union_of_disjoint hdisj_pq] at hu
                  dsimp [C] at hu; omega
                have hsum := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := U''))
                  (t := SR.image (Submodule.Quotient.mk (p := U''))) (fun _ hp => Finset.mem_image_of_mem _ hp)
                have hge8 := Finset.sum_le_sum hU''_ge4
                simp only [Finset.sum_const, smul_eq_mul] at hge8
                omega
              have hR2 : (finrank F (affRelK F SR K') : ℝ) ≤ 2 := by exact_mod_cast hR_le2
              have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
              have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
              linarith
            · haveI : Nontrivial ↥(K' ⊓ L) := Submodule.nontrivial_iff_ne_bot.mpr hKL_bot
              have hpos : 1 ≤ finrank F ↥(K' ⊓ L) := Module.finrank_pos_iff.mpr inferInstance
              have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
              have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
              have hI1 : (1 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := by exact_mod_cast hpos
              linarith
          · have hK3 : (3 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 3 ≤ finrank F K')
            have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
            have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
            linarith
  · push Not at hex
    refine cblInf_le_of_weights_on_W S hSne 6 1 (fun _ => W) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => by norm_num) ?_ ?_
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hW3 : (finrank F W : ℝ) = 3 := by exact_mod_cast hdW
      linarith
    · intro K' hK'
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [inf_eq_left.mpr hK']
      by_cases h0 : finrank F K' = 0
      · rw [Submodule.finrank_eq_zero.mp h0, finrank_affRelK_bot]; simp
      · by_cases h1 : finrank F K' = 1
        · have hne3 := hex K' hK' h1
          have hle3 := finrank_affRelK_le_three hr K'
          have hle2 : (finrank F (affRelK F SR K') : ℝ) ≤ 2 := by
            have : finrank F (affRelK F SR K') ≤ 2 := by dsimp [SR] at *; omega
            exact_mod_cast this
          have hK1 : (finrank F K' : ℝ) = 1 := by exact_mod_cast h1
          linarith
        · have hK2 : (2 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 2 ≤ finrank F K')
          have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
          linarith

end R3Case3

/-! ### Case `d_W = 5` (`|S_R| = 9`, Appendix A.1) -/

section R3Case5

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

set_option maxHeartbeats 600000 in
lemma r3_dW_eq_5 {S : Finset V} (hSne : S.Nonempty) (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 5) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR9 : SR.card = 9 := by dsimp [SR]; omega
  -- Step 1: No 1D line L ≤ W has dim R_L = 3
  have hstep1 : ∀ L : Submodule F V, L ≤ W → finrank F L = 1 → finrank F (affRelK F SR L) ≤ 2 := by
    intro L _ hL_dim
    by_contra hgt; push Not at hgt
    have hR3 : finrank F (affRelK F SR L) = 3 := by
      have := finrank_affRelK_le_three hr L; dsimp [SR] at *; omega
    have hfibL : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p).card :=
      all_fibers_ge_two_of_full_affRelK (by rw [hR_SR]; exact hR3)
    have hle4 : (SR.image (Submodule.Quotient.mk (p := L))).card ≤ 4 := by
      have := image_mkQ_card_le_half hfibL; omega
    have hdelta_ge5 : 5 ≤ deltaInf SR L := by rw [deltaInf_eq_card_sub_mk]; omega
    have hrn := (lemma_rank_nullity_identity (F := F) SR L).2.2
    omega
  -- Step 2: Every 2D P ∈ B₂ has |SR mod P| = 4 and all cosets ≥ 2 (hence sizes (3, 2, 2, 2))
  have hstep2 : ∀ P : Submodule F V, P ≤ W → finrank F P = 2 → finrank F (affRelK F SR P) = 3 →
      (SR.image (Submodule.Quotient.mk (p := P))).card = 4 ∧
      (∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P) q = Submodule.Quotient.mk (p := P) p).card) := by
    intro P hP_le hP_dim hRP
    have hfibP : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P) q = Submodule.Quotient.mk (p := P) p).card :=
      all_fibers_ge_two_of_full_affRelK (by rw [hR_SR]; exact hRP)
    have hle4 : (SR.image (Submodule.Quotient.mk (p := P))).card ≤ 4 := by
      have := image_mkQ_card_le_half hfibP; omega
    have hge4 : 4 ≤ (SR.image (Submodule.Quotient.mk (p := P))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne P
      rw [inf_eq_left.mpr hP_le, hP_dim] at h; dsimp [SR, W] at *; omega
    exact ⟨by omega, hfibP⟩
  -- Step 3: |B₁| ≤ 1
  have hstep3 : ∀ L₁ L₂ : Submodule F V, L₁ ≤ W → L₂ ≤ W → finrank F L₁ = 1 → finrank F L₂ = 1 →
      finrank F (affRelK F SR L₁) = 2 → finrank F (affRelK F SR L₂) = 2 → L₁ = L₂ := by
    intro L₁ L₂ hL₁_le hL₂_le hL₁_dim hL₂_dim hR₁ hR₂
    by_contra hne
    have hdisj : L₁ ⊓ L₂ = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(L₁ ⊓ L₂) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(L₁ ⊓ L₂) := Module.finrank_pos_iff.mpr inferInstance
      have h1 := Submodule.finrank_mono (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
      have h2 := Submodule.finrank_mono (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
      exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
    have hbad := (lemma_bad_lines S hr (by omega) L₁ L₂ hL₁_le hL₂_le hL₁_dim hL₂_dim hne hR₁ hR₂).2
    let P := L₁ ⊔ L₂
    have hP_le : P ≤ W := sup_le hL₁_le hL₂_le
    have hP_dim : finrank F P = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
      rw [hdisj, finrank_bot] at h; dsimp [P]; omega
    obtain ⟨himgP, hfibP⟩ := hstep2 P hP_le hP_dim hbad
    have hsum1 := deltaInf_eq_sum_over_cosets SR (le_sup_left : L₁ ≤ P)
    have hsum2 := deltaInf_eq_sum_over_cosets SR (le_sup_right : L₂ ≤ P)
    have hper : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := P)),
        deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y) L₁ +
        deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y) L₂ ≤
        (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card - 1 := by
      intro y hy
      have hge2 : 2 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card := by
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact hfibP p hp
      have hle3 : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card ≤ 3 := by
        have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := P))
          (t := SR.image (Submodule.Quotient.mk (p := P))) (fun _ hp => Finset.mem_image_of_mem _ hp)
        have herase := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := P)))
          (fun z => (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card) hy
        have hrest : 2 * ((SR.image (Submodule.Quotient.mk (p := P))).erase y).card ≤
            ∑ z ∈ (SR.image (Submodule.Quotient.mk (p := P))).erase y,
              (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card := by
          calc 2 * _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := P))).erase y, 2 := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun z hz => by
                rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨p, hp, rfl⟩
                exact hfibP p hp
        have hec : ((SR.image (Submodule.Quotient.mk (p := P))).erase y).card = 3 := by
          rw [Finset.card_erase_of_mem hy, himgP]
        omega
      by_cases h2 : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card = 2
      · have := deltaInf_add_le_one_of_card_eq_two h2 hdisj; omega
      · have h3 : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card = 3 := by omega
        have := deltaInf_add_le_two_of_card_eq_three h3 hdisj; omega
    have hadd_le5 : deltaInf SR L₁ + deltaInf SR L₂ ≤ 5 := by
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ y ∈ SR.image (Submodule.Quotient.mk (p := P)),
              ((SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card - 1) :=
            Finset.sum_le_sum hper
        _ = 5 := by
            have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := P))
              (t := SR.image (Submodule.Quotient.mk (p := P))) (fun _ hp => Finset.mem_image_of_mem _ hp)
            have hsub : (∑ y ∈ SR.image (Submodule.Quotient.mk (p := P)),
                ((SR.filter fun p => Submodule.Quotient.mk (p := P) p = y).card - 1)) +
                (SR.image (Submodule.Quotient.mk (p := P))).card = SR.card := by
              rw [htot]
              have hones : (SR.image (Submodule.Quotient.mk (p := P))).card =
                  ∑ _ ∈ SR.image (Submodule.Quotient.mk (p := P)), 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
              rw [hones, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                have := hfibP p hp; omega
            omega
    have hd1 : 3 ≤ deltaInf SR L₁ := by
      have hid := (lemma_rank_nullity_identity (F := F) SR L₁).2.1
      have hpos : 1 ≤ deltaInf SR L₁ := by omega
      have him := one_le_finrank_phiK_range_of_deltaInf_pos SR L₁ hpos
      omega
    have hd2 : 3 ≤ deltaInf SR L₂ := by
      have hid := (lemma_rank_nullity_identity (F := F) SR L₂).2.1
      have hpos : 1 ≤ deltaInf SR L₂ := by omega
      have him := one_le_finrank_phiK_range_of_deltaInf_pos SR L₂ hpos
      omega
    omega
  -- Step 4: If L₀ ∈ B₁ and P ∈ B₂, then L₀ ≤ P
  have hstep4 : ∀ L₀ P : Submodule F V, L₀ ≤ W → P ≤ W → finrank F L₀ = 1 → finrank F P = 2 →
      finrank F (affRelK F SR L₀) = 2 → finrank F (affRelK F SR P) = 3 → L₀ ≤ P := by
    intro L₀ P hL₀_le hP_le hL₀_dim hP_dim hRL₀ hRP
    by_contra hnot
    have hdisj : L₀ ⊓ P = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(L₀ ⊓ P) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(L₀ ⊓ P) := Module.finrank_pos_iff.mpr inferInstance
      have hle := Submodule.finrank_mono (inf_le_left : L₀ ⊓ P ≤ L₀)
      have heq : L₀ ⊓ P = L₀ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      exact hnot (heq ▸ inf_le_right)
    let U := P ⊔ L₀
    have hU_le : U ≤ W := sup_le hP_le hL₀_le
    have hU_dim : finrank F U = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P L₀
      rw [inf_comm, hdisj, finrank_bot] at h; dsimp [U]; omega
    have himgU_ge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := U))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne U
      rw [inf_eq_left.mpr hU_le, hU_dim] at h; dsimp [SR, W] at *; omega
    obtain ⟨himgP, hfibP⟩ := hstep2 P hP_le hP_dim hRP
    have hsum := deltaInf_eq_sum_over_cosets SR (le_sup_right : L₀ ≤ U)
    have hsum_P : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
        ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
          (Submodule.Quotient.mk (p := P))).card = 4 := by
      rw [← himgP, ← Finset.card_biUnion]
      · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := U) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
      · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
        rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
        have h12 : Submodule.Quotient.mk (p := P) p₂ = Submodule.Quotient.mk (p := P) p₁ :=
          hp₂eq.trans hp₁eq.symm
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
          (((Submodule.Quotient.eq U).mpr ((le_sup_left : P ≤ U) ((Submodule.Quotient.eq P).mp h12))).symm.trans
            (Finset.mem_filter.mp hp₂).2))
    have hpos_P : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
        1 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
          (Submodule.Quotient.mk (p := P))).card := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
    have hdelta_le2 : deltaInf SR L₀ ≤ 2 := by
      rw [hsum]
      by_cases hgt : ∃ y₀ ∈ SR.image (Submodule.Quotient.mk (p := U)),
          2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
            (Submodule.Quotient.mk (p := P))).card
      · rcases hgt with ⟨y₀, hy₀, h2P⟩
        have hsum_erase : ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀,
            ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
              (Submodule.Quotient.mk (p := P))).card =
            4 - ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
              (Submodule.Quotient.mk (p := P))).card := by
          have := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := U)))
            (fun y => ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image (Submodule.Quotient.mk (p := P))).card) hy₀
          omega
        have herase_ge2 : 2 ≤ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).card := by
          rw [Finset.card_erase_of_mem hy₀]; omega
        have hsum_ge_card : ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).card ≤
            ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀,
              ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
                (Submodule.Quotient.mk (p := P))).card := by
          calc _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun y hy => hpos_P y (Finset.mem_of_mem_erase hy)
        have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
            (Submodule.Quotient.mk (p := P))).card = 2 := by omega
        have hrest_eq1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U)), y ≠ y₀ →
            ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
              (Submodule.Quotient.mk (p := P))).card = 1 := by
          intro y hy hne
          have hy' : y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀ := Finset.mem_erase.mpr ⟨hne, hy⟩
          have h1 := hpos_P y hy
          have hadd := Finset.add_sum_erase ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀)
            (fun z => ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := P))).card) hy'
          have hrem : (((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y).card ≤
              ∑ z ∈ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y,
                ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := P))).card := by
            calc _ = ∑ _ ∈ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y, 1 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one]
              _ ≤ _ := Finset.sum_le_sum fun z hz => hpos_P z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hc := Finset.card_erase_of_mem hy'
          omega
        have hcard_y0_le5 : (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).card ≤ 5 := by
          have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := U))
            (t := SR.image (Submodule.Quotient.mk (p := U))) (fun _ hp => Finset.mem_image_of_mem _ hp)
          have hadd := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := U)))
            (fun y => (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).card) hy₀
          have hge4 : 2 * ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).card ≤
              ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀,
                (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).card := by
            calc 2 * _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀, 2 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun y hy => by
                  rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨p, hp, rfl⟩
                  calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P) q = Submodule.Quotient.mk (p := P) p).card := hfibP p hp
                    _ ≤ _ := Finset.card_le_card fun q hq => by
                        rcases Finset.mem_filter.mp hq with ⟨hqSR, hqP⟩
                        exact Finset.mem_filter.mpr ⟨hqSR, (Submodule.Quotient.eq U).mpr ((le_sup_left : P ≤ U) ((Submodule.Quotient.eq P).mp hqP))⟩
          omega
        rw [Finset.sum_eq_single y₀]
        · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
          have hmin := deltaInf_le_min_of_two_cosets hdisj z₁ z₂ hzne (by rw [hzimg])
          let C₀ := SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀
          have hsum2 : (C₀.filter fun p => Submodule.Quotient.mk (p := P) p = z₁).card +
              (C₀.filter fun p => Submodule.Quotient.mk (p := P) p = z₂).card = C₀.card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
              · intro hp
                have hm : Submodule.Quotient.mk (p := P) p ∈ ({z₁, z₂} : Finset _) := by
                  rw [← hzimg]; exact Finset.mem_image_of_mem _ hp
                rcases Finset.mem_insert.mp hm with h1 | h2
                · left; exact ⟨hp, h1⟩
                · right; exact ⟨hp, Finset.mem_singleton.mp h2⟩
            · rw [Finset.disjoint_left]; intro p hp1 hp2
              exact hzne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
          dsimp [C₀] at hsum2; omega
        · intro y hy hne; exact deltaInf_eq_zero_of_one_coset hdisj (le_of_eq (hrest_eq1 y hy hne))
        · intro hnot; exact absurd hy₀ hnot
      · push Not at hgt
        have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
            deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y) L₀ = 0 :=
          Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj (by have := hgt y hy; omega)
        rw [hzero]; omega
    have hR1 := finrank_affRelK_le_one_of_deltaInf_le_two SR L₀ hdelta_le2
    omega
  -- Step 5: All P ∈ B₂ share a common 1D line L ≤ W
  let B₂ : Set (Submodule F V) := {P | P ≤ W ∧ finrank F P = 2 ∧ finrank F (affRelK F SR P) = 3}
  have hB₂_inter : ∀ P₁ ∈ B₂, ∀ P₂ ∈ B₂, P₁ ≠ P₂ → finrank F ↥(P₁ ⊓ P₂) = 1 := by
    intro P₁ hP₁ P₂ hP₂ hne
    have hle1 : finrank F ↥(P₁ ⊓ P₂) ≤ 1 := by
      have h1 := Submodule.finrank_mono (inf_le_left : P₁ ⊓ P₂ ≤ P₁)
      have hP1d : finrank F P₁ = 2 := hP₁.2.1
      have hP2d : finrank F P₂ = 2 := hP₂.2.1
      by_contra hgt; push Not at hgt
      have heq1 : P₁ ⊓ P₂ = P₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      have heq2 : P₁ ⊓ P₂ = P₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact hne (heq1.symm.trans heq2)
    by_contra hne1
    have hbot : P₁ ⊓ P₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    let H := P₁ ⊔ P₂
    have hH_le : H ≤ W := sup_le hP₁.1 hP₂.1
    have hH_dim : finrank F H = 4 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
      have hP1d : finrank F P₁ = 2 := hP₁.2.1
      have hP2d : finrank F P₂ = 2 := hP₂.2.1
      rw [hbot, finrank_bot] at h; dsimp [H]; omega
    have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne H
      rw [inf_eq_left.mpr hH_le, hH_dim] at h; dsimp [SR, W] at *; omega
    obtain ⟨_, hfib1⟩ := hstep2 P₁ hP₁.1 hP₁.2.1 hP₁.2.2
    obtain ⟨_, hfib2⟩ := hstep2 P₂ hP₂.1 hP₂.2.1 hP₂.2.2
    have hH_ge4 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
        4 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).card := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      let C := SR.filter fun q => Submodule.Quotient.mk (p := H) q = Submodule.Quotient.mk (p := H) p
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by have := hfib1 p hp; omega : 1 < (SR.filter fun r => Submodule.Quotient.mk (p := P₁) r = Submodule.Quotient.mk (p := P₁) p).card) p
      rcases Finset.mem_filter.mp hq with ⟨hqSR, hq1⟩
      have hCp : (SR.filter fun r => Submodule.Quotient.mk (p := P₂) r = Submodule.Quotient.mk (p := P₂) p) ⊆ C := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrSR, hr2⟩
        exact Finset.mem_filter.mpr ⟨hrSR, (Submodule.Quotient.eq H).mpr ((le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp hr2))⟩
      have hCq : (SR.filter fun r => Submodule.Quotient.mk (p := P₂) r = Submodule.Quotient.mk (p := P₂) q) ⊆ C := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hrSR, hr2⟩
        have h1 : r - q ∈ H := (le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp hr2)
        have h2 : q - p ∈ H := (le_sup_left : P₁ ≤ H) ((Submodule.Quotient.eq P₁).mp hq1)
        exact Finset.mem_filter.mpr ⟨hrSR, (Submodule.Quotient.eq H).mpr (by convert H.add_mem h1 h2 using 1; abel)⟩
      have hdisj_pq : Disjoint (SR.filter fun r => Submodule.Quotient.mk (p := P₂) r = Submodule.Quotient.mk (p := P₂) p)
          (SR.filter fun r => Submodule.Quotient.mk (p := P₂) r = Submodule.Quotient.mk (p := P₂) q) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        have h1 : r - p ∈ P₂ := (Submodule.Quotient.eq P₂).mp (Finset.mem_filter.mp hr1).2
        have h2 : r - q ∈ P₂ := (Submodule.Quotient.eq P₂).mp (Finset.mem_filter.mp hr2).2
        have h3 : q - p ∈ P₂ := by convert P₂.sub_mem h1 h2 using 1; abel
        have h4 : q - p ∈ P₁ := (Submodule.Quotient.eq P₁).mp hq1
        have h0 : q - p ∈ P₁ ⊓ P₂ := ⟨h4, h3⟩
        rw [hbot, Submodule.mem_bot] at h0; exact hqp (sub_eq_zero.mp h0)
      have hu := Finset.card_le_card (Finset.union_subset hCp hCq)
      rw [Finset.card_union_of_disjoint hdisj_pq] at hu
      have := hfib2 p hp; have := hfib2 q hqSR; dsimp [C] at hu; omega
    have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := H))
      (t := SR.image (Submodule.Quotient.mk (p := H))) (fun _ hp => Finset.mem_image_of_mem _ hp)
    have himgH_le2 : (SR.image (Submodule.Quotient.mk (p := H))).card ≤ 2 := by
      have hge := Finset.sum_le_sum hH_ge4
      simp only [Finset.sum_const, smul_eq_mul] at hge; omega
    have himgH_eq2 : (SR.image (Submodule.Quotient.mk (p := H))).card = 2 := by omega
    rcases Finset.card_eq_two.mp himgH_eq2 with ⟨y₁, y₂, hyne, hyimg⟩
    have hcard_sum : (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₁).card +
        (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₂).card = 9 := by
      rw [hyimg, Finset.sum_pair hyne] at htot; omega
    have hex5 : ∃ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
        (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).card = 5 := by
      have h1 := hH_ge4 y₁ (by rw [hyimg]; simp)
      have h2 := hH_ge4 y₂ (by rw [hyimg]; simp)
      by_cases h5 : (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₁).card = 5
      · exact ⟨y₁, by rw [hyimg]; simp, h5⟩
      · exact ⟨y₂, by rw [hyimg]; simp, by omega⟩
    rcases hex5 with ⟨y₅, _, hC5⟩
    let C := SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₅
    have hC1 : (C.image (Submodule.Quotient.mk (p := P₁))).card ≤ 2 := by
      have h := image_mkQ_card_le_half (S := C) (K := P₁) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpSR, hpH⟩
        calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P₁) q = Submodule.Quotient.mk (p := P₁) p).card := hfib1 p hpSR
          _ ≤ _ := Finset.card_le_card fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqSR, hq1⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqSR,
                ((Submodule.Quotient.eq H).mpr ((le_sup_left : P₁ ≤ H) ((Submodule.Quotient.eq P₁).mp hq1))).trans hpH⟩, hq1⟩
      dsimp [C] at h ⊢; omega
    have hC2 : (C.image (Submodule.Quotient.mk (p := P₂))).card ≤ 2 := by
      have h := image_mkQ_card_le_half (S := C) (K := P₂) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpSR, hpH⟩
        calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P₂) q = Submodule.Quotient.mk (p := P₂) p).card := hfib2 p hpSR
          _ ≤ _ := Finset.card_le_card fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqSR, hq2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqSR,
                ((Submodule.Quotient.eq H).mpr ((le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp hq2))).trans hpH⟩, hq2⟩
      dsimp [C] at h ⊢; omega
    have hmul := card_le_mul_image_mkQ_of_disjoint (S := C) hbot
    dsimp [C] at hmul; nlinarith
  have hB₂_common : ∃ L : Submodule F V, L ≤ W ∧ finrank F L = 1 ∧ ∀ P ∈ B₂, L ≤ P := by
    have hVpos : 1 ≤ finrank F V := by
      have h1 := Submodule.finrank_le W
      have h2 : finrank F W = 5 := hdW
      omega
    rcases lemma_proj_helly (F := F) hVpos B₂ (fun _ hP => hP.2.1) hB₂_inter with ⟨M, hM_dim, hM_le⟩ | ⟨U, hU_dim, hU_le⟩
    · by_cases hne : B₂.Nonempty
      · rcases hne with ⟨P₀, hP₀⟩
        exact ⟨M, le_trans (hM_le P₀ hP₀) hP₀.1, hM_dim, hM_le⟩
      · have hW5 : finrank F W = 5 := hdW
        haveI : Nontrivial ↥W := (Module.finrank_pos_iff (R := F)).mp (by omega)
        obtain ⟨v, hv⟩ := exists_ne (0 : W)
        refine ⟨F ∙ (v : V), Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property),
          finrank_span_singleton (fun h => hv (Subtype.ext h)), fun P hP => absurd ⟨P, hP⟩ hne⟩
    · by_cases hcard : ∃ P₁ ∈ B₂, ∃ P₂ ∈ B₂, P₁ ≠ P₂
      · rcases hcard with ⟨P₁, hP₁, P₂, hP₂, hne⟩
        let U' := U ⊓ W
        have hU'_le : U' ≤ W := inf_le_right
        have hP₁_U' : P₁ ≤ U' := le_inf (hU_le P₁ hP₁) hP₁.1
        have hP₂_U' : P₂ ≤ U' := le_inf (hU_le P₂ hP₂) hP₂.1
        have hU'_dim : finrank F U' = 3 := by
          have h1 : finrank F ↥(P₁ ⊔ P₂) = 3 := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
            have hP1d : finrank F P₁ = 2 := hP₁.2.1
            have hP2d : finrank F P₂ = 2 := hP₂.2.1
            rw [hB₂_inter P₁ hP₁ P₂ hP₂ hne] at h; omega
          have h2 : P₁ ⊔ P₂ ≤ U' := sup_le hP₁_U' hP₂_U'
          have h3 := Submodule.finrank_mono h2
          have h4 := Submodule.finrank_mono (inf_le_left : U' ≤ U)
          dsimp [U'] at h3 h4 ⊢; omega
        have himgU_ge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := U'))).card := by
          have h := image_mkQ_card_ge_affDim_sub hSR_ne U'
          rw [inf_eq_left.mpr hU'_le, hU'_dim] at h; dsimp [SR, W] at *; omega
        obtain ⟨himgP₁, hfib1⟩ := hstep2 P₁ hP₁.1 hP₁.2.1 hP₁.2.2
        have himgU_le4 : (SR.image (Submodule.Quotient.mk (p := U'))).card ≤ 4 := by
          have hsurj : SR.image (Submodule.Quotient.mk (p := U')) =
              (SR.image (Submodule.Quotient.mk (p := P₁))).image (Submodule.mapQ P₁ U' LinearMap.id hP₁_U') := by
            ext z; simp only [Finset.mem_image]
            constructor
            · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
          rw [hsurj]; exact le_trans Finset.card_image_le (le_of_eq himgP₁)
        by_cases h4 : (SR.image (Submodule.Quotient.mk (p := U'))).card = 4
        · exfalso
          let M := P₁ ⊓ P₂
          have hM_le : M ≤ W := le_trans inf_le_left hP₁.1
          have hM_dim : finrank F M = 1 := hB₂_inter P₁ hP₁ P₂ hP₂ hne
          have hiff : ∀ P ∈ B₂, ∀ p ∈ SR, ∀ q ∈ SR,
              Submodule.Quotient.mk (p := U') p = Submodule.Quotient.mk (p := U') q →
              Submodule.Quotient.mk (p := P) p = Submodule.Quotient.mk (p := P) q := by
            intro P hP p hp q hq hmkU
            obtain ⟨himgP, _⟩ := hstep2 P hP.1 hP.2.1 hP.2.2
            have hPU' : P ≤ U' := le_inf (hU_le P hP) hP.1
            have hsurj : (SR.image (Submodule.Quotient.mk (p := P))).image (Submodule.mapQ P U' LinearMap.id hPU') =
                SR.image (Submodule.Quotient.mk (p := U')) := by
              ext z; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩
              · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
            have hinj : Set.InjOn (Submodule.mapQ P U' LinearMap.id hPU')
                ((SR.image (Submodule.Quotient.mk (p := P))) : Set (V ⧸ P)) :=
              Finset.injOn_of_card_image_eq (by rw [hsurj, h4, himgP])
            exact hinj (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq) hmkU
          have hsurjM : Function.Surjective (affRelK_mono_map (F := F) SR (inf_le_left : M ≤ P₁)) := by
            intro c
            refine ⟨⟨⟨c.val.val, ?_⟩, c.property⟩, rfl⟩
            rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
            rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
            have hfilt : (Finset.univ.filter fun x : SR => cosetMap SR M x = ⟨M.mkQ p, hy⟩) =
                (Finset.univ.filter fun x : SR => cosetMap SR P₁ x = ⟨P₁.mkQ p, Finset.mem_image_of_mem _ hp⟩) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cosetMap, Subtype.mk.injEq]
              constructor
              · intro h; exact (Submodule.Quotient.eq P₁).mpr ((inf_le_left : M ≤ P₁) ((Submodule.Quotient.eq M).mp h))
              · intro h1
                have hUmk : Submodule.Quotient.mk (p := U') x.val = Submodule.Quotient.mk (p := U') p :=
                  (Submodule.Quotient.eq U').mpr (hP₁_U' ((Submodule.Quotient.eq P₁).mp h1))
                have h2 := hiff P₂ hP₂ x.val x.property p hp hUmk
                exact (Submodule.Quotient.eq M).mpr ⟨(Submodule.Quotient.eq P₁).mp h1, (Submodule.Quotient.eq P₂).mp h2⟩
            change (∑ x : SR with cosetMap SR M x = ⟨M.mkQ p, hy⟩, c.val.val x) = 0
            rw [hfilt]
            have hbal := LinearMap.mem_ker.mp c.val.property
            exact congrFun hbal ⟨P₁.mkQ p, Finset.mem_image_of_mem _ hp⟩
          have hRM3 : finrank F (affRelK F SR M) = 3 := by
            rw [(LinearEquiv.ofBijective _ ⟨affRelK_mono_injective SR inf_le_left, hsurjM⟩).finrank_eq]
            exact hP₁.2.2
          have := hstep1 M hM_le hM_dim; omega
        · have h3 : (SR.image (Submodule.Quotient.mk (p := U'))).card = 3 := by omega
          have hex2 : ∃ y ∈ SR.image (Submodule.Quotient.mk (p := U')),
              (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).card = 2 := by
            by_contra hall; push Not at hall
            have hge3 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U')),
                3 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).card := fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
              have hge2 : 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := U') q = Submodule.Quotient.mk (p := U') p).card := by
                calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P₁) q = Submodule.Quotient.mk (p := P₁) p).card := hfib1 p hp
                  _ ≤ _ := Finset.card_le_card fun q hq => by
                      rcases Finset.mem_filter.mp hq with ⟨hqSR, hq1⟩
                      exact Finset.mem_filter.mpr ⟨hqSR, (Submodule.Quotient.eq U').mpr (hP₁_U' ((Submodule.Quotient.eq P₁).mp hq1))⟩
              have hne2 := hall _ hy; omega
            have hsum_P1 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U')),
                ((SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).image
                  (Submodule.Quotient.mk (p := P₁))).card = 4 := by
              rw [← himgP₁, ← Finset.card_biUnion]
              · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                constructor
                · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := U') p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
              · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                have h12 : Submodule.Quotient.mk (p := P₁) p₂ = Submodule.Quotient.mk (p := P₁) p₁ :=
                  hp₂eq.trans hp₁eq.symm
                exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                  (((Submodule.Quotient.eq U').mpr (hP₁_U' ((Submodule.Quotient.eq P₁).mp h12))).symm.trans
                    (Finset.mem_filter.mp hp₂).2))
            have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := U'))
              (t := SR.image (Submodule.Quotient.mk (p := U'))) (fun _ hp => Finset.mem_image_of_mem _ hp)
            have hex_ge2 : ∃ y ∈ SR.image (Submodule.Quotient.mk (p := U')),
                2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).image
                  (Submodule.Quotient.mk (p := P₁))).card := by
              by_contra h1; push Not at h1
              have hle3 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U')),
                  ((SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).image (Submodule.Quotient.mk (p := P₁))).card ≤ 3 := by
                calc _ ≤ ∑ _ ∈ SR.image (Submodule.Quotient.mk (p := U')), 1 :=
                      Finset.sum_le_sum fun y hy => by have := h1 y hy; omega
                  _ = 3 := by rw [Finset.sum_const, smul_eq_mul, h3, mul_one]
              omega
            rcases hex_ge2 with ⟨y₀, hy₀, h2P1⟩
            have hy0_ge4 : 4 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀).card := by
              have hsum0 := Finset.card_eq_sum_card_fiberwise
                (s := SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀)
                (f := Submodule.Quotient.mk (p := P₁))
                (t := (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀).image (Submodule.Quotient.mk (p := P₁)))
                (fun _ hp => Finset.mem_image_of_mem _ hp)
              have hge : 2 * ((SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀).image (Submodule.Quotient.mk (p := P₁))).card ≤
                  (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀).card := by
                rw [hsum0]
                calc 2 * _ = ∑ _ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₀).image (Submodule.Quotient.mk (p := P₁)), 2 := by
                      rw [Finset.sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := Finset.sum_le_sum fun z hz => by
                      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
                      rcases Finset.mem_filter.mp hp with ⟨hpSR, hpU⟩
                      calc 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P₁) q = Submodule.Quotient.mk (p := P₁) p).card := hfib1 p hpSR
                        _ ≤ _ := Finset.card_le_card fun q hq => by
                            rcases Finset.mem_filter.mp hq with ⟨hqSR, hq1⟩
                            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqSR,
                              ((Submodule.Quotient.eq U').mpr (hP₁_U' ((Submodule.Quotient.eq P₁).mp hq1))).trans hpU⟩, hq1⟩
              omega
            have hadd := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := U')))
              (fun y => (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).card) hy₀
            have hrest : 3 * ((SR.image (Submodule.Quotient.mk (p := U'))).erase y₀).card ≤
                ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U'))).erase y₀,
                  (SR.filter fun p => Submodule.Quotient.mk (p := U') p = y).card := by
              calc 3 * _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := U'))).erase y₀, 3 := by
                    rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun y hy => hge3 y (Finset.mem_of_mem_erase hy)
            have hc : ((SR.image (Submodule.Quotient.mk (p := U'))).erase y₀).card = 2 := by
              rw [Finset.card_erase_of_mem hy₀, h3]
            omega
          rcases hex2 with ⟨y₂, _, hC2⟩
          rcases Finset.card_eq_two.mp hC2 with ⟨a, b, hab, hCab⟩
          have haSR : a ∈ SR := (Finset.mem_filter.mp (hCab.symm ▸ Finset.mem_insert_self a {b})).1
          have hbSR : b ∈ SR := (Finset.mem_filter.mp (hCab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
          refine ⟨F ∙ (a - b), Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨a, haSR, b, hbSR, rfl⟩)),
            finrank_span_singleton (sub_ne_zero.mpr hab), fun P hP => ?_⟩
          rw [Submodule.span_le, Set.singleton_subset_iff]
          obtain ⟨_, hfibP⟩ := hstep2 P hP.1 hP.2.1 hP.2.2
          have hPU' : P ≤ U' := le_inf (hU_le P hP) hP.1
          obtain ⟨q, hq, hqa⟩ := Finset.exists_mem_ne (by have := hfibP a haSR; omega : 1 < (SR.filter fun r => Submodule.Quotient.mk (p := P) r = Submodule.Quotient.mk (p := P) a).card) a
          rcases Finset.mem_filter.mp hq with ⟨hqSR, hqP⟩
          have hqU : q ∈ SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₂ := by
            have haU : Submodule.Quotient.mk (p := U') a = y₂ :=
              (Finset.mem_filter.mp (show a ∈ SR.filter fun p => Submodule.Quotient.mk (p := U') p = y₂ from
                hCab.symm ▸ Finset.mem_insert_self a {b})).2
            exact Finset.mem_filter.mpr ⟨hqSR, ((Submodule.Quotient.eq U').mpr (hPU' ((Submodule.Quotient.eq P).mp hqP))).trans haU⟩
          rw [hCab, Finset.mem_insert, Finset.mem_singleton] at hqU
          rcases hqU with hqa' | hqb'
          · exact absurd hqa' hqa
          · subst hqb'
            have hba : q - a ∈ P := (Submodule.Quotient.eq P).mp hqP
            show a - q ∈ P
            have hneg := P.neg_mem hba
            rwa [neg_sub] at hneg
      · push Not at hcard
        by_cases hne : B₂.Nonempty
        · rcases hne with ⟨P₀, hP₀⟩
          haveI : Nontrivial ↥P₀ := (Module.finrank_pos_iff (R := F)).mp (by have := hP₀.2.1; omega)
          obtain ⟨v, hv⟩ := exists_ne (0 : P₀)
          refine ⟨F ∙ (v : V), le_trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)) hP₀.1,
            finrank_span_singleton (fun h => hv (Subtype.ext h)), fun P hP => ?_⟩
          rw [← hcard P₀ hP₀ P hP]
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)
        · have hW5 : finrank F W = 5 := hdW
          haveI : Nontrivial ↥W := (Module.finrank_pos_iff (R := F)).mp (by omega)
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          exact ⟨F ∙ (v : V), Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property),
            finrank_span_singleton (fun h => hv (Subtype.ext h)), fun P hP => absurd ⟨P, hP⟩ hne⟩
  -- Step 6: Dual certificate μ_W = 1, μ_L = 1 (cost 5 + 1 = 6)
  have hexL : ∃ L : Submodule F V, L ≤ W ∧ finrank F L = 1 ∧
      (∀ L₁ : Submodule F V, L₁ ≤ W → finrank F L₁ = 1 → finrank F (affRelK F SR L₁) = 2 → L₁ = L) ∧
      (∀ P ∈ B₂, L ≤ P) := by
    by_cases hB₁ : ∃ L₀ : Submodule F V, L₀ ≤ W ∧ finrank F L₀ = 1 ∧ finrank F (affRelK F SR L₀) = 2
    · rcases hB₁ with ⟨L₀, hL₀_le, hL₀_dim, hRL₀⟩
      exact ⟨L₀, hL₀_le, hL₀_dim,
        fun L₁ h1 hd1 hR1 => hstep3 L₁ L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀,
        fun P hP => hstep4 L₀ P hL₀_le hP.1 hL₀_dim hP.2.1 hRL₀ hP.2.2⟩
    · push Not at hB₁
      rcases hB₂_common with ⟨L, hL_le, hL_dim, hL_B₂⟩
      exact ⟨L, hL_le, hL_dim, fun L₁ h1 hd1 hR1 => absurd hR1 (hB₁ L₁ h1 hd1), hL_B₂⟩
  rcases hexL with ⟨L, hL_le, hL_dim, hL_B₁, hL_B₂⟩
  refine cblInf_le_of_two_weights_on_W S hSne 6 W L 1 1 le_rfl hL_le
    (by norm_num) (by norm_num) ?_ ?_
  · have hW5 : (finrank F W : ℝ) = 5 := by exact_mod_cast hdW
    have hL1 : (finrank F L : ℝ) = 1 := by exact_mod_cast hL_dim
    linarith
  · intro K' hK'
    rw [inf_eq_left.mpr hK']
    by_cases h0 : finrank F K' = 0
    · rw [Submodule.finrank_eq_zero.mp h0, finrank_affRelK_bot]; simp
    · by_cases h1 : finrank F K' = 1
      · have hle2 := hstep1 K' hK' h1
        by_cases hR2 : finrank F (affRelK F SR K') = 2
        · have hKL : K' = L := hL_B₁ K' hK' h1 hR2
          subst hKL; rw [inf_idem, hL_dim, hR2]; norm_num
        · have hle1 : (finrank F (affRelK F SR K') : ℝ) ≤ 1 := by
            have : finrank F (affRelK F SR K') ≤ 1 := by dsimp [SR] at *; omega
            exact_mod_cast this
          have hK1 : (finrank F K' : ℝ) = 1 := by exact_mod_cast h1
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
          linarith
      · by_cases h2 : finrank F K' = 2
        · by_cases hR3 : finrank F (affRelK F SR K') = 3
          · have hLP : L ≤ K' := hL_B₂ K' ⟨hK', h2, hR3⟩
            rw [inf_eq_right.mpr hLP, hL_dim, h2, hR3]; norm_num
          · have hle2 : (finrank F (affRelK F SR K') : ℝ) ≤ 2 := by
              have := finrank_affRelK_le_three hr K'
              have : finrank F (affRelK F SR K') ≤ 2 := by dsimp [SR] at *; omega
              exact_mod_cast this
            have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
            have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
            linarith
        · have hK3 : (3 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 3 ≤ finrank F K')
          have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
          linarith

end R3Case5

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
