import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3Cases

/-!
# Affine-Redundancy Dual Theorem for `r = 3`: `d_W = 4` (Appendix A.2) and Combined Theorem

This file proves the `d_W = 4` (`|S_R| = 8`) case of Theorem 3(1) and combines all cases
`d_W ∈ {0, 1, 2, 3, 4, 5}` into `theorem_redundancy_dual_r3`.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open scoped BigOperators Classical
open Module

noncomputable section

section R3Case4

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Helper: given a subspace `A ≤ W` with `finrank F A < finrank F W`, there exists `B` with
`A ≤ B ≤ W` and `finrank F B = finrank F A + 1`. -/
private lemma exists_sup_one_dim {A W : Submodule F V} (hAW : A ≤ W)
    (hlt : finrank F A < finrank F W) :
    ∃ B : Submodule F V, A ≤ B ∧ B ≤ W ∧ finrank F B = finrank F A + 1 := by
  have hne : A ≠ W := fun h => by subst h; omega
  have hex : ∃ v ∈ W, v ∉ A := by
    by_contra hall; push Not at hall
    exact hne (le_antisymm hAW hall)
  rcases hex with ⟨v, hvW, hvA⟩
  have hv0 : v ≠ 0 := fun h => hvA (h ▸ A.zero_mem)
  let L := F ∙ v
  have hL_dim : finrank F L = 1 := finrank_span_singleton hv0
  have hdisj : A ⊓ L = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hvA
      have h1 : c⁻¹ • (c • v) ∈ A := A.smul_mem c⁻¹ hx.1
      rwa [inv_smul_smul₀ hc] at h1
  refine ⟨A ⊔ L, le_sup_left, sup_le hAW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)), ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq A L
  rw [hdisj, finrank_bot] at h; omega

/-- Helper for `d_W = 4`, Subcase 1: some 1D line `L ≤ W` has `dim R_L = 3`. -/
private lemma r3_dW_eq_4_subcase1 {S : Finset V} (hSne : S.Nonempty)
    (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4)
    (L : Submodule F V) (hL_le : L ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hL_dim : finrank F L = 1)
    (hRL : finrank F (affRelK F (relSupportUnion (F := F) S) L) = 3) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR8 : SR.card = 8 := by dsimp [SR]; omega
  have hfibL : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p).card :=
    all_fibers_ge_two_of_full_affRelK (by rw [hR_SR]; exact hRL)
  have himgL_le4 : (SR.image (Submodule.Quotient.mk (p := L))).card ≤ 4 := by
    have := image_mkQ_card_le_half hfibL; omega
  have himgL_ge4 : 4 ≤ (SR.image (Submodule.Quotient.mk (p := L))).card := by
    have h := image_mkQ_card_ge_affDim_sub hSR_ne L
    rw [inf_eq_left.mpr hL_le, hL_dim] at h; dsimp [SR, W] at *; omega
  have himgL_eq4 : (SR.image (Submodule.Quotient.mk (p := L))).card = 4 := by omega
  -- All 4 L-cosets have size exactly 2
  have hfibL_eq2 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := L)),
      (SR.filter fun q => Submodule.Quotient.mk (p := L) q = y).card = 2 := by
    intro y hy
    have hge2 : 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = y).card := by
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact hfibL p hp
    have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := L))
      (t := SR.image (Submodule.Quotient.mk (p := L))) (fun _ hp => Finset.mem_image_of_mem _ hp)
    have hadd := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := L)))
      (fun z => (SR.filter fun q => Submodule.Quotient.mk (p := L) q = z).card) hy
    have hrest : 2 * ((SR.image (Submodule.Quotient.mk (p := L))).erase y).card ≤
        ∑ z ∈ (SR.image (Submodule.Quotient.mk (p := L))).erase y,
          (SR.filter fun q => Submodule.Quotient.mk (p := L) q = z).card := by
      calc 2 * _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := L))).erase y, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun z hz => by
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨p, hp, rfl⟩
            exact hfibL p hp
    have hc : ((SR.image (Submodule.Quotient.mk (p := L))).erase y).card = 3 := by
      rw [Finset.card_erase_of_mem hy, himgL_eq4]
    omega
  -- Key 1D bound: every 1D K' ≠ L has dim R_{K'} ≤ 1
  have h1D_ne : ∀ K' : Submodule F V, K' ≤ W → finrank F K' = 1 → K' ≠ L →
      finrank F (affRelK F SR K') ≤ 1 := by
    intro K' hK' hK'_dim hKL
    have hdisj : K' ⊓ L = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(K' ⊓ L) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(K' ⊓ L) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
      have h1 := Submodule.finrank_mono (inf_le_left : K' ⊓ L ≤ K')
      have h2 := Submodule.finrank_mono (inf_le_right : K' ⊓ L ≤ L)
      exact hKL ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
    let U := K' ⊔ L
    have hU_le : U ≤ W := sup_le hK' hL_le
    have hU_dim : finrank F U = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K' L
      rw [hdisj, finrank_bot] at h; dsimp [U]; omega
    have himgU_ge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := U))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne U
      rw [inf_eq_left.mpr hU_le, hU_dim] at h; dsimp [SR, W] at *; omega
    have hsum := deltaInf_eq_sum_over_cosets SR (le_sup_left : K' ≤ U)
    have hsum_L : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
        ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
          (Submodule.Quotient.mk (p := L))).card = 4 := by
      rw [← himgL_eq4, ← Finset.card_biUnion]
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
        have hsum_erase : ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀,
            ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
              (Submodule.Quotient.mk (p := L))).card =
            4 - ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
              (Submodule.Quotient.mk (p := L))).card := by
          have := Finset.add_sum_erase (SR.image (Submodule.Quotient.mk (p := U)))
            (fun y => ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image (Submodule.Quotient.mk (p := L))).card) hy₀
          omega
        have herase_ge2 : 2 ≤ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).card := by
          rw [Finset.card_erase_of_mem hy₀]; omega
        have hsum_ge_card : ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).card ≤
            ∑ y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀,
              ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
                (Submodule.Quotient.mk (p := L))).card := by
          calc _ = ∑ _ ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀, 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ _ := Finset.sum_le_sum fun y hy => hpos_L y (Finset.mem_of_mem_erase hy)
        have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀).image
            (Submodule.Quotient.mk (p := L))).card = 2 := by omega
        have hrest_eq1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := U)), y ≠ y₀ →
            ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = y).image
              (Submodule.Quotient.mk (p := L))).card = 1 := by
          intro y hy hne
          have hy' : y ∈ (SR.image (Submodule.Quotient.mk (p := U))).erase y₀ := Finset.mem_erase.mpr ⟨hne, hy⟩
          have h1 := hpos_L y hy
          have hadd := Finset.add_sum_erase ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀)
            (fun z => ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := L))).card) hy'
          have hrem : (((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y).card ≤
              ∑ z ∈ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y,
                ((SR.filter fun p => Submodule.Quotient.mk (p := U) p = z).image (Submodule.Quotient.mk (p := L))).card := by
            calc _ = ∑ _ ∈ ((SR.image (Submodule.Quotient.mk (p := U))).erase y₀).erase y, 1 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_one]
              _ ≤ _ := Finset.sum_le_sum fun z hz => hpos_L z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
          have hc := Finset.card_erase_of_mem hy'
          omega
        rw [Finset.sum_eq_single y₀]
        · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
          have hmin := deltaInf_le_min_of_two_cosets hdisj z₁ z₂ hzne (by rw [hzimg])
          let C₀ := SR.filter fun p => Submodule.Quotient.mk (p := U) p = y₀
          have hz1_le2 : (C₀.filter fun p => Submodule.Quotient.mk (p := L) p = z₁).card ≤ 2 := by
            by_cases hm : z₁ ∈ SR.image (Submodule.Quotient.mk (p := L))
            · calc _ ≤ (SR.filter fun p => Submodule.Quotient.mk (p := L) p = z₁).card :=
                    Finset.card_le_card fun p hp => by
                      rcases Finset.mem_filter.mp hp with ⟨hp0, hpL⟩
                      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp0).1, hpL⟩
                _ = 2 := hfibL_eq2 z₁ hm
            · have : (C₀.filter fun p => Submodule.Quotient.mk (p := L) p = z₁) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp0, hpL⟩
                exact hm (hpL ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp0).1)
              rw [this]; simp
          dsimp [C₀] at hz1_le2; omega
        · intro y hy hne; exact deltaInf_eq_zero_of_one_coset hdisj (le_of_eq (hrest_eq1 y hy hne))
        · intro hnot; exact absurd hy₀ hnot
      · push Not at hgt
        have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := U)),
            deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := U) p = y) K' = 0 :=
          Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj (by have := hgt y hy; omega)
        rw [hzero]; omega
    exact finrank_affRelK_le_one_of_deltaInf_le_two SR K' hdelta_le2
  -- Dual certificate: μ_W = 1, μ_L = 2 (cost 4 + 2 = 6)
  refine cblInf_le_of_two_weights_on_W S hSne 6 W L 1 2 le_rfl hL_le
    (by norm_num) (by norm_num) ?_ ?_
  · have hW4 : (finrank F W : ℝ) = 4 := by exact_mod_cast hdW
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
        · have hR1 : (finrank F (affRelK F SR K') : ℝ) ≤ 1 := by exact_mod_cast h1D_ne K' hK' h1 hKL
          have hK1 : (finrank F K' : ℝ) = 1 := by exact_mod_cast h1
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
          linarith
      · by_cases h2 : finrank F K' = 2
        · by_cases hKL_bot : K' ⊓ L = ⊥
          · -- 2D K' with K' ⊓ L = ⊥: show |SR mod K'| ≥ 4, so deltaInf ≤ 4, hence dim R_{K'} ≤ 2!
            let H := K' ⊔ L
            have hH_le : H ≤ W := sup_le hK' hL_le
            have hH_dim : finrank F H = 3 := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq K' L
              rw [hKL_bot, finrank_bot] at h; dsimp [H]; omega
            have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H))).card := by
              have h := image_mkQ_card_ge_affDim_sub hSR_ne H
              rw [inf_eq_left.mpr hH_le, hH_dim] at h; dsimp [SR, W] at *; omega
            -- Each H-coset C contains k L-cosets of size 2 (|C| = 2k) and each K'-coset in C has size ≤ k, so |C mod K'| ≥ 2
            have hH_ge2K : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
                2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
                  (Submodule.Quotient.mk (p := K'))).card := by
              intro y hy
              let C := SR.filter fun p => Submodule.Quotient.mk (p := H) p = y
              let k := (C.image (Submodule.Quotient.mk (p := L))).card
              have hk_pos : 1 ≤ k := by
                rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
              have hC_card : C.card = 2 * k := by
                have hsum := Finset.card_eq_sum_card_fiberwise (s := C) (f := Submodule.Quotient.mk (p := L))
                  (t := C.image (Submodule.Quotient.mk (p := L))) (fun _ hp => Finset.mem_image_of_mem _ hp)
                rw [hsum]
                have heq : ∀ z ∈ C.image (Submodule.Quotient.mk (p := L)),
                    (C.filter fun p => Submodule.Quotient.mk (p := L) p = z).card = 2 := by
                  intro z hz
                  rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
                  rcases Finset.mem_filter.mp hp with ⟨hpSR, hpH⟩
                  have hf : (C.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p) =
                      (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p) := by
                    ext q; simp only [C, Finset.mem_filter]
                    constructor
                    · rintro ⟨⟨hqSR, _⟩, hqL⟩; exact ⟨hqSR, hqL⟩
                    · rintro ⟨hqSR, hqL⟩
                      exact ⟨⟨hqSR, ((Submodule.Quotient.eq H).mpr ((le_sup_right : L ≤ H) ((Submodule.Quotient.eq L).mp hqL))).trans hpH⟩, hqL⟩
                  rw [hf]; exact hfibL_eq2 _ (Finset.mem_image_of_mem _ hpSR)
                rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
              -- Each K'-coset in C has size ≤ k (since K' ⊓ L = ⊥, it injects into C.image L.mkQ)
              have hK_le : ∀ z ∈ C.image (Submodule.Quotient.mk (p := K')),
                  (C.filter fun p => Submodule.Quotient.mk (p := K') p = z).card ≤ k := fun z _ => by
                have hinj : Set.InjOn (Submodule.Quotient.mk (p := L))
                    ((C.filter fun p => Submodule.Quotient.mk (p := K') p = z) : Set V) := by
                  intro a ha b hb hab
                  have hL : a - b ∈ L := (Submodule.Quotient.eq L).mp hab
                  have hK : a - b ∈ K' := (Submodule.Quotient.eq K').mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
                  have h0 : a - b ∈ K' ⊓ L := ⟨hK, hL⟩
                  rw [hKL_bot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
                rw [← Finset.card_image_of_injOn hinj]
                exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
              have hsumK := Finset.card_eq_sum_card_fiberwise (s := C) (f := Submodule.Quotient.mk (p := K'))
                (t := C.image (Submodule.Quotient.mk (p := K'))) (fun _ hp => Finset.mem_image_of_mem _ hp)
              have hle := Finset.sum_le_sum hK_le
              simp only [Finset.sum_const, smul_eq_mul] at hle
              nlinarith
            have himgK_ge4 : 4 ≤ (SR.image (Submodule.Quotient.mk (p := K'))).card := by
              have hbi : (SR.image (Submodule.Quotient.mk (p := K'))).card =
                  ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
                    ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := K'))).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                  constructor
                  · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
                  · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                  rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                  rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                  have h12 : Submodule.Quotient.mk (p := K') p₂ = Submodule.Quotient.mk (p := K') p₁ :=
                    hp₂eq.trans hp₁eq.symm
                  exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                    (((Submodule.Quotient.eq H).mpr ((le_sup_left : K' ≤ H) ((Submodule.Quotient.eq K').mp h12))).symm.trans
                      (Finset.mem_filter.mp hp₂).2))
              rw [hbi]
              have hge := Finset.sum_le_sum hH_ge2K
              simp only [Finset.sum_const, smul_eq_mul] at hge
              omega
            have hdelta_le4 : deltaInf SR K' ≤ 4 := by rw [deltaInf_eq_card_sub_mk]; omega
            have hR_le2 : finrank F (affRelK F SR K') ≤ 2 := by
              by_contra hgt; push Not at hgt
              have hR3 : finrank F (affRelK F SR K') = 3 := by
                have := finrank_affRelK_le_three hr K'; dsimp [SR] at *; omega
              have hid := (lemma_rank_nullity_identity (F := F) SR K').2.1
              have him_le1 : finrank F (LinearMap.range (phiK F SR K')) ≤ 1 := by omega
              obtain ⟨K'', hK''_le, hK''_dim, hK''_R⟩ :=
                exists_line_same_affRelK_of_im_le_one SR K' him_le1 (by omega)
              have hK''_ne : K'' ≠ L := fun h => by
                subst h
                have hmem : K'' ≤ K' ⊓ K'' := le_inf hK''_le le_rfl
                rw [hKL_bot] at hmem
                have := Submodule.finrank_mono hmem; rw [finrank_bot] at this; omega
              have := h1D_ne K'' (le_trans hK''_le hK') hK''_dim hK''_ne
              omega
            have hR2 : (finrank F (affRelK F SR K') : ℝ) ≤ 2 := by exact_mod_cast hR_le2
            have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
            have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
            linarith
          · haveI : Nontrivial ↥(K' ⊓ L) := Submodule.nontrivial_iff_ne_bot.mpr hKL_bot
            have hpos : 1 ≤ finrank F ↥(K' ⊓ L) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
            have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
            have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
            have hI1 : (1 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := by exact_mod_cast hpos
            linarith
        · have hK3 : (3 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 3 ≤ finrank F K')
          have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ L) : ℝ) := Nat.cast_nonneg _
          linarith

/-- Helper for `d_W = 4`, Subcase 2: given a 2D subspace `U ≤ W` containing every 1D bad line
and meeting every 2D bad plane nontrivially, `μ_W = 1, μ_U = 1` (cost `6`) certifies `CBLInf ≤ d₀ + 6`. -/
private lemma r3_dW_eq_4_of_covering_plane {S : Finset V} (hSne : S.Nonempty)
    (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4)
    (hno1D : ∀ L : Submodule F V, L ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F L = 1 → finrank F (affRelK F (relSupportUnion (F := F) S) L) ≤ 2)
    (U : Submodule F V) (hU_le : U ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hU_dim : finrank F U = 2)
    (hU_B1 : ∀ L : Submodule F V, L ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F L = 1 → finrank F (affRelK F (relSupportUnion (F := F) S) L) = 2 → L ≤ U)
    (hU_B2 : ∀ P : Submodule F V, P ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F P = 2 → finrank F (affRelK F (relSupportUnion (F := F) S) P) = 3 → 1 ≤ finrank F ↥(P ⊓ U)) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  refine cblInf_le_of_two_weights_on_W S hSne 6 W U 1 1 le_rfl hU_le
    (by norm_num) (by norm_num) ?_ ?_
  · have hW4 : (finrank F W : ℝ) = 4 := by exact_mod_cast hdW
    have hU2 : (finrank F U : ℝ) = 2 := by exact_mod_cast hU_dim
    linarith
  · intro K' hK'
    rw [inf_eq_left.mpr hK']
    by_cases h0 : finrank F K' = 0
    · rw [Submodule.finrank_eq_zero.mp h0, finrank_affRelK_bot]; simp
    · by_cases h1 : finrank F K' = 1
      · have hle2 := hno1D K' hK' h1
        by_cases hR2 : finrank F (affRelK F SR K') = 2
        · have hKU : K' ≤ U := hU_B1 K' hK' h1 hR2
          rw [inf_eq_left.mpr hKU, h1, hR2]; norm_num
        · have hle1 : (finrank F (affRelK F SR K') : ℝ) ≤ 1 := by
            have : finrank F (affRelK F SR K') ≤ 1 := by dsimp [SR] at *; omega
            exact_mod_cast this
          have hK1 : (finrank F K' : ℝ) = 1 := by exact_mod_cast h1
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ U) : ℝ) := Nat.cast_nonneg _
          linarith
      · by_cases h2 : finrank F K' = 2
        · by_cases hR3 : finrank F (affRelK F SR K') = 3
          · have hI := hU_B2 K' hK' h2 hR3
            have hI1 : (1 : ℝ) ≤ (finrank F ↥(K' ⊓ U) : ℝ) := by exact_mod_cast hI
            have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
            have hR3' : (finrank F (affRelK F SR K') : ℝ) = 3 := by exact_mod_cast hR3
            linarith
          · have hle2 : (finrank F (affRelK F SR K') : ℝ) ≤ 2 := by
              have := finrank_affRelK_le_three hr K'
              have : finrank F (affRelK F SR K') ≤ 2 := by dsimp [SR] at *; omega
              exact_mod_cast this
            have hK2 : (finrank F K' : ℝ) = 2 := by exact_mod_cast h2
            have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ U) : ℝ) := Nat.cast_nonneg _
            linarith
        · have hK3 : (3 : ℝ) ≤ (finrank F K' : ℝ) := by exact_mod_cast (by omega : 3 ≤ finrank F K')
          have hR3 : (finrank F (affRelK F SR K') : ℝ) ≤ 3 := by exact_mod_cast finrank_affRelK_le_three hr K'
          have hnn : (0 : ℝ) ≤ (finrank F ↥(K' ⊓ U) : ℝ) := Nat.cast_nonneg _
          linarith

/-- Helper for `d_W = 4`, Subcase 2: every 2D bad plane `P ∈ B₂` has `|SR mod P| = 3` and all fibers ≥ 2. -/
private lemma r3_dW_eq_4_B2_card3 {S : Finset V} (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4)
    (hno1D : ∀ L : Submodule F V, L ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F L = 1 → finrank F (affRelK F (relSupportUnion (F := F) S) L) ≤ 2)
    {P : Submodule F V} (hP_le : P ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hP_dim : finrank F P = 2)
    (hRP : finrank F (affRelK F (relSupportUnion (F := F) S) P) = 3) :
    ((relSupportUnion (F := F) S).image (Submodule.Quotient.mk (p := P))).card = 3 ∧
    (∀ p ∈ relSupportUnion (F := F) S,
      2 ≤ ((relSupportUnion (F := F) S).filter fun q => Submodule.Quotient.mk (p := P) q = Submodule.Quotient.mk (p := P) p).card) := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR8 : SR.card = 8 := by dsimp [SR]; omega
  have hfibP : ∀ p ∈ SR, 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := P) q = Submodule.Quotient.mk (p := P) p).card :=
    all_fibers_ge_two_of_full_affRelK (by rw [hR_SR]; exact hRP)
  have hle4 : (SR.image (Submodule.Quotient.mk (p := P))).card ≤ 4 := by
    have := image_mkQ_card_le_half hfibP; omega
  have hge3 : 3 ≤ (SR.image (Submodule.Quotient.mk (p := P))).card := by
    have h := image_mkQ_card_ge_affDim_sub hSR_ne P
    rw [inf_eq_left.mpr hP_le, hP_dim] at h; dsimp [SR, W] at *; omega
  have hne4 : (SR.image (Submodule.Quotient.mk (p := P))).card ≠ 4 := fun h4 => by
    have hdelta4 : deltaInf SR P = 4 := by rw [deltaInf_eq_card_sub_mk]; omega
    have hid := (lemma_rank_nullity_identity (F := F) SR P).2.1
    have hRP' : finrank F (affRelK F SR P) = 3 := hRP
    have him1 : finrank F (LinearMap.range (phiK F SR P)) ≤ 1 := by omega
    obtain ⟨L, hL_le, hL_dim, hLR⟩ := exists_line_same_affRelK_of_im_le_one SR P him1 (by omega)
    have := hno1D L (le_trans hL_le hP_le) hL_dim
    dsimp [SR] at *; omega
  exact ⟨by dsimp [SR] at *; omega, hfibP⟩

set_option maxHeartbeats 600000 in
/-- Helper for `d_W = 4`, Subcase 2a: there exist `P₁, P₂ ∈ B₂` with `P₁ ⊓ P₂ = ⊥`. -/
private lemma r3_dW_eq_4_subcase2a {S : Finset V} (hSne : S.Nonempty)
    (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4)
    (hno1D : ∀ L : Submodule F V, L ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F L = 1 → finrank F (affRelK F (relSupportUnion (F := F) S) L) ≤ 2)
    (P₁ P₂ : Submodule F V)
    (hP₁_le : P₁ ≤ affDiffSpan F (relSupportUnion (F := F) S)) (hP₁_dim : finrank F P₁ = 2)
    (hRP₁ : finrank F (affRelK F (relSupportUnion (F := F) S) P₁) = 3)
    (hP₂_le : P₂ ≤ affDiffSpan F (relSupportUnion (F := F) S)) (hP₂_dim : finrank F P₂ = 2)
    (hRP₂ : finrank F (affRelK F (relSupportUnion (F := F) S) P₂) = 3)
    (hbot : P₁ ⊓ P₂ = ⊥) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR8 : SR.card = 8 := by dsimp [SR]; omega
  obtain ⟨himg1, hfib1⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP₁_le hP₁_dim hRP₁
  obtain ⟨himg2, hfib2⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP₂_le hP₂_dim hRP₂
  -- The map φ(p) = (P₁.mkQ p, P₂.mkQ p) injects SR (size 8) into (img1 ×ˢ img2) (size 9)
  let I₁ := SR.image (Submodule.Quotient.mk (p := P₁))
  let I₂ := SR.image (Submodule.Quotient.mk (p := P₂))
  let φ : V → (V ⧸ P₁) × (V ⧸ P₂) := fun p => (Submodule.Quotient.mk (p := P₁) p, Submodule.Quotient.mk (p := P₂) p)
  have hφ_inj : Set.InjOn φ (SR : Set V) := by
    intro a _ b _ hab
    have h1 : a - b ∈ P₁ := (Submodule.Quotient.eq P₁).mp (congrArg Prod.fst hab)
    have h2 : a - b ∈ P₂ := (Submodule.Quotient.eq P₂).mp (congrArg Prod.snd hab)
    have h0 : a - b ∈ P₁ ⊓ P₂ := ⟨h1, h2⟩
    rw [hbot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
  have hφ_sub : SR.image φ ⊆ I₁ ×ˢ I₂ := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hφ_card : (SR.image φ).card = 8 := by rw [Finset.card_image_of_injOn hφ_inj, hSR8]
  have hprod_card : (I₁ ×ˢ I₂).card = 9 := by rw [Finset.card_product, himg1, himg2]
  have hsdiff_card : ((I₁ ×ˢ I₂) \ SR.image φ).card = 1 := by
    rw [Finset.card_sdiff_of_subset hφ_sub, hprod_card, hφ_card]
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨⟨x₃, y₃⟩, hmiss_eq⟩
  have hmiss_mem : (x₃, y₃) ∈ I₁ ×ˢ I₂ ∧ (x₃, y₃) ∉ SR.image φ := by
    have h := Finset.mem_sdiff.mp (hmiss_eq.symm ▸ Finset.mem_singleton_self (x₃, y₃))
    exact h
  have hx₃ : x₃ ∈ I₁ := (Finset.mem_product.mp hmiss_mem.1).1
  have hy₃ : y₃ ∈ I₂ := (Finset.mem_product.mp hmiss_mem.1).2
  have hI1_er : (I₁.erase x₃).card = 2 := by rw [Finset.card_erase_of_mem hx₃, himg1]
  have hI2_er : (I₂.erase y₃).card = 2 := by rw [Finset.card_erase_of_mem hy₃, himg2]
  rcases Finset.card_eq_two.mp hI1_er with ⟨x₁, x₂, hx12, hx_er⟩
  rcases Finset.card_eq_two.mp hI2_er with ⟨y₁, y₂, hy12, hy_er⟩
  have hx1_mem : x₁ ∈ I₁ := Finset.mem_of_mem_erase (hx_er.symm ▸ Finset.mem_insert_self x₁ {x₂})
  have hx2_mem : x₂ ∈ I₁ := Finset.mem_of_mem_erase (hx_er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
  have hx1_ne3 : x₁ ≠ x₃ := Finset.ne_of_mem_erase (hx_er.symm ▸ Finset.mem_insert_self x₁ {x₂})
  have hx2_ne3 : x₂ ≠ x₃ := Finset.ne_of_mem_erase (hx_er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
  have hy1_mem : y₁ ∈ I₂ := Finset.mem_of_mem_erase (hy_er.symm ▸ Finset.mem_insert_self y₁ {y₂})
  have hy2_mem : y₂ ∈ I₂ := Finset.mem_of_mem_erase (hy_er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
  have hy1_ne3 : y₁ ≠ y₃ := Finset.ne_of_mem_erase (hy_er.symm ▸ Finset.mem_insert_self y₁ {y₂})
  have hy2_ne3 : y₂ ≠ y₃ := Finset.ne_of_mem_erase (hy_er.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
  -- Every pair (x, y) ∈ I₁ ×ˢ I₂ other than (x₃, y₃) is hit by a point of SR
  have hhit : ∀ x ∈ I₁, ∀ y ∈ I₂, (x, y) ≠ (x₃, y₃) → ∃ p ∈ SR, φ p = (x, y) := by
    intro x hx y hy hne
    have hmem : (x, y) ∈ SR.image φ := by
      by_contra hnot
      have hs : (x, y) ∈ (I₁ ×ˢ I₂) \ SR.image φ := Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hnot⟩
      rw [hmiss_eq, Finset.mem_singleton] at hs
      exact hne hs
    exact Finset.mem_image.mp hmem
  obtain ⟨p₁₁, hp₁₁, hφ₁₁⟩ := hhit x₁ hx1_mem y₁ hy1_mem (fun h => hx1_ne3 (congrArg Prod.fst h))
  obtain ⟨p₁₂, hp₁₂, hφ₁₂⟩ := hhit x₁ hx1_mem y₂ hy2_mem (fun h => hx1_ne3 (congrArg Prod.fst h))
  obtain ⟨p₂₁, hp₂₁, hφ₂₁⟩ := hhit x₂ hx2_mem y₁ hy1_mem (fun h => hx2_ne3 (congrArg Prod.fst h))
  obtain ⟨p₂₂, hp₂₂, hφ₂₂⟩ := hhit x₂ hx2_mem y₂ hy2_mem (fun h => hx2_ne3 (congrArg Prod.fst h))
  -- v₁ := p₁₂ - p₁₁ ∈ P₁ \ {0}, v₂ := p₂₁ - p₁₁ ∈ P₂ \ {0}, L₁ := F ∙ v₁, L₂ := F ∙ v₂, U := L₁ ⊔ L₂
  let v₁ := p₁₂ - p₁₁
  let v₂ := p₂₁ - p₁₁
  have hv₁_P1 : v₁ ∈ P₁ := (Submodule.Quotient.eq P₁).mp ((congrArg Prod.fst hφ₁₂).trans (congrArg Prod.fst hφ₁₁).symm)
  have hv₂_P2 : v₂ ∈ P₂ := (Submodule.Quotient.eq P₂).mp ((congrArg Prod.snd hφ₂₁).trans (congrArg Prod.snd hφ₁₁).symm)
  have hv₁_ne : v₁ ≠ 0 := fun h => hy12.symm ((congrArg Prod.snd hφ₁₂).symm.trans (by rw [sub_eq_zero.mp h]; exact congrArg Prod.snd hφ₁₁))
  have hv₂_ne : v₂ ≠ 0 := fun h => hx12.symm ((congrArg Prod.fst hφ₂₁).symm.trans (by rw [sub_eq_zero.mp h]; exact congrArg Prod.fst hφ₁₁))
  let L₁ := F ∙ v₁
  let L₂ := F ∙ v₂
  let U := L₁ ⊔ L₂
  have hL₁_P1 : L₁ ≤ P₁ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_P1)
  have hL₂_P2 : L₂ ≤ P₂ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₂_P2)
  have hL₁_dim : finrank F L₁ = 1 := finrank_span_singleton hv₁_ne
  have hL₂_dim : finrank F L₂ = 1 := finrank_span_singleton hv₂_ne
  have hL12_disj : L₁ ⊓ L₂ = ⊥ := by
    rw [eq_bot_iff]; exact le_trans (inf_le_inf hL₁_P1 hL₂_P2) (le_of_eq hbot)
  have hU_le : U ≤ W := sup_le (le_trans hL₁_P1 hP₁_le) (le_trans hL₂_P2 hP₂_le)
  have hU_dim : finrank F U = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [hL12_disj, finrank_bot] at h; dsimp [U]; omega
  -- Key parallelogram identity: p₂₂ - p₂₁ = v₁ (hence p₂₂ - p₁₁ = v₁ + v₂ ∈ U)
  have hp22_diff : p₂₂ - p₂₁ = v₁ := by
    have h1 : (p₂₂ - p₂₁) - (p₁₂ - p₁₁) ∈ P₁ := P₁.sub_mem
      ((Submodule.Quotient.eq P₁).mp ((congrArg Prod.fst hφ₂₂).trans (congrArg Prod.fst hφ₂₁).symm)) hv₁_P1
    have h2 : (p₂₂ - p₁₂) - (p₂₁ - p₁₁) ∈ P₂ := P₂.sub_mem
      ((Submodule.Quotient.eq P₂).mp ((congrArg Prod.snd hφ₂₂).trans (congrArg Prod.snd hφ₁₂).symm)) hv₂_P2
    have h2' : (p₂₂ - p₂₁) - (p₁₂ - p₁₁) ∈ P₂ := by convert h2 using 1; abel
    have h0 : (p₂₂ - p₂₁) - v₁ ∈ P₁ ⊓ P₂ := ⟨h1, h2'⟩
    rw [hbot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
  -- Hence {p₁₁, p₁₂, p₂₁, p₂₂} are 4 distinct points in the same U-coset!
  have h4U : 4 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁₁).card := by
    have hsub : ({p₁₁, p₁₂, p₂₁, p₂₂} : Finset V) ⊆
        SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁₁ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp₁₁, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hp₁₂, (Submodule.Quotient.eq U).mpr ((le_sup_left : L₁ ≤ U) (Submodule.mem_span_singleton_self v₁))⟩
      · exact Finset.mem_filter.mpr ⟨hp₂₁, (Submodule.Quotient.eq U).mpr ((le_sup_right : L₂ ≤ U) (Submodule.mem_span_singleton_self v₂))⟩
      · refine Finset.mem_filter.mpr ⟨hp₂₂, (Submodule.Quotient.eq U).mpr ?_⟩
        have heq : p - p₁₁ = v₁ + v₂ := by
          have h' : p - p₂₁ + (p₂₁ - p₁₁) = (p₁₂ - p₁₁) + (p₂₁ - p₁₁) :=
            congrArg (· + (p₂₁ - p₁₁)) hp22_diff
          simpa [v₁, v₂, sub_add_sub_cancel] using h'
        rw [heq]
        exact U.add_mem ((le_sup_left : L₁ ≤ U) (Submodule.mem_span_singleton_self v₁))
          ((le_sup_right : L₂ ≤ U) (Submodule.mem_span_singleton_self v₂))
    have hne12 : p₁₁ ≠ p₁₂ := fun h => hv₁_ne (by dsimp [v₁]; rw [h, sub_self])
    have hne13 : p₁₁ ≠ p₂₁ := fun h => hv₂_ne (by dsimp [v₂]; rw [h, sub_self])
    have hne14 : p₁₁ ≠ p₂₂ := fun h => hx12 ((congrArg Prod.fst hφ₁₁).symm.trans (by rw [h]; exact congrArg Prod.fst hφ₂₂))
    have hne23 : p₁₂ ≠ p₂₁ := fun h => hx12 ((congrArg Prod.fst hφ₁₂).symm.trans (by rw [h]; exact congrArg Prod.fst hφ₂₁))
    have hne24 : p₁₂ ≠ p₂₂ := fun h => hx12 ((congrArg Prod.fst hφ₁₂).symm.trans (by rw [h]; exact congrArg Prod.fst hφ₂₂))
    have hne34 : p₂₁ ≠ p₂₂ := fun h => hy12 ((congrArg Prod.snd hφ₂₁).symm.trans (by rw [h]; exact congrArg Prod.snd hφ₂₂))
    have hc4 : ({p₁₁, p₁₂, p₂₁, p₂₂} : Finset V).card = 4 := by
      simp [Finset.card_insert_of_notMem, hne12, hne13, hne14, hne23, hne24, hne34]
    exact hc4 ▸ Finset.card_le_card hsub
  -- Apply r3_dW_eq_4_of_covering_plane with this U!
  refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hU_le hU_dim ?_ ?_
  · -- Show every 1D L ∈ B₁ satisfies L ≤ U (in fact L = L₁ or L = L₂)
    intro L hL_le hL_dim hRL
    by_contra hnotU
    have hL_ne1 : L ≠ L₁ := fun h => hnotU (h ▸ le_sup_left)
    have hL_ne2 : L ≠ L₂ := fun h => hnotU (h ▸ le_sup_right)
    -- Show deltaInf SR L ≤ 2, contradicting finrank (affRelK F SR L) = 2!
    have hdelta_le2 : deltaInf SR L ≤ 2 := by
      by_cases hLP1 : L ≤ P₁
      · -- L ≤ P₁, L ≠ L₁: then L ⊓ P₂ = ⊥, H := L ⊔ P₂ has dim 3, so |SR mod H| ≥ 2;
        -- since |SR mod P₂| = 3, at most one pair of P₂-cosets merges mod H.
        -- Moreover y₁ and y₂ CANNOT merge mod H (else p₁₂ - p₁₁ ∈ P₁ ∩ (L ⊔ P₂) = L, forcing L₁ = L)!
        -- So any merged pair involves y₃, which only occurs in {x₁, x₂}, giving at most 2 pairs!
        have hdisj2 : L ⊓ P₂ = ⊥ := by
          rw [eq_bot_iff]; exact le_trans (inf_le_inf_right P₂ hLP1) (le_of_eq hbot)
        let H := L ⊔ P₂
        have hH_le : H ≤ W := sup_le hL_le hP₂_le
        have hH_dim : finrank F H = 3 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq L P₂
          rw [hdisj2, finrank_bot] at h; dsimp [H]; omega
        have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H))).card := by
          have h := image_mkQ_card_ge_affDim_sub hSR_ne H
          rw [inf_eq_left.mpr hH_le, hH_dim] at h; dsimp [SR, W] at *; omega
        -- y₁ and y₂ cannot be in the same H-coset
        have hy12_neH : Submodule.Quotient.mk (p := H) p₁₂ ≠ Submodule.Quotient.mk (p := H) p₁₁ := by
          intro heq
          have hvH : v₁ ∈ L ⊔ P₂ := (Submodule.Quotient.eq H).mp heq
          rcases Submodule.mem_sup.mp hvH with ⟨a, haL, b, hbP2, hab⟩
          have hbP1 : b ∈ P₁ := by
            have : b = v₁ - a := by rw [← hab]; abel
            rw [this]; exact P₁.sub_mem hv₁_P1 (hLP1 haL)
          have hb0 : b = 0 := by
            have : b ∈ P₁ ⊓ P₂ := ⟨hbP1, hbP2⟩
            rw [hbot, Submodule.mem_bot] at this; exact this
          rw [hb0, add_zero] at hab
          have hL1_le : L₁ ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hab ▸ haL))
          exact hL_ne1 (Submodule.eq_of_le_of_finrank_eq hL1_le (by omega)).symm
        -- Decompose deltaInf SR L over H-cosets
        have hsum := deltaInf_eq_sum_over_cosets SR (le_sup_left : L ≤ H)
        have hsum_P2 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
            ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
              (Submodule.Quotient.mk (p := P₂))).card = 3 := by
          rw [← himg2, ← Finset.card_biUnion]
          · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
            · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
          · intro y₁' _ y₂' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
            rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
            have h12 : Submodule.Quotient.mk (p := P₂) p₂ = Submodule.Quotient.mk (p := P₂) p₁ := hp₂eq.trans hp₁eq.symm
            exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
              (((Submodule.Quotient.eq H).mpr ((le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp h12))).symm.trans
                (Finset.mem_filter.mp hp₂).2))
        have hpos_P2 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
            1 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
              (Submodule.Quotient.mk (p := P₂))).card := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
        rw [hsum]
        by_cases hgt : ∃ y₀ ∈ SR.image (Submodule.Quotient.mk (p := H)),
            2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂))).card
        · rcases hgt with ⟨y₀, hy₀, h2P2⟩
          obtain ⟨y', hy', hy'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.image (Submodule.Quotient.mk (p := H))).card) y₀
          have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂))).card = 2 := by
            have h1 := hpos_P2 y' hy'
            have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂))).card +
                ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y').image (Submodule.Quotient.mk (p := P₂))).card ≤ 3 := by
              rw [← hsum_P2]
              have hsub : ({y₀, y'} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
                Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy')
              calc _ = ∑ z ∈ ({y₀, y'} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P₂))).card := by
                    rw [Finset.sum_pair hy'ne.symm]
                _ ≤ _ := Finset.sum_le_sum_of_subset hsub
            omega
          have hrest1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)), y ≠ y₀ →
              ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P₂))).card = 1 := by
            intro y hy hne
            have h1 := hpos_P2 y hy
            have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂))).card +
                ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P₂))).card ≤ 3 := by
              rw [← hsum_P2]
              have hsub : ({y₀, y} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
                Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy)
              calc _ = ∑ z ∈ ({y₀, y} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P₂))).card := by
                    rw [Finset.sum_pair hne.symm]
                _ ≤ _ := Finset.sum_le_sum_of_subset hsub
            omega
          rw [Finset.sum_eq_single y₀]
          · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
            have hmin := deltaInf_le_min_of_two_cosets hdisj2 z₁ z₂ hzne (by rw [hzimg])
            -- Since y₁ and y₂ are in distinct H-cosets, one of z₁, z₂ must be y₃ (which has fiber size 2 in SR!)
            have hy3_in : y₃ ∈ ({z₁, z₂} : Finset _) := by
              by_contra hnot3
              have hsub : ({z₁, z₂} : Finset _) ⊆ I₂.erase y₃ := fun z hz => by
                have hzI : z ∈ I₂ := by
                  have hm : z ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂)) := hzimg ▸ hz
                  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
                  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
                exact Finset.mem_erase.mpr ⟨fun h => hnot3 (h ▸ hz), hzI⟩
              have heq : ({z₁, z₂} : Finset _) = I₂.erase y₃ :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hzne, hI2_er])
              rw [hy_er] at heq
              have hy1_in : y₁ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂)) := by
                rw [hzimg, heq]; exact Finset.mem_insert_self y₁ {y₂}
              have hy2_in : y₂ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₂)) := by
                rw [hzimg, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
              rcases Finset.mem_image.mp hy1_in with ⟨q₁, hq₁, hq₁y⟩
              rcases Finset.mem_image.mp hy2_in with ⟨q₂, hq₂, hq₂y⟩
              have hp11H : Submodule.Quotient.mk (p := H) p₁₁ = y₀ :=
                ((Submodule.Quotient.eq H).mpr ((le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp ((congrArg Prod.snd hφ₁₁).trans hq₁y.symm)))).trans (Finset.mem_filter.mp hq₁).2
              have hp12H : Submodule.Quotient.mk (p := H) p₁₂ = y₀ :=
                ((Submodule.Quotient.eq H).mpr ((le_sup_right : P₂ ≤ H) ((Submodule.Quotient.eq P₂).mp ((congrArg Prod.snd hφ₁₂).trans hq₂y.symm)))).trans (Finset.mem_filter.mp hq₂).2
              exact hy12_neH (hp12H.trans hp11H.symm)
            have hy3_card : (SR.filter fun p => Submodule.Quotient.mk (p := P₂) p = y₃).card ≤ 2 := by
              have hsub : (SR.filter fun p => Submodule.Quotient.mk (p := P₂) p = y₃).image (Submodule.Quotient.mk (p := P₁)) ⊆ I₁.erase x₃ := by
                intro x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
                rcases Finset.mem_filter.mp hp with ⟨hpSR, hp2⟩
                refine Finset.mem_erase.mpr ⟨fun h => hmiss_mem.2 (Finset.mem_image.mpr ⟨p, hpSR, Prod.ext h hp2⟩),
                  Finset.mem_image_of_mem _ hpSR⟩
              have hinj : Set.InjOn (Submodule.Quotient.mk (p := P₁))
                  ((SR.filter fun p => Submodule.Quotient.mk (p := P₂) p = y₃) : Set V) := by
                intro a ha b hb hab
                exact hφ_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
                  (Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
              rw [← Finset.card_image_of_injOn hinj]
              exact le_trans (Finset.card_le_card hsub) (le_of_eq hI1_er)
            rcases Finset.mem_insert.mp hy3_in with h1 | h2
            · subst h1
              have hle : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P₂) p = y₃).card ≤ 2 :=
                le_trans (Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩) hy3_card
              omega
            · have hz2 : y₃ = z₂ := Finset.mem_singleton.mp h2; subst hz2
              have hle : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P₂) p = y₃).card ≤ 2 :=
                le_trans (Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩) hy3_card
              omega
          · intro y hy hne; exact deltaInf_eq_zero_of_one_coset hdisj2 (le_of_eq (hrest1 y hy hne))
          · intro hnot; exact absurd hy₀ hnot
        · push Not at hgt
          have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
              deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y) L = 0 :=
            Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj2 (by have := hgt y hy; omega)
          rw [hzero]; omega
      · by_cases hLP2 : L ≤ P₂
        · -- Symmetric case: L ≤ P₂, L ≠ L₂
          have hdisj1 : L ⊓ P₁ = ⊥ := by
            rw [eq_bot_iff]; exact le_trans (inf_le_inf_right P₁ hLP2) (by rw [inf_comm]; exact le_of_eq hbot)
          let H := L ⊔ P₁
          have hH_le : H ≤ W := sup_le hL_le hP₁_le
          have hH_dim : finrank F H = 3 := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq L P₁
            rw [hdisj1, finrank_bot] at h; dsimp [H]; omega
          have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H))).card := by
            have h := image_mkQ_card_ge_affDim_sub hSR_ne H
            rw [inf_eq_left.mpr hH_le, hH_dim] at h; dsimp [SR, W] at *; omega
          have hx12_neH : Submodule.Quotient.mk (p := H) p₂₁ ≠ Submodule.Quotient.mk (p := H) p₁₁ := by
            intro heq
            have hvH : v₂ ∈ L ⊔ P₁ := (Submodule.Quotient.eq H).mp heq
            rcases Submodule.mem_sup.mp hvH with ⟨a, haL, b, hbP1, hab⟩
            have hbP2 : b ∈ P₂ := by
              have : b = v₂ - a := by rw [← hab]; abel
              rw [this]; exact P₂.sub_mem hv₂_P2 (hLP2 haL)
            have hb0 : b = 0 := by
              have : b ∈ P₁ ⊓ P₂ := ⟨hbP1, hbP2⟩
              rw [hbot, Submodule.mem_bot] at this; exact this
            rw [hb0, add_zero] at hab
            have hL2_le : L₂ ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hab ▸ haL))
            exact hL_ne2 (Submodule.eq_of_le_of_finrank_eq hL2_le (by omega)).symm
          have hsum := deltaInf_eq_sum_over_cosets SR (le_sup_left : L ≤ H)
          have hsum_P1 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
              ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
                (Submodule.Quotient.mk (p := P₁))).card = 3 := by
            rw [← himg1, ← Finset.card_biUnion]
            · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
              · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
            · intro y₁' _ y₂' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
              rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
              rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
              have h12 : Submodule.Quotient.mk (p := P₁) p₂ = Submodule.Quotient.mk (p := P₁) p₁ := hp₂eq.trans hp₁eq.symm
              exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                (((Submodule.Quotient.eq H).mpr ((le_sup_right : P₁ ≤ H) ((Submodule.Quotient.eq P₁).mp h12))).symm.trans
                  (Finset.mem_filter.mp hp₂).2))
          have hpos_P1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
              1 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
                (Submodule.Quotient.mk (p := P₁))).card := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
            exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
          rw [hsum]
          by_cases hgt : ∃ y₀ ∈ SR.image (Submodule.Quotient.mk (p := H)),
              2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁))).card
          · rcases hgt with ⟨y₀, hy₀, h2P1⟩
            obtain ⟨y', hy', hy'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.image (Submodule.Quotient.mk (p := H))).card) y₀
            have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁))).card = 2 := by
              have h1 := hpos_P1 y' hy'
              have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁))).card +
                  ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y').image (Submodule.Quotient.mk (p := P₁))).card ≤ 3 := by
                rw [← hsum_P1]
                have hsub : ({y₀, y'} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
                  Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy')
                calc _ = ∑ z ∈ ({y₀, y'} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P₁))).card := by
                      rw [Finset.sum_pair hy'ne.symm]
                  _ ≤ _ := Finset.sum_le_sum_of_subset hsub
              omega
            have hrest1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)), y ≠ y₀ →
                ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P₁))).card = 1 := by
              intro y hy hne
              have h1 := hpos_P1 y hy
              have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁))).card +
                  ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P₁))).card ≤ 3 := by
                rw [← hsum_P1]
                have hsub : ({y₀, y} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
                  Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy)
                calc _ = ∑ z ∈ ({y₀, y} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P₁))).card := by
                      rw [Finset.sum_pair hne.symm]
                  _ ≤ _ := Finset.sum_le_sum_of_subset hsub
              omega
            rw [Finset.sum_eq_single y₀]
            · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
              have hmin := deltaInf_le_min_of_two_cosets hdisj1 z₁ z₂ hzne (by rw [hzimg])
              have hx3_in : x₃ ∈ ({z₁, z₂} : Finset _) := by
                by_contra hnot3
                have hsub : ({z₁, z₂} : Finset _) ⊆ I₁.erase x₃ := fun z hz => by
                  have hzI : z ∈ I₁ := by
                    have hm : z ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁)) := hzimg ▸ hz
                    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
                    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
                  exact Finset.mem_erase.mpr ⟨fun h => hnot3 (h ▸ hz), hzI⟩
                have heq : ({z₁, z₂} : Finset _) = I₁.erase x₃ :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hzne, hI1_er])
                rw [hx_er] at heq
                have hx1_in : x₁ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁)) := by
                  rw [hzimg, heq]; exact Finset.mem_insert_self x₁ {x₂}
                have hx2_in : x₂ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P₁)) := by
                  rw [hzimg, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂)
                rcases Finset.mem_image.mp hx1_in with ⟨q₁, hq₁, hq₁x⟩
                rcases Finset.mem_image.mp hx2_in with ⟨q₂, hq₂, hq₂x⟩
                have hp11H : Submodule.Quotient.mk (p := H) p₁₁ = y₀ :=
                  ((Submodule.Quotient.eq H).mpr ((le_sup_right : P₁ ≤ H) ((Submodule.Quotient.eq P₁).mp ((congrArg Prod.fst hφ₁₁).trans hq₁x.symm)))).trans (Finset.mem_filter.mp hq₁).2
                have hp21H : Submodule.Quotient.mk (p := H) p₂₁ = y₀ :=
                  ((Submodule.Quotient.eq H).mpr ((le_sup_right : P₁ ≤ H) ((Submodule.Quotient.eq P₁).mp ((congrArg Prod.fst hφ₂₁).trans hq₂x.symm)))).trans (Finset.mem_filter.mp hq₂).2
                exact hx12_neH (hp21H.trans hp11H.symm)
              have hx3_card : (SR.filter fun p => Submodule.Quotient.mk (p := P₁) p = x₃).card ≤ 2 := by
                have hsub : (SR.filter fun p => Submodule.Quotient.mk (p := P₁) p = x₃).image (Submodule.Quotient.mk (p := P₂)) ⊆ I₂.erase y₃ := by
                  intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                  rcases Finset.mem_filter.mp hp with ⟨hpSR, hp1⟩
                  refine Finset.mem_erase.mpr ⟨fun h => hmiss_mem.2 (Finset.mem_image.mpr ⟨p, hpSR, Prod.ext hp1 h⟩),
                    Finset.mem_image_of_mem _ hpSR⟩
                have hinj : Set.InjOn (Submodule.Quotient.mk (p := P₂))
                    ((SR.filter fun p => Submodule.Quotient.mk (p := P₁) p = x₃) : Set V) := by
                  intro a ha b hb hab
                  exact hφ_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
                    (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)
                rw [← Finset.card_image_of_injOn hinj]
                exact le_trans (Finset.card_le_card hsub) (le_of_eq hI2_er)
              rcases Finset.mem_insert.mp hx3_in with h1 | h2
              · subst h1
                have hle : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P₁) p = x₃).card ≤ 2 :=
                  le_trans (Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩) hx3_card
                omega
              · have hz2 : x₃ = z₂ := Finset.mem_singleton.mp h2; subst hz2
                have hle : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P₁) p = x₃).card ≤ 2 :=
                  le_trans (Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩) hx3_card
                omega
            · intro y hy hne; exact deltaInf_eq_zero_of_one_coset hdisj1 (le_of_eq (hrest1 y hy hne))
            · intro hnot; exact absurd hy₀ hnot
          · push Not at hgt
            have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
                deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y) L = 0 :=
              Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj1 (by have := hgt y hy; omega)
            rw [hzero]; omega
        · -- Diagonal case: L ≰ P₁ and L ≰ P₂, so L ⊓ P₁ = ⊥ and L ⊓ P₂ = ⊥!
          have hdisj1 : L ⊓ P₁ = ⊥ := by
            by_contra hne
            haveI : Nontrivial ↥(L ⊓ P₁) := Submodule.nontrivial_iff_ne_bot.mpr hne
            have hpos : 1 ≤ finrank F ↥(L ⊓ P₁) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
            have hle := Submodule.finrank_mono (inf_le_left : L ⊓ P₁ ≤ L)
            have heq : L ⊓ P₁ = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            exact hLP1 (heq ▸ inf_le_right)
          have hdisj2 : L ⊓ P₂ = ⊥ := by
            by_contra hne
            haveI : Nontrivial ↥(L ⊓ P₂) := Submodule.nontrivial_iff_ne_bot.mpr hne
            have hpos : 1 ≤ finrank F ↥(L ⊓ P₂) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
            have hle := Submodule.finrank_mono (inf_le_left : L ⊓ P₂ ≤ L)
            have heq : L ⊓ P₂ = L := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            exact hLP2 (heq ▸ inf_le_right)
          -- Let T be the union of all L-cosets of SR of size ≥ 2
          let T := SR.filter fun p => 2 ≤ (SR.filter fun q => Submodule.Quotient.mk (p := L) q = Submodule.Quotient.mk (p := L) p).card
          -- In H₁ := L ⊔ P₁ (dim 3), |SR mod H₁| ≥ 2 while |SR mod P₁| = 3, so all points of T lie in ≤ 2 P₁-cosets!
          have hT_P1 : (T.image (Submodule.Quotient.mk (p := P₁))).card ≤ 2 := by
            let H₁ := L ⊔ P₁
            have hH₁_le : H₁ ≤ W := sup_le hL_le hP₁_le
            have hH₁_dim : finrank F H₁ = 3 := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq L P₁
              rw [hdisj1, finrank_bot] at h; dsimp [H₁]; omega
            have himgH1 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H₁))).card := by
              have h := image_mkQ_card_ge_affDim_sub hSR_ne H₁
              rw [inf_eq_left.mpr hH₁_le, hH₁_dim] at h; dsimp [SR, W] at *; omega
            -- If T hits all 3 P₁-cosets, then every P₁-coset has a point in T, hence merges with another P₁-coset in H₁,
            -- forcing all 3 P₁-cosets into 1 H₁-coset (impossible since |SR mod H₁| ≥ 2)!
            by_contra hgt; push Not at hgt
            have hT_eq : T.image (Submodule.Quotient.mk (p := P₁)) = I₁ :=
              Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.filter_subset _ _)) (by dsimp [I₁, SR] at himg1 ⊢; omega)
            -- Every H₁-coset meeting T contains ≥ 2 P₁-cosets (since any p ∈ T has q ≠ p with q - p ∈ L, so q mod P₁ ≠ p mod P₁!)
            have hH1_ge2 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H₁)),
                2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H₁) p = y).image (Submodule.Quotient.mk (p := P₁))).card := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
              have hrI : Submodule.Quotient.mk (p := P₁) r ∈ T.image (Submodule.Quotient.mk (p := P₁)) := by
                rw [hT_eq]; exact Finset.mem_image_of_mem _ hr
              rcases Finset.mem_image.mp hrI with ⟨p, hpT, hp1⟩
              rcases Finset.mem_filter.mp hpT with ⟨hpSR, hp2⟩
              obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.filter fun s => Submodule.Quotient.mk (p := L) s = Submodule.Quotient.mk (p := L) p).card) p
              rcases Finset.mem_filter.mp hq with ⟨hqSR, hqL⟩
              have hpH : Submodule.Quotient.mk (p := H₁) p = Submodule.Quotient.mk (p := H₁) r :=
                (Submodule.Quotient.eq H₁).mpr ((le_sup_right : P₁ ≤ H₁) ((Submodule.Quotient.eq P₁).mp hp1))
              have hqH : Submodule.Quotient.mk (p := H₁) q = Submodule.Quotient.mk (p := H₁) r :=
                ((Submodule.Quotient.eq H₁).mpr ((le_sup_left : L ≤ H₁) ((Submodule.Quotient.eq L).mp hqL))).trans hpH
              have hpq1 : Submodule.Quotient.mk (p := P₁) q ≠ Submodule.Quotient.mk (p := P₁) p := fun heq => by
                have h0 : q - p ∈ L ⊓ P₁ := ⟨(Submodule.Quotient.eq L).mp hqL, (Submodule.Quotient.eq P₁).mp heq⟩
                rw [hdisj1, Submodule.mem_bot] at h0; exact hqp (sub_eq_zero.mp h0)
              have hpair : ({Submodule.Quotient.mk (p := P₁) p, Submodule.Quotient.mk (p := P₁) q} : Finset _) ⊆
                  (SR.filter fun s => Submodule.Quotient.mk (p := H₁) s = Submodule.Quotient.mk (p := H₁) r).image (Submodule.Quotient.mk (p := P₁)) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpSR, hpH⟩)
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqSR, hqH⟩)
              have := Finset.card_le_card hpair
              rw [Finset.card_pair hpq1.symm] at this; exact this
            have hsum_P1 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H₁)),
                ((SR.filter fun p => Submodule.Quotient.mk (p := H₁) p = y).image (Submodule.Quotient.mk (p := P₁))).card = 3 := by
              rw [← himg1, ← Finset.card_biUnion]
              · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                constructor
                · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H₁) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
              · intro y₁' _ y₂' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                have h12 : Submodule.Quotient.mk (p := P₁) p₂ = Submodule.Quotient.mk (p := P₁) p₁ := hp₂eq.trans hp₁eq.symm
                exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                  (((Submodule.Quotient.eq H₁).mpr ((le_sup_right : P₁ ≤ H₁) ((Submodule.Quotient.eq P₁).mp h12))).symm.trans
                    (Finset.mem_filter.mp hp₂).2))
            have hge4 := Finset.sum_le_sum hH1_ge2
            simp only [Finset.sum_const, smul_eq_mul] at hge4
            omega
          -- Symmetrically, |T.image P₂.mkQ| ≤ 2
          have hT_P2 : (T.image (Submodule.Quotient.mk (p := P₂))).card ≤ 2 := by
            let H₂ := L ⊔ P₂
            have hH₂_le : H₂ ≤ W := sup_le hL_le hP₂_le
            have hH₂_dim : finrank F H₂ = 3 := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq L P₂
              rw [hdisj2, finrank_bot] at h; dsimp [H₂]; omega
            have himgH2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H₂))).card := by
              have h := image_mkQ_card_ge_affDim_sub hSR_ne H₂
              rw [inf_eq_left.mpr hH₂_le, hH₂_dim] at h; dsimp [SR, W] at *; omega
            by_contra hgt; push Not at hgt
            have hT_eq : T.image (Submodule.Quotient.mk (p := P₂)) = I₂ :=
              Finset.eq_of_subset_of_card_le (Finset.image_subset_image (Finset.filter_subset _ _)) (by dsimp [I₂, SR] at himg2 ⊢; omega)
            have hH2_ge2 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H₂)),
                2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H₂) p = y).image (Submodule.Quotient.mk (p := P₂))).card := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
              have hrI : Submodule.Quotient.mk (p := P₂) r ∈ T.image (Submodule.Quotient.mk (p := P₂)) := by
                rw [hT_eq]; exact Finset.mem_image_of_mem _ hr
              rcases Finset.mem_image.mp hrI with ⟨p, hpT, hp2⟩
              rcases Finset.mem_filter.mp hpT with ⟨hpSR, hp2c⟩
              obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.filter fun s => Submodule.Quotient.mk (p := L) s = Submodule.Quotient.mk (p := L) p).card) p
              rcases Finset.mem_filter.mp hq with ⟨hqSR, hqL⟩
              have hpH : Submodule.Quotient.mk (p := H₂) p = Submodule.Quotient.mk (p := H₂) r :=
                (Submodule.Quotient.eq H₂).mpr ((le_sup_right : P₂ ≤ H₂) ((Submodule.Quotient.eq P₂).mp hp2))
              have hqH : Submodule.Quotient.mk (p := H₂) q = Submodule.Quotient.mk (p := H₂) r :=
                ((Submodule.Quotient.eq H₂).mpr ((le_sup_left : L ≤ H₂) ((Submodule.Quotient.eq L).mp hqL))).trans hpH
              have hpq2 : Submodule.Quotient.mk (p := P₂) q ≠ Submodule.Quotient.mk (p := P₂) p := fun heq => by
                have h0 : q - p ∈ L ⊓ P₂ := ⟨(Submodule.Quotient.eq L).mp hqL, (Submodule.Quotient.eq P₂).mp heq⟩
                rw [hdisj2, Submodule.mem_bot] at h0; exact hqp (sub_eq_zero.mp h0)
              have hpair : ({Submodule.Quotient.mk (p := P₂) p, Submodule.Quotient.mk (p := P₂) q} : Finset _) ⊆
                  (SR.filter fun s => Submodule.Quotient.mk (p := H₂) s = Submodule.Quotient.mk (p := H₂) r).image (Submodule.Quotient.mk (p := P₂)) := by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpSR, hpH⟩)
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hqSR, hqH⟩)
              have := Finset.card_le_card hpair
              rw [Finset.card_pair hpq2.symm] at this; exact this
            have hsum_P2 : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H₂)),
                ((SR.filter fun p => Submodule.Quotient.mk (p := H₂) p = y).image (Submodule.Quotient.mk (p := P₂))).card = 3 := by
              rw [← himg2, ← Finset.card_biUnion]
              · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                constructor
                · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H₂) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
              · intro y₁' _ y₂' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                have h12 : Submodule.Quotient.mk (p := P₂) p₂ = Submodule.Quotient.mk (p := P₂) p₁ := hp₂eq.trans hp₁eq.symm
                exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                  (((Submodule.Quotient.eq H₂).mpr ((le_sup_right : P₂ ≤ H₂) ((Submodule.Quotient.eq P₂).mp h12))).symm.trans
                    (Finset.mem_filter.mp hp₂).2))
            have hge4 := Finset.sum_le_sum hH2_ge2
            simp only [Finset.sum_const, smul_eq_mul] at hge4
            omega
          -- Hence |T| ≤ 2 * 2 = 4, and every L-coset in T has size ≤ 2 (injects into T.image P₁.mkQ), so deltaInf SR L = deltaInf T L ≤ 2!
          have hT_le4 : T.card ≤ 4 := by
            have := card_le_mul_image_mkQ_of_disjoint (S := T) hbot
            nlinarith
          have hL_le2 : ∀ y ∈ T.image (Submodule.Quotient.mk (p := L)),
              (T.filter fun p => Submodule.Quotient.mk (p := L) p = y).card ≤ 2 := fun y _ => by
            have hinj : Set.InjOn (Submodule.Quotient.mk (p := P₁))
                ((T.filter fun p => Submodule.Quotient.mk (p := L) p = y) : Set V) := by
              intro a ha b hb hab
              have h0 : a - b ∈ L ⊓ P₁ :=
                ⟨(Submodule.Quotient.eq L).mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm),
                 (Submodule.Quotient.eq P₁).mp hab⟩
              rw [hdisj1, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
            rw [← Finset.card_image_of_injOn hinj]
            exact le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) hT_P1
          have hdelta_T : deltaInf T L ≤ 2 := by
            have hsumT := Finset.card_eq_sum_card_fiberwise (s := T) (f := Submodule.Quotient.mk (p := L))
              (t := T.image (Submodule.Quotient.mk (p := L))) (fun _ hp => Finset.mem_image_of_mem _ hp)
            have hle := Finset.sum_le_sum hL_le2
            simp only [Finset.sum_const, smul_eq_mul] at hle
            rw [deltaInf_eq_card_sub_mk]; omega
          -- And deltaInf SR L = deltaInf T L (every point outside T is a singleton L-coset!)
          have hdelta_eq : deltaInf SR L = deltaInf T L := by
            rw [deltaInf_eq_card_sub_mk, deltaInf_eq_card_sub_mk]
            have hTsub : T ⊆ SR := Finset.filter_subset _ _
            have hSR_split : SR.card = T.card + (SR \ T).card := by
              rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTsub]
            have himg_disj : Disjoint (T.image (Submodule.Quotient.mk (p := L)))
                ((SR \ T).image (Submodule.Quotient.mk (p := L))) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              rcases Finset.mem_image.mp hy1 with ⟨p, hpT, rfl⟩
              rcases Finset.mem_image.mp hy2 with ⟨q, hqST, hqL⟩
              rcases Finset.mem_sdiff.mp hqST with ⟨hqSR, hqnotT⟩
              have hcard_eq : (SR.filter fun r => Submodule.Quotient.mk (p := L) r = Submodule.Quotient.mk (p := L) q).card =
                  (SR.filter fun r => Submodule.Quotient.mk (p := L) r = Submodule.Quotient.mk (p := L) p).card := by
                congr 1; ext r; simp [hqL]
              exact hqnotT (Finset.mem_filter.mpr ⟨hqSR, hcard_eq ▸ (Finset.mem_filter.mp hpT).2⟩)
            have himg_split : (SR.image (Submodule.Quotient.mk (p := L))).card =
                (T.image (Submodule.Quotient.mk (p := L))).card + ((SR \ T).image (Submodule.Quotient.mk (p := L))).card := by
              rw [← Finset.card_union_of_disjoint himg_disj, ← Finset.image_union, Finset.union_sdiff_of_subset hTsub]
            have hinj_rest : Set.InjOn (Submodule.Quotient.mk (p := L)) ↑(SR \ T) := by
              intro a ha b hb hab
              rcases Finset.mem_sdiff.mp ha with ⟨haSR, hanotT⟩
              rcases Finset.mem_sdiff.mp hb with ⟨hbSR, _⟩
              by_contra hne
              have hpair : ({a, b} : Finset V) ⊆ SR.filter fun r => Submodule.Quotient.mk (p := L) r = Submodule.Quotient.mk (p := L) a := by
                intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨haSR, rfl⟩
                · rw [Finset.mem_singleton.mp hr']; exact Finset.mem_filter.mpr ⟨hbSR, hab.symm⟩
              have h2 := Finset.card_le_card hpair
              rw [Finset.card_pair hne] at h2
              exact hanotT (Finset.mem_filter.mpr ⟨haSR, h2⟩)
            rw [hSR_split, himg_split, Finset.card_image_of_injOn (s := SR \ T) hinj_rest]; omega
          omega
    have := finrank_affRelK_le_one_of_deltaInf_le_two SR L hdelta_le2
    dsimp [SR] at *; omega
  · -- Show every 2D P ∈ B₂ meets U nontrivially (since |SR mod P| = 3 < 4 = size of U-coset!)
    intro P hP_le hP_dim hRP
    obtain ⟨himgP, _⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP_le hP_dim hRP
    by_contra h0; push Not at h0
    have hPU_bot : P ⊓ U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    let C := SR.filter fun p => Submodule.Quotient.mk (p := U) p = Submodule.Quotient.mk (p := U) p₁₁
    have hinj : Set.InjOn (Submodule.Quotient.mk (p := P)) (C : Set V) := by
      intro a ha b hb hab
      have h0 : a - b ∈ P ⊓ U :=
        ⟨(Submodule.Quotient.eq P).mp hab,
         (Submodule.Quotient.eq U).mp ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)⟩
      rw [hPU_bot, Submodule.mem_bot] at h0; exact sub_eq_zero.mp h0
    have hle3 : C.card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) (le_of_eq himgP)
    dsimp [C] at hle3; omega

set_option maxHeartbeats 600000 in
/-- Helper for `d_W = 4`, Subcase 2b: every distinct `P₁, P₂ ∈ B₂` has `dim(P₁ ⊓ P₂) = 1`. -/
private lemma r3_dW_eq_4_subcase2b {S : Finset V} (hSne : S.Nonempty)
    (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4)
    (hno1D : ∀ L : Submodule F V, L ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      finrank F L = 1 → finrank F (affRelK F (relSupportUnion (F := F) S) L) ≤ 2)
    (hB₂_inter : ∀ P₁ P₂ : Submodule F V,
      (P₁ ≤ affDiffSpan F (relSupportUnion (F := F) S) ∧ finrank F P₁ = 2 ∧
        finrank F (affRelK F (relSupportUnion (F := F) S) P₁) = 3) →
      (P₂ ≤ affDiffSpan F (relSupportUnion (F := F) S) ∧ finrank F P₂ = 2 ∧
        finrank F (affRelK F (relSupportUnion (F := F) S) P₂) = 3) →
      P₁ ≠ P₂ → finrank F ↥(P₁ ⊓ P₂) = 1) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  obtain ⟨hSR_ne, hR_SR, hSR_card⟩ := r3_supportUnion_props hr
  have hSR8 : SR.card = 8 := by dsimp [SR]; omega
  let B₂ : Set (Submodule F V) := {P | P ≤ W ∧ finrank F P = 2 ∧ finrank F (affRelK F SR P) = 3}
  -- First claim: no 3 bad lines L₁, L₂, L₃ with L₁ ≠ L₂ and L₃ ≰ L₁ ⊔ L₂
  have hB1_coplanar : ∀ L₁ L₂ L₃ : Submodule F V,
      L₁ ≤ W → L₂ ≤ W → L₃ ≤ W →
      finrank F L₁ = 1 → finrank F L₂ = 1 → finrank F L₃ = 1 →
      finrank F (affRelK F SR L₁) = 2 → finrank F (affRelK F SR L₂) = 2 → finrank F (affRelK F SR L₃) = 2 →
      L₁ ≠ L₂ → L₃ ≤ L₁ ⊔ L₂ := by
    intro L₁ L₂ L₃ hL₁_le hL₂_le hL₃_le hL₁_dim hL₂_dim hL₃_dim hR₁ hR₂ hR₃ hne12
    by_contra hnot
    have hdisj12 : L₁ ⊓ L₂ = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(L₁ ⊓ L₂) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(L₁ ⊓ L₂) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
      have h1 := Submodule.finrank_mono (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
      have h2 := Submodule.finrank_mono (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
      exact hne12 ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
    let P := L₁ ⊔ L₂
    have hP_le : P ≤ W := sup_le hL₁_le hL₂_le
    have hP_dim : finrank F P = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
      rw [hdisj12, finrank_bot] at h; dsimp [P]; omega
    have hRP : finrank F (affRelK F SR P) = 3 :=
      (lemma_bad_lines S hr (by omega) L₁ L₂ hL₁_le hL₂_le hL₁_dim hL₂_dim hne12 hR₁ hR₂).2
    obtain ⟨himgP, hfibP⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP_le hP_dim hRP
    have hdisj3 : L₃ ⊓ P = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(L₃ ⊓ P) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(L₃ ⊓ P) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
      have hle := Submodule.finrank_mono (inf_le_left : L₃ ⊓ P ≤ L₃)
      have heq : L₃ ⊓ P = L₃ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      exact hnot (heq ▸ inf_le_right)
    let H := P ⊔ L₃
    have hH_le : H ≤ W := sup_le hP_le hL₃_le
    have hH_dim : finrank F H = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P L₃
      rw [inf_comm, hdisj3, finrank_bot] at h; dsimp [H]; omega
    have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H))).card := by
      have h := image_mkQ_card_ge_affDim_sub hSR_ne H
      rw [inf_eq_left.mpr hH_le, hH_dim] at h; dsimp [SR, W] at *; omega
    -- Show deltaInf SR L₃ ≥ 3 forces SR mod P to have sizes (3, 3, 2)
    have hd3 : 3 ≤ deltaInf SR L₃ := by
      have hid := (lemma_rank_nullity_identity (F := F) SR L₃).2.1
      have hpos : 1 ≤ deltaInf SR L₃ := by omega
      have him := one_le_finrank_phiK_range_of_deltaInf_pos SR L₃ hpos
      omega
    have hsum3 := deltaInf_eq_sum_over_cosets SR (le_sup_right : L₃ ≤ H)
    have hsum_P : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
        ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
          (Submodule.Quotient.mk (p := P))).card = 3 := by
      rw [← himgP, ← Finset.card_biUnion]
      · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H) p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
      · intro y₁ _ y₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
        rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
        have h12 : Submodule.Quotient.mk (p := P) p₂ = Submodule.Quotient.mk (p := P) p₁ := hp₂eq.trans hp₁eq.symm
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
          (((Submodule.Quotient.eq H).mpr ((le_sup_left : P ≤ H) ((Submodule.Quotient.eq P).mp h12))).symm.trans
            (Finset.mem_filter.mp hp₂).2))
    have hpos_P : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
        1 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image
          (Submodule.Quotient.mk (p := P))).card := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact Finset.Nonempty.card_pos ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)⟩
    have hex_ge2 : ∃ y₀ ∈ SR.image (Submodule.Quotient.mk (p := H)),
        2 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image
          (Submodule.Quotient.mk (p := P))).card := by
      by_contra h1; push Not at h1
      have hzero : ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H)),
          deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y) L₃ = 0 :=
        Finset.sum_eq_zero fun y hy => deltaInf_eq_zero_of_one_coset hdisj3 (by have := h1 y hy; omega)
      rw [hsum3, hzero] at hd3; omega
    rcases hex_ge2 with ⟨y₀, hy₀, h2P⟩
    obtain ⟨y₁, hy₁, hy₁ne⟩ := Finset.exists_mem_ne (by omega : 1 < (SR.image (Submodule.Quotient.mk (p := H))).card) y₀
    have h2eq : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P))).card = 2 := by
      have h1 := hpos_P y₁ hy₁
      have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P))).card +
          ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₁).image (Submodule.Quotient.mk (p := P))).card ≤ 3 := by
        rw [← hsum_P]
        have hsub : ({y₀, y₁} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
          Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy₁)
        calc _ = ∑ z ∈ ({y₀, y₁} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P))).card := by
              rw [Finset.sum_pair hy₁ne.symm]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      omega
    have hrest1 : ∀ y ∈ SR.image (Submodule.Quotient.mk (p := H)), y ≠ y₀ →
        ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P))).card = 1 := by
      intro y hy hne
      have h1 := hpos_P y hy
      have hsp : ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P))).card +
          ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y).image (Submodule.Quotient.mk (p := P))).card ≤ 3 := by
        rw [← hsum_P]
        have hsub : ({y₀, y} : Finset _) ⊆ SR.image (Submodule.Quotient.mk (p := H)) :=
          Finset.insert_subset hy₀ (Finset.singleton_subset_iff.mpr hy)
        calc _ = ∑ z ∈ ({y₀, y} : Finset _), ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = z).image (Submodule.Quotient.mk (p := P))).card := by
              rw [Finset.sum_pair hne.symm]
          _ ≤ _ := Finset.sum_le_sum_of_subset hsub
      omega
    rw [Finset.sum_eq_single y₀] at hsum3
    · rcases Finset.card_eq_two.mp h2eq with ⟨z₁, z₂, hzne, hzimg⟩
      have hmin := deltaInf_le_min_of_two_cosets hdisj3 z₁ z₂ hzne (by rw [hzimg])
      -- Both P-cosets z₁, z₂ have size ≥ 3! Since sum of all 3 P-cosets is 8 and all ≥ 2, sizes are (3, 3, 2), so ALL P-cosets have size ≤ 3!
      have hP_le3 : ∀ z ∈ SR.image (Submodule.Quotient.mk (p := P)),
          (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card ≤ 3 := by
        have hz1_ge3 : 3 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₁).card := by
          calc 3 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P) p = z₁).card := by omega
            _ ≤ _ := Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        have hz2_ge3 : 3 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₂).card := by
          calc 3 ≤ ((SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).filter fun p => Submodule.Quotient.mk (p := P) p = z₂).card := by omega
            _ ≤ _ := Finset.card_le_card fun p hp => by rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        have hz1_mem : z₁ ∈ SR.image (Submodule.Quotient.mk (p := P)) := by
          have : z₁ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P)) := hzimg ▸ Finset.mem_insert_self z₁ {z₂}
          rcases Finset.mem_image.mp this with ⟨p, hp, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
        have hz2_mem : z₂ ∈ SR.image (Submodule.Quotient.mk (p := P)) := by
          have : z₂ ∈ (SR.filter fun p => Submodule.Quotient.mk (p := H) p = y₀).image (Submodule.Quotient.mk (p := P)) := hzimg ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
          rcases Finset.mem_image.mp this with ⟨p, hp, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
        have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := P))
          (t := SR.image (Submodule.Quotient.mk (p := P))) (fun _ hp => Finset.mem_image_of_mem _ hp)
        -- Find the 3rd P-coset z₃
        have hsdiff : ((SR.image (Submodule.Quotient.mk (p := P))) \ {z₁, z₂}).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.insert_subset hz1_mem (Finset.singleton_subset_iff.mpr hz2_mem)), himgP, Finset.card_pair hzne]
        rcases Finset.card_eq_one.mp hsdiff with ⟨z₃, hz3_eq⟩
        have hz3_mem : z₃ ∈ SR.image (Submodule.Quotient.mk (p := P)) :=
          (Finset.mem_sdiff.mp (hz3_eq.symm ▸ Finset.mem_singleton_self z₃)).1
        have hz3_ge2 : 2 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₃).card := by
          rcases Finset.mem_image.mp hz3_mem with ⟨p, hp, rfl⟩; exact hfibP p hp
        have himg_eq3 : SR.image (Submodule.Quotient.mk (p := P)) = {z₁, z₂, z₃} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            by_cases h12 : z ∈ ({z₁, z₂} : Finset _)
            · rcases Finset.mem_insert.mp h12 with rfl | h2
              · left; rfl
              · right; left; exact Finset.mem_singleton.mp h2
            · right; right
              have : z ∈ (SR.image (Submodule.Quotient.mk (p := P))) \ {z₁, z₂} := Finset.mem_sdiff.mpr ⟨hz, h12⟩
              rw [hz3_eq, Finset.mem_singleton] at this; exact this
          · rintro (rfl | rfl | rfl) <;> assumption
        have hz3_ne1 : z₃ ≠ z₁ := fun h => (Finset.mem_sdiff.mp (hz3_eq.symm ▸ Finset.mem_singleton_self z₃)).2 (h.symm ▸ Finset.mem_insert_self z₁ {z₂})
        have hz3_ne2 : z₃ ≠ z₂ := fun h => (Finset.mem_sdiff.mp (hz3_eq.symm ▸ Finset.mem_singleton_self z₃)).2 (h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
        rw [himg_eq3] at htot
        have hsum3c : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₁).card +
            (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₂).card +
            (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z₃).card = 8 := by
          rw [Finset.sum_insert (by simp [hzne, hz3_ne1.symm]), Finset.sum_pair hz3_ne2.symm] at htot
          omega
        intro z hz
        rw [himg_eq3] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      -- Now deltaInf SR L₁ + deltaInf SR L₂ ≤ ∑ (|C| - 1) = 8 - 3 = 5 < 6, contradiction!
      have hsum1 := deltaInf_eq_sum_over_cosets SR (le_sup_left : L₁ ≤ P)
      have hsum2 := deltaInf_eq_sum_over_cosets SR (le_sup_right : L₂ ≤ P)
      have hper : ∀ z ∈ SR.image (Submodule.Quotient.mk (p := P)),
          deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z) L₁ +
          deltaInf (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z) L₂ ≤
          (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card - 1 := fun z hz => by
        have hge2 : 2 ≤ (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card := by
          rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩; exact hfibP p hp
        have hle3 := hP_le3 z hz
        by_cases h2 : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card = 2
        · have := deltaInf_add_le_one_of_card_eq_two h2 hdisj12; omega
        · have h3 : (SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card = 3 := by omega
          have := deltaInf_add_le_two_of_card_eq_three h3 hdisj12; omega
      have hadd_le5 : deltaInf SR L₁ + deltaInf SR L₂ ≤ 5 := by
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        calc _ ≤ ∑ z ∈ SR.image (Submodule.Quotient.mk (p := P)),
                ((SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card - 1) := Finset.sum_le_sum hper
          _ = 5 := by
              have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := P))
                (t := SR.image (Submodule.Quotient.mk (p := P))) (fun _ hp => Finset.mem_image_of_mem _ hp)
              have hones : (SR.image (Submodule.Quotient.mk (p := P))).card =
                  ∑ _ ∈ SR.image (Submodule.Quotient.mk (p := P)), 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
              have hsub : (∑ z ∈ SR.image (Submodule.Quotient.mk (p := P)),
                  ((SR.filter fun p => Submodule.Quotient.mk (p := P) p = z).card - 1)) +
                  (SR.image (Submodule.Quotient.mk (p := P))).card = SR.card := by
                rw [htot, hones, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z hz => by
                  rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩; have := hfibP p hp; dsimp [SR] at *; omega
              dsimp [SR] at himgP hsub ⊢; omega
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
    · intro y hy hne; exact deltaInf_eq_zero_of_one_coset hdisj3 (le_of_eq (hrest1 y hy hne))
    · intro hnot; exact absurd hy₀ hnot
  -- Now select the covering 2D plane U ≤ W!
  by_cases h2B1 : ∃ L₁ L₂ : Submodule F V, L₁ ≤ W ∧ L₂ ≤ W ∧ finrank F L₁ = 1 ∧ finrank F L₂ = 1 ∧
      finrank F (affRelK F SR L₁) = 2 ∧ finrank F (affRelK F SR L₂) = 2 ∧ L₁ ≠ L₂
  · -- Case 1: |B₁| ≥ 2; take U = L₁ ⊔ L₂ ∈ B₂!
    rcases h2B1 with ⟨L₁, L₂, hL₁_le, hL₂_le, hL₁_dim, hL₂_dim, hR₁, hR₂, hne⟩
    have hdisj : L₁ ⊓ L₂ = ⊥ := by
      by_contra hbot
      haveI : Nontrivial ↥(L₁ ⊓ L₂) := Submodule.nontrivial_iff_ne_bot.mpr hbot
      have hpos : 1 ≤ finrank F ↥(L₁ ⊓ L₂) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
      have h1 := Submodule.finrank_mono (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
      have h2 := Submodule.finrank_mono (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
      exact hne ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
    let U := L₁ ⊔ L₂
    have hU_le : U ≤ W := sup_le hL₁_le hL₂_le
    have hU_dim : finrank F U = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
      rw [hdisj, finrank_bot] at h; dsimp [U]; omega
    have hRU : finrank F (affRelK F SR U) = 3 :=
      (lemma_bad_lines S hr (by omega) L₁ L₂ hL₁_le hL₂_le hL₁_dim hL₂_dim hne hR₁ hR₂).2
    refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hU_le hU_dim
      (fun L₃ h3 hd3 hR3 => hB1_coplanar L₁ L₂ L₃ hL₁_le hL₂_le h3 hL₁_dim hL₂_dim hd3 hR₁ hR₂ hR3 hne)
      (fun P hP hdP hRP => ?_)
    by_cases hPU : P = U
    · subst hPU; rw [inf_idem, hU_dim]; omega
    · rw [hB₂_inter P U ⟨hP, hdP, hRP⟩ ⟨hU_le, hU_dim, hRU⟩ hPU]
  · -- |B₁| ≤ 1: apply Projective Helly to B₂
    push Not at h2B1
    have hVpos : 1 ≤ finrank F V := by
      have h1 := Submodule.finrank_le W; have h2 : finrank F W = 4 := hdW; omega
    rcases lemma_proj_helly (F := F) hVpos B₂ (fun _ hP => hP.2.1)
        (fun P₁ h1 P₂ h2 hne => hB₂_inter P₁ P₂ h1 h2 hne) with ⟨M, hM_dim, hM_le⟩ | ⟨H, hH_dim, hH_le⟩
    · -- All P ∈ B₂ contain a common 1D line M
      by_cases hB1 : ∃ L₀ : Submodule F V, L₀ ≤ W ∧ finrank F L₀ = 1 ∧ finrank F (affRelK F SR L₀) = 2
      · rcases hB1 with ⟨L₀, hL₀_le, hL₀_dim, hRL₀⟩
        by_cases hB2ne : B₂.Nonempty
        · rcases hB2ne with ⟨P₀, hP₀⟩
          have hMW : M ≤ W := le_trans (hM_le P₀ hP₀) hP₀.1
          by_cases hLM : L₀ = M
          · obtain ⟨U, hLU, hUW, hUdim⟩ := exists_sup_one_dim hL₀_le (by have hW4 : finrank F W = 4 := hdW; omega)
            refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hUW (by omega)
              (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact hLU)
              (fun P hP hdP hRP => by
                have hle : M ≤ P ⊓ U := le_inf (hM_le P ⟨hP, hdP, hRP⟩) (hLM ▸ hLU)
                have := Submodule.finrank_mono hle; omega)
          · have hdisj : L₀ ⊓ M = ⊥ := by
              by_contra hbot
              haveI : Nontrivial ↥(L₀ ⊓ M) := Submodule.nontrivial_iff_ne_bot.mpr hbot
              have hpos : 1 ≤ finrank F ↥(L₀ ⊓ M) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
              have h1 := Submodule.finrank_mono (inf_le_left : L₀ ⊓ M ≤ L₀)
              have h2 := Submodule.finrank_mono (inf_le_right : L₀ ⊓ M ≤ M)
              exact hLM ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)).symm.trans
                (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)))
            let U := L₀ ⊔ M
            have hU_dim : finrank F U = 2 := by
              have h := Submodule.finrank_sup_add_finrank_inf_eq L₀ M
              rw [hdisj, finrank_bot] at h; dsimp [U]; omega
            refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U (sup_le hL₀_le hMW) hU_dim
              (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact le_sup_left)
              (fun P hP hdP hRP => by
                have hle : M ≤ P ⊓ U := le_inf (hM_le P ⟨hP, hdP, hRP⟩) le_sup_right
                have := Submodule.finrank_mono hle; omega)
        · obtain ⟨U, hLU, hUW, hUdim⟩ := exists_sup_one_dim hL₀_le (by have hW4 : finrank F W = 4 := hdW; omega)
          refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hUW (by omega)
            (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact hLU)
            (fun P hP hdP hRP => absurd ⟨P, hP, hdP, hRP⟩ hB2ne)
      · push Not at hB1
        by_cases hB2ne : B₂.Nonempty
        · rcases hB2ne with ⟨P₀, hP₀⟩
          refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D P₀ hP₀.1 hP₀.2.1
            (fun L h1 hd1 hR1 => absurd hR1 (hB1 L h1 hd1))
            (fun P hP hdP hRP => by
              have hle : M ≤ P ⊓ P₀ := le_inf (hM_le P ⟨hP, hdP, hRP⟩) (hM_le P₀ hP₀)
              have := Submodule.finrank_mono hle; omega)
        · -- Both B₁ and B₂ are empty; pick any 2D U ≤ W
          have hW4 : finrank F W = 4 := hdW
          obtain ⟨L₁, _, hL₁W, hL₁d⟩ := exists_sup_one_dim (bot_le : (⊥ : Submodule F V) ≤ W) (by rw [finrank_bot]; omega)
          obtain ⟨U, _, hUW, hUd⟩ := exists_sup_one_dim hL₁W (by rw [finrank_bot] at hL₁d; omega)
          refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hUW (by rw [finrank_bot] at hL₁d; omega)
            (fun L h1 hd1 hR1 => absurd hR1 (hB1 L h1 hd1))
            (fun P hP hdP hRP => absurd ⟨P, hP, hdP, hRP⟩ hB2ne)
    · -- All P ∈ B₂ lie in a 3D subspace H
      by_cases hcard : ∃ P₁ ∈ B₂, ∃ P₂ ∈ B₂, P₁ ≠ P₂
      · rcases hcard with ⟨P₁, hP₁, P₂, hP₂, hne12⟩
        let H' := H ⊓ W
        have hH'_le : H' ≤ W := inf_le_right
        have hP₁_H' : P₁ ≤ H' := le_inf (hH_le P₁ hP₁) hP₁.1
        have hP₂_H' : P₂ ≤ H' := le_inf (hH_le P₂ hP₂) hP₂.1
        have hH'_dim : finrank F H' = 3 := by
          have h1 : finrank F ↥(P₁ ⊔ P₂) = 3 := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
            have hP1d : finrank F P₁ = 2 := hP₁.2.1
            have hP2d : finrank F P₂ = 2 := hP₂.2.1
            rw [hB₂_inter P₁ P₂ hP₁ hP₂ hne12] at h; omega
          have h2 : P₁ ⊔ P₂ ≤ H' := sup_le hP₁_H' hP₂_H'
          have h3 := Submodule.finrank_mono h2
          have h4 := Submodule.finrank_mono (inf_le_left : H' ≤ H)
          dsimp [H'] at h3 h4 ⊢; omega
        by_cases hB1 : ∃ L₀ : Submodule F V, L₀ ≤ W ∧ finrank F L₀ = 1 ∧ finrank F (affRelK F SR L₀) = 2
        · rcases hB1 with ⟨L₀, hL₀_le, hL₀_dim, hRL₀⟩
          -- Prove L₀ ≤ H' (Appendix A.2 Subcase 2b, (5, 3) and (4, 4) check!)
          have hL₀_H' : L₀ ≤ H' := by
            by_contra hnotH
            have hdisjH : L₀ ⊓ H' = ⊥ := by
              by_contra hbot
              haveI : Nontrivial ↥(L₀ ⊓ H') := Submodule.nontrivial_iff_ne_bot.mpr hbot
              have hpos : 1 ≤ finrank F ↥(L₀ ⊓ H') := (Module.finrank_pos_iff (R := F)).mpr inferInstance
              have hle := Submodule.finrank_mono (inf_le_left : L₀ ⊓ H' ≤ L₀)
              have heq : L₀ ⊓ H' = L₀ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
              exact hnotH (heq ▸ inf_le_right)
            obtain ⟨himg1, hfib1⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP₁.1 hP₁.2.1 hP₁.2.2
            obtain ⟨himg2, hfib2⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP₂.1 hP₂.2.1 hP₂.2.2
            have himgH_ge2 : 2 ≤ (SR.image (Submodule.Quotient.mk (p := H'))).card := by
              have h := image_mkQ_card_ge_affDim_sub hSR_ne H'
              rw [inf_eq_left.mpr hH'_le, hH'_dim] at h; dsimp [SR, W] at *; omega
            have himgH_le3 : (SR.image (Submodule.Quotient.mk (p := H'))).card ≤ 3 := by
              have hsurj : SR.image (Submodule.Quotient.mk (p := H')) =
                  (SR.image (Submodule.Quotient.mk (p := P₁))).image (Submodule.mapQ P₁ H' LinearMap.id hP₁_H') := by
                ext z; simp only [Finset.mem_image]
                constructor
                · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
              rw [hsurj]; exact le_trans Finset.card_image_le (le_of_eq himg1)
            let M := P₁ ⊓ P₂
            have hM_le : M ≤ W := le_trans inf_le_left hP₁.1
            have hM_dim : finrank F M = 1 := hB₂_inter P₁ P₂ hP₁ hP₂ hne12
            have hM_ne : M ≠ L₀ := fun h => hnotH (h ▸ le_trans inf_le_left hP₁_H')
            by_cases h3 : (SR.image (Submodule.Quotient.mk (p := H'))).card = 3
            · -- |SR mod H'| = 3: every H'-coset is a single P₁-coset and single P₂-coset, so dim R_M = 3, contradiction!
              have hiff : ∀ P ∈ B₂, ∀ p ∈ SR, ∀ q ∈ SR,
                  Submodule.Quotient.mk (p := H') p = Submodule.Quotient.mk (p := H') q →
                  Submodule.Quotient.mk (p := P) p = Submodule.Quotient.mk (p := P) q := by
                intro P hP p hp q hq hmkH
                obtain ⟨himgP, _⟩ := r3_dW_eq_4_B2_card3 hr hdW hno1D hP.1 hP.2.1 hP.2.2
                have hPH' : P ≤ H' := le_inf (hH_le P hP) hP.1
                have hsurj : (SR.image (Submodule.Quotient.mk (p := P))).image (Submodule.mapQ P H' LinearMap.id hPH') =
                    SR.image (Submodule.Quotient.mk (p := H')) := by
                  ext z; simp only [Finset.mem_image]
                  constructor
                  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩
                  · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
                have hinj : Set.InjOn (Submodule.mapQ P H' LinearMap.id hPH')
                    ((SR.image (Submodule.Quotient.mk (p := P))) : Set (V ⧸ P)) :=
                  Finset.injOn_of_card_image_eq (by rw [hsurj, h3, himgP])
                exact hinj (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq) hmkH
              have hsurjM : Function.Surjective (affRelK_mono_map (F := F) SR (inf_le_left : M ≤ P₁)) := by
                intro c; refine ⟨⟨⟨c.val.val, ?_⟩, c.property⟩, rfl⟩
                rw [LinearMap.mem_ker]; ext ⟨y, hy⟩
                rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
                have hfilt : (Finset.univ.filter fun x : SR => cosetMap SR M x = ⟨M.mkQ p, hy⟩) =
                    (Finset.univ.filter fun x : SR => cosetMap SR P₁ x = ⟨P₁.mkQ p, Finset.mem_image_of_mem _ hp⟩) := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cosetMap, Subtype.mk.injEq]
                  constructor
                  · intro h; exact (Submodule.Quotient.eq P₁).mpr ((inf_le_left : M ≤ P₁) ((Submodule.Quotient.eq M).mp h))
                  · intro h1
                    have hHmk : Submodule.Quotient.mk (p := H') x.val = Submodule.Quotient.mk (p := H') p :=
                      (Submodule.Quotient.eq H').mpr (hP₁_H' ((Submodule.Quotient.eq P₁).mp h1))
                    have h2 := hiff P₂ hP₂ x.val x.property p hp hHmk
                    exact (Submodule.Quotient.eq M).mpr ⟨(Submodule.Quotient.eq P₁).mp h1, (Submodule.Quotient.eq P₂).mp h2⟩
                change (∑ x : SR with cosetMap SR M x = ⟨M.mkQ p, hy⟩, c.val.val x) = 0
                rw [hfilt]; exact congrFun (LinearMap.mem_ker.mp c.val.property) ⟨P₁.mkQ p, Finset.mem_image_of_mem _ hp⟩
              have hRM3 : finrank F (affRelK F SR M) = 3 := by
                rw [(LinearEquiv.ofBijective _ ⟨affRelK_mono_injective SR inf_le_left, hsurjM⟩).finrank_eq]; exact hP₁.2.2
              have := hno1D M hM_le hM_dim; dsimp [SR] at *; omega
            · -- |SR mod H'| = 2: since L₀ ⊓ H' = ⊥ and deltaInf SR L₀ ≥ 3, both H'-cosets have size ≥ 3 → (5, 3) or (4, 4)!
              have h2 : (SR.image (Submodule.Quotient.mk (p := H'))).card = 2 := by omega
              rcases Finset.card_eq_two.mp h2 with ⟨y₁, y₂, hyne, hyimg⟩
              let C₁ := SR.filter fun p => Submodule.Quotient.mk (p := H') p = y₁
              let C₂ := SR.filter fun p => Submodule.Quotient.mk (p := H') p = y₂
              have hmin := deltaInf_le_min_of_two_cosets hdisjH y₁ y₂ hyne (by rw [hyimg])
              have hdL0 : 3 ≤ deltaInf SR L₀ := by
                have hid := (lemma_rank_nullity_identity (F := F) SR L₀).2.1
                have hpos : 1 ≤ deltaInf SR L₀ := by omega
                have him := one_le_finrank_phiK_range_of_deltaInf_pos SR L₀ hpos
                omega
              have hC1_ge3 : 3 ≤ C₁.card := by dsimp [C₁]; omega
              have hC2_ge3 : 3 ≤ C₂.card := by dsimp [C₂]; omega
              have htot := Finset.card_eq_sum_card_fiberwise (s := SR) (f := Submodule.Quotient.mk (p := H'))
                (t := SR.image (Submodule.Quotient.mk (p := H'))) (fun _ hp => Finset.mem_image_of_mem _ hp)
              rw [hyimg, Finset.sum_pair hyne] at htot
              have hCsum : C₁.card + C₂.card = 8 := by dsimp [C₁, C₂]; omega
              -- Show deltaInf SR M ≥ 3, forcing finrank (affRelK F SR M) = 2 (hence M = L₀, contradicting hM_ne)!
              -- On any H'-coset C: M = P₁ ⊓ P₂, so |C mod M| ≤ |C mod P₁| * |C mod P₂|!
              have hM_mul : ∀ C : Finset V,
                  (C.image (Submodule.Quotient.mk (p := M))).card ≤
                  (C.image (Submodule.Quotient.mk (p := P₁))).card * (C.image (Submodule.Quotient.mk (p := P₂))).card := fun C => by
                let ψ : V ⧸ M → (V ⧸ P₁) × (V ⧸ P₂) := fun z =>
                  (Submodule.mapQ M P₁ LinearMap.id inf_le_left z, Submodule.mapQ M P₂ LinearMap.id inf_le_right z)
                have hψ_inj : Function.Injective ψ := by
                  intro z₁ z₂ hz
                  induction z₁ using Submodule.Quotient.induction_on with | _ a =>
                  induction z₂ using Submodule.Quotient.induction_on with | _ b =>
                  exact (Submodule.Quotient.eq M).mpr
                    ⟨(Submodule.Quotient.eq P₁).mp (congrArg Prod.fst hz),
                     (Submodule.Quotient.eq P₂).mp (congrArg Prod.snd hz)⟩
                rw [← Finset.card_image_of_injective _ hψ_inj]
                have hsub : (C.image (Submodule.Quotient.mk (p := M))).image ψ ⊆
                    (C.image (Submodule.Quotient.mk (p := P₁))) ×ˢ (C.image (Submodule.Quotient.mk (p := P₂))) := by
                  intro w hw; rcases Finset.mem_image.mp hw with ⟨_, hz, rfl⟩
                  rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
                  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
                exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product])
              -- Sum of |C₁ mod Pᵢ| + |C₂ mod Pᵢ| = 3 (with both ≥ 1), so for each i ∈ {1, 2}, the pair is (2, 1) or (1, 2)!
              have hP1_sum : (C₁.image (Submodule.Quotient.mk (p := P₁))).card + (C₂.image (Submodule.Quotient.mk (p := P₁))).card = 3 := by
                have hbi : (SR.image (Submodule.Quotient.mk (p := P₁))).card =
                    ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H')),
                      ((SR.filter fun p => Submodule.Quotient.mk (p := H') p = y).image (Submodule.Quotient.mk (p := P₁))).card := by
                  rw [← Finset.card_biUnion]
                  · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                    constructor
                    · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H') p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
                    · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                  · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                    rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                    rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                    have h12 : Submodule.Quotient.mk (p := P₁) p₂ = Submodule.Quotient.mk (p := P₁) p₁ := hp₂eq.trans hp₁eq.symm
                    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                      (((Submodule.Quotient.eq H').mpr (hP₁_H' ((Submodule.Quotient.eq P₁).mp h12))).symm.trans
                        (Finset.mem_filter.mp hp₂).2))
                rw [hyimg, Finset.sum_pair hyne] at hbi; dsimp [C₁, C₂, SR] at himg1 hbi ⊢; omega
              have hP2_sum : (C₁.image (Submodule.Quotient.mk (p := P₂))).card + (C₂.image (Submodule.Quotient.mk (p := P₂))).card = 3 := by
                have hbi : (SR.image (Submodule.Quotient.mk (p := P₂))).card =
                    ∑ y ∈ SR.image (Submodule.Quotient.mk (p := H')),
                      ((SR.filter fun p => Submodule.Quotient.mk (p := H') p = y).image (Submodule.Quotient.mk (p := P₂))).card := by
                  rw [← Finset.card_biUnion]
                  · congr 1; ext z; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter]
                    constructor
                    · rintro ⟨p, hp, rfl⟩; exact ⟨Submodule.Quotient.mk (p := H') p, ⟨p, hp, rfl⟩, p, ⟨hp, rfl⟩, rfl⟩
                    · rintro ⟨_, _, p, ⟨hp, _⟩, rfl⟩; exact ⟨p, hp, rfl⟩
                  · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
                    rcases Finset.mem_image.mp hz1 with ⟨p₁, hp₁, hp₁eq⟩
                    rcases Finset.mem_image.mp hz2 with ⟨p₂, hp₂, hp₂eq⟩
                    have h12 : Submodule.Quotient.mk (p := P₂) p₂ = Submodule.Quotient.mk (p := P₂) p₁ := hp₂eq.trans hp₁eq.symm
                    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans
                      (((Submodule.Quotient.eq H').mpr (hP₂_H' ((Submodule.Quotient.eq P₂).mp h12))).symm.trans
                        (Finset.mem_filter.mp hp₂).2))
                rw [hyimg, Finset.sum_pair hyne] at hbi; dsimp [C₁, C₂, SR] at himg2 hbi ⊢; omega
              -- Wait: (|C₁ mod P₁| * |C₁ mod P₂|) + (|C₂ mod P₁| * |C₂ mod P₂|) is ALWAYS ≤ 5!
              -- Because the two pairs from {(2, 1), (1, 2)} give EITHER 2*2 + 1*1 = 5 OR 2*1 + 1*2 = 4!
              -- WHOA!! That proves |SR mod M| ≤ 5 (hence deltaInf SR M ≥ 8 - 5 = 3!) IN ONE SHOT WITHOUT EVEN SPLITTING (5, 3) vs (4, 4)!!
              have hM_le5 : (SR.image (Submodule.Quotient.mk (p := M))).card ≤ 5 := by
                have hbi : (SR.image (Submodule.Quotient.mk (p := M))).card =
                    (C₁.image (Submodule.Quotient.mk (p := M))).card + (C₂.image (Submodule.Quotient.mk (p := M))).card := by
                  have hsumM := deltaInf_eq_sum_over_cosets SR (le_trans inf_le_left hP₁_H' : M ≤ H')
                  rw [hyimg, Finset.sum_pair hyne] at hsumM
                  simp_rw [deltaInf_eq_card_sub_mk] at hsumM
                  have hle1 : (C₁.image (Submodule.Quotient.mk (p := M))).card ≤ C₁.card := Finset.card_image_le
                  have hle2 : (C₂.image (Submodule.Quotient.mk (p := M))).card ≤ C₂.card := Finset.card_image_le
                  have hle0 : (SR.image (Submodule.Quotient.mk (p := M))).card ≤ SR.card := Finset.card_image_le
                  dsimp [C₁, C₂] at hle1 hle2 hCsum ⊢; omega
                have hm1 := hM_mul C₁
                have hm2 := hM_mul C₂
                have ha1 : 1 ≤ (C₁.image (Submodule.Quotient.mk (p := P₁))).card :=
                  Finset.Nonempty.card_pos (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) _)
                have ha2 : 1 ≤ (C₂.image (Submodule.Quotient.mk (p := P₁))).card :=
                  Finset.Nonempty.card_pos (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) _)
                have hb1 : 1 ≤ (C₁.image (Submodule.Quotient.mk (p := P₂))).card :=
                  Finset.Nonempty.card_pos (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) _)
                have hb2 : 1 ≤ (C₂.image (Submodule.Quotient.mk (p := P₂))).card :=
                  Finset.Nonempty.card_pos (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) _)
                nlinarith
              have hdM : 3 ≤ deltaInf SR M := by rw [deltaInf_eq_card_sub_mk]; omega
              have hrnM := (lemma_rank_nullity_identity (F := F) SR M).2.2
              have hRM_ge2 : 2 ≤ finrank F (affRelK F SR M) := by omega
              have hRM_le2 := hno1D M hM_le hM_dim
              have hRM2 : finrank F (affRelK F SR M) = 2 := by dsimp [SR] at *; omega
              exact hM_ne (h2B1 M L₀ hM_le hL₀_le hM_dim hL₀_dim hRM2 hRL₀)
          -- Pick any 2D U with L₀ ≤ U ≤ H'
          obtain ⟨U, hLU, hUH', hUdim⟩ := exists_sup_one_dim hL₀_H' (by omega)
          refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U (le_trans hUH' hH'_le) (by omega)
            (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact hLU)
            (fun P hP hdP hRP => by
              have hPH' : P ≤ H' := le_inf (hH_le P ⟨hP, hdP, hRP⟩) hP
              have h := Submodule.finrank_sup_add_finrank_inf_eq P U
              have hsup : finrank F ↥(P ⊔ U) ≤ finrank F H' := Submodule.finrank_mono (sup_le hPH' hUH')
              omega)
        · -- B₁ = ∅: take U = P₁ ≤ H'!
          push Not at hB1
          refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D P₁ hP₁.1 hP₁.2.1
            (fun L h1 hd1 hR1 => absurd hR1 (hB1 L h1 hd1))
            (fun P hP hdP hRP => by
              by_cases hPP1 : P = P₁
              · subst hPP1; rw [inf_idem, hP₁.2.1]; omega
              · rw [hB₂_inter P P₁ ⟨hP, hdP, hRP⟩ hP₁ hPP1])
      · -- |B₂| ≤ 1:
        push Not at hcard
        by_cases hB1 : ∃ L₀ : Submodule F V, L₀ ≤ W ∧ finrank F L₀ = 1 ∧ finrank F (affRelK F SR L₀) = 2
        · rcases hB1 with ⟨L₀, hL₀_le, hL₀_dim, hRL₀⟩
          by_cases hB2ne : B₂.Nonempty
          · rcases hB2ne with ⟨P₀, hP₀⟩
            by_cases hLP0 : L₀ ≤ P₀
            · refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D P₀ hP₀.1 hP₀.2.1
                (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact hLP0)
                (fun P hP hdP hRP => by
                  rw [← hcard P₀ hP₀ P ⟨hP, hdP, hRP⟩, inf_idem, hP₀.2.1]; omega)
            · haveI : Nontrivial ↥P₀ := (Module.finrank_pos_iff (R := F)).mp (by have := hP₀.2.1; omega)
              obtain ⟨v, hv⟩ := exists_ne (0 : P₀)
              let M := F ∙ (v : V)
              have hMP0 : M ≤ P₀ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)
              have hM_dim : finrank F M = 1 := finrank_span_singleton (fun h => hv (Subtype.ext h))
              have hdisj : L₀ ⊓ M = ⊥ := by
                by_contra hbot
                haveI : Nontrivial ↥(L₀ ⊓ M) := Submodule.nontrivial_iff_ne_bot.mpr hbot
                have hpos : 1 ≤ finrank F ↥(L₀ ⊓ M) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
                have hle := Submodule.finrank_mono (inf_le_left : L₀ ⊓ M ≤ L₀)
                have heq : L₀ ⊓ M = L₀ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
                exact hLP0 (le_trans (heq ▸ inf_le_right) hMP0)
              let U := L₀ ⊔ M
              have hU_dim : finrank F U = 2 := by
                have h := Submodule.finrank_sup_add_finrank_inf_eq L₀ M
                rw [hdisj, finrank_bot] at h; dsimp [U]; omega
              refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U (sup_le hL₀_le (le_trans hMP0 hP₀.1)) hU_dim
                (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact le_sup_left)
                (fun P hP hdP hRP => by
                  rw [← hcard P₀ hP₀ P ⟨hP, hdP, hRP⟩]
                  have hle : M ≤ P₀ ⊓ U := le_inf hMP0 le_sup_right
                  have := Submodule.finrank_mono hle; omega)
          · obtain ⟨U, hLU, hUW, hUdim⟩ := exists_sup_one_dim hL₀_le (by have hW4 : finrank F W = 4 := hdW; omega)
            refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hUW (by omega)
              (fun L h1 hd1 hR1 => by rw [h2B1 L L₀ h1 hL₀_le hd1 hL₀_dim hR1 hRL₀]; exact hLU)
              (fun P hP hdP hRP => absurd ⟨P, hP, hdP, hRP⟩ hB2ne)
        · push Not at hB1
          by_cases hB2ne : B₂.Nonempty
          · rcases hB2ne with ⟨P₀, hP₀⟩
            refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D P₀ hP₀.1 hP₀.2.1
              (fun L h1 hd1 hR1 => absurd hR1 (hB1 L h1 hd1))
              (fun P hP hdP hRP => by
                rw [← hcard P₀ hP₀ P ⟨hP, hdP, hRP⟩, inf_idem, hP₀.2.1]; omega)
          · have hW4 : finrank F W = 4 := hdW
            obtain ⟨L₁, _, hL₁W, hL₁d⟩ := exists_sup_one_dim (bot_le : (⊥ : Submodule F V) ≤ W) (by rw [finrank_bot]; omega)
            obtain ⟨U, _, hUW, hUd⟩ := exists_sup_one_dim hL₁W (by rw [finrank_bot] at hL₁d; omega)
            refine r3_dW_eq_4_of_covering_plane hSne hr hdW hno1D U hUW (by rw [finrank_bot] at hL₁d; omega)
              (fun L h1 hd1 hR1 => absurd hR1 (hB1 L h1 hd1))
              (fun P hP hdP hRP => absurd ⟨P, hP, hdP, hRP⟩ hB2ne)

/-- Complete `d_W = 4` (`|S_R| = 8`) case of Theorem 3(1). -/
lemma r3_dW_eq_4 {S : Finset V} (hSne : S.Nonempty) (hr : finrank F (affRel F S) = 3)
    (hdW : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) = 4) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + 6 := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  by_cases hex1 : ∃ L : Submodule F V, L ≤ W ∧ finrank F L = 1 ∧ finrank F (affRelK F SR L) = 3
  · rcases hex1 with ⟨L, hL_le, hL_dim, hRL⟩
    exact r3_dW_eq_4_subcase1 hSne hr hdW L hL_le hL_dim hRL
  · push Not at hex1
    have hno1D : ∀ L : Submodule F V, L ≤ W → finrank F L = 1 → finrank F (affRelK F SR L) ≤ 2 := fun L h1 hd1 => by
      have hne3 := hex1 L h1 hd1
      have hle3 := finrank_affRelK_le_three hr L
      dsimp [SR] at *; omega
    by_cases hex2 : ∃ P₁ P₂ : Submodule F V,
        (P₁ ≤ W ∧ finrank F P₁ = 2 ∧ finrank F (affRelK F SR P₁) = 3) ∧
        (P₂ ≤ W ∧ finrank F P₂ = 2 ∧ finrank F (affRelK F SR P₂) = 3) ∧
        P₁ ⊓ P₂ = ⊥
    · rcases hex2 with ⟨P₁, P₂, ⟨h1, hd1, hR1⟩, ⟨h2, hd2, hR2⟩, hbot⟩
      exact r3_dW_eq_4_subcase2a hSne hr hdW hno1D P₁ P₂ h1 hd1 hR1 h2 hd2 hR2 hbot
    · push Not at hex2
      refine r3_dW_eq_4_subcase2b hSne hr hdW hno1D fun P₁ P₂ h1 h2 hne => ?_
      have hnebot : P₁ ⊓ P₂ ≠ ⊥ := hex2 P₁ P₂ h1 h2
      haveI : Nontrivial ↥(P₁ ⊓ P₂) := Submodule.nontrivial_iff_ne_bot.mpr hnebot
      have hpos : 1 ≤ finrank F ↥(P₁ ⊓ P₂) := (Module.finrank_pos_iff (R := F)).mpr inferInstance
      have hle : finrank F ↥(P₁ ⊓ P₂) ≤ 2 := le_trans (Submodule.finrank_mono inf_le_left) (le_of_eq h1.2.1)
      by_contra hne1
      have h2eq : finrank F ↥(P₁ ⊓ P₂) = 2 := by omega
      have heq1 : P₁ ⊓ P₂ = P₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (h2eq.trans h1.2.1.symm)
      have heq2 : P₁ ⊓ P₂ = P₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (h2eq.trans h2.2.1.symm)
      exact hne (heq1.symm.trans heq2)

/-- **Theorem 3(1) for `r = 3` (`|S_R| ≤ 9`)**:
Over an arbitrary field `F`, if `S` is nonempty with affine redundancy `r = 3` and
`|relSupportUnion S| ≤ 9`, then `CBLInf F S ≤ affDim F S + 6`. -/
theorem theorem_redundancy_dual_r3 {S : Finset V} (hSne : S.Nonempty)
    (hr : affRedundancy F S = 3)
    (hSR_le9 : (relSupportUnion (F := F) S).card ≤ 9) :
    CBLInf (F := F) S ≤ (affDim F S : ℝ) + 6 := by
  have hr' : finrank F (affRel F S) = 3 := by
    rw [finrank_affRel_eq_redundancy hSne, hr]
  obtain ⟨_, _, hcard⟩ := r3_supportUnion_props hr'
  let dW := finrank F (affDiffSpan F (relSupportUnion (F := F) S))
  have hdW_le5 : dW ≤ 5 := by dsimp [dW]; omega
  by_cases hle2 : dW ≤ 2
  · exact r3_dW_le_2 hSne hr' hle2
  · by_cases h3 : dW = 3
    · exact r3_dW_eq_3 hSne hr' h3
    · by_cases h4 : dW = 4
      · exact r3_dW_eq_4 hSne hr' h4
      · have h5 : dW = 5 := by omega
        exact r3_dW_eq_5 hSne hr' h5

end R3Case4

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
