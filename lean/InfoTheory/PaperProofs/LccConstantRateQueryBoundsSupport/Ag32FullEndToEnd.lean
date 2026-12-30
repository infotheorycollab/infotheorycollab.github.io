import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32EndToEnd
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32MinorAndBsc

/-!
# Complete End-to-End Theorem 5 (`thm:ag32`): Exact `bw(M_{r,k}) = 3`, `w*(M_{r,k}) = r (7/3)^k`,
# `Θ` Bounds, Exact MAP-`BSC` Correlation on `M_{r,k}`, and Part 4 (`G₂₄` + Primal–Dual GV)

Closes all four P0-2 scope items for Theorem 5:
1. `Mrk_not_branchwidth_le_two` & `Mrk_wStar_eq`: exact `bw(M_{r,k}) = 3` (via minor-monotonicity
   from `Ag32MinorAndBsc`) and exact fractional blocker packing `w*(M_{r,k}, e) = r * (7/3)^k`.
2. `ag32_bec_theta_end_to_end`: matching `Θ(t (ln t)^{ln(7/3)/ln 3})` lower and upper bounds
   for `BEC(p)` on `M_{r,k}`.
3. `ag32_bsc_map_corr_end_to_end`: exact MAP mean signed target correlation `≥ 1 - η` directly
   on the uniform binary linear view `M_{r,k}` under `BSC(α)` (via `linViewBMS`, `linViewCorr`,
   and `series_linViewMapCorr_ge`), with matching `Θ(t (ln t)^{ln(7/3)/ln 3})` bounds.
4. `general_base_code_end_to_end`, `g24_end_to_end`, and `gv_arbitrary_exponent_end_to_end`:
   general iterated `2`-sum construction `iterCols` preserving constant branchwidth `≤ w`,
   with end-to-end `BEC(p)` error `≤ η` and `BSC(α)` exact MAP correlation `≥ 1 - η`, instantiated
   for both the extended binary Golay code `G₂₄` (`bw ≤ 9`, `γ = ln(23/7)/ln 7`, `Θ`) and the
   primal–dual Gilbert–Varshamov base codes for every `γ > 0`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

lemma matroidRank_congr_columns {E F V : Type*} [DecidableEq F]
    [AddCommGroup V] [Module (ZMod 2) V] {g : E → V} {h : F → V} {e : E ≃ F}
    (hc : ∀ i, g i = h (e i)) (A : Finset E) :
    matroidRank g A = matroidRank h (A.image e) := by
  have he : g '' (A : Set E) = h '' (↑(A.image e) : Set F) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨e i, ⟨i, hi, rfl⟩, (hc i).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, hc i⟩
  unfold matroidRank
  rw [he]

lemma binary_sum_symmDiff {E V : Type*} [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] (A B : Finset E) (g : E → V) :
    (∑ x ∈ A, g x) + (∑ x ∈ B, g x) = ∑ x ∈ symmDiff A B, g x := by
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff,
      ← A.sum_inter_add_sum_sdiff B g, ← B.sum_inter_add_sum_sdiff A g,
      Finset.inter_comm B A, add_add_add_comm, zmod2_add_self_mod, zero_add]


/-! ### 1. Exact `bw(M_{r,k}) = 3` and `w*(M_{r,k}, e) = r * (7/3)^k` -/

/-- Minor-monotonicity for series connections: contracting the `r - 1` copies `i ≠ 0` recovers
`(g, t)` as a minor of `(seriesCols r g, fun _ => t)`, so `bw(g, t) ≤ bw(seriesCols r g, fun _ => t)`. -/
theorem seriesCols_minor_branchwidth_le {r w : ℕ} (hr : 1 ≤ r) {E V : Type*}
    [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (g : E → V) (t : V)
    (ht_span : t ∈ Submodule.span (ZMod 2) (g '' ((Finset.univ : Finset E) : Set E)))
    (hbw : HasBranchwidthLe (extCols (seriesCols r g) (fun _ => t)) w) :
    HasBranchwidthLe (extCols g t) w := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let S : Finset (Option (Fin r × E)) :=
    insert none (Finset.univ.image (fun j : E => some (i₀, j)))
  let C : Finset (Option (Fin r × E)) :=
    Finset.univ.filter (fun x => match x with | none => False | some (i, _) => i ≠ i₀)
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    have hxC' := (Finset.mem_filter.mp hxC).2
    rcases Finset.mem_insert.mp hxS with rfl | hx_img
    · exact hxC'
    · rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩
      exact hxC' rfl
  have hS_ne : S.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  have hminor := minor_branchwidth_le (extCols (seriesCols r g) (fun _ => t)) hdisj hS_ne hbw
  set K : Submodule (ZMod 2) (Fin r → V) :=
    Submodule.span (ZMod 2) (extCols (seriesCols r g) (fun _ => t) '' (C : Set (Option (Fin r × E))))
  -- Bijection e : Option E ≃ ↥S
  let e : Option E ≃ ↥S :=
    { toFun := fun x => match x with
        | none => ⟨none, Finset.mem_insert_self _ _⟩
        | some j => ⟨some (i₀, j), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
      invFun := fun ⟨x, hx⟩ => match x with
        | none => none
        | some (_, j) => some j
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hx_img
        · rfl
        · rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩; rfl }
  -- Linear map φ : V →ₗ (Fin r → V) ⧸ K sending v ↦ K.mkQ (Pi.single i₀ v)
  let φ : V →ₗ[ZMod 2] (Fin r → V) ⧸ K :=
    K.mkQ.comp (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin r => V) i₀)
  -- Every v ∈ K has v i₀ = 0
  have hK_zero : ∀ v ∈ K, v i₀ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, hx, rfl⟩
      have hxC := (Finset.mem_filter.mp hx).2
      cases x with
      | none => exact False.elim hxC
      | some p =>
        dsimp only [extCols, seriesCols]
        exact Pi.single_eq_of_ne (Ne.symm hxC) _
    · rfl
    · intro u w _ _ hu hw; simp [hu, hw]
    · intro c u _ hu; simp [hu]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmem : Pi.single i₀ v ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hv
    have h0 := hK_zero _ hmem
    simpa [Pi.single_eq_same] using h0
  -- For every i ≠ i₀, Pi.single i t ∈ K
  have hsingle_mem : ∀ i : Fin r, i ≠ i₀ → Pi.single i t ∈ K := by
    intro i hi
    have hmem : t ∈ Submodule.span (ZMod 2) (g '' ((Finset.univ : Finset E) : Set E)) := ht_span
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, _, rfl⟩
      exact Submodule.subset_span ⟨some (i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    · simp
    · intro u w _ _ hu hw; rw [Pi.single_add]; exact K.add_mem hu hw
    · intro c u _ hu; rw [Pi.single_smul]; exact K.smul_mem c hu
  -- φ (extCols g t x) = K.mkQ (extCols (seriesCols r g) (fun _ => t) (e x).1)
  have hφ_eq : ∀ x : Option E,
      φ (extCols g t x) = K.mkQ (extCols (seriesCols r g) (fun _ => t) (e x).1) := by
    intro x
    cases x with
    | some j => rfl
    | none =>
      change K.mkQ (Pi.single i₀ t) = K.mkQ (fun _ => t)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : Pi.single i₀ t - (fun _ : Fin r => t) =
          ∑ i ∈ Finset.univ.erase i₀, Pi.single i t := by
        funext i
        rw [Finset.sum_apply]
        by_cases hi : i = i₀
        · subst i
          have h0 : ∑ j ∈ Finset.univ.erase i₀, (Pi.single j t : Fin r → V) i₀ = 0 :=
            Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hj).1) _
          rw [h0, Pi.sub_apply, Pi.single_eq_same, sub_self]
        · rw [Finset.sum_eq_single i]
          · simp [Pi.single_eq_of_ne hi, Pi.single_eq_same, show -t = t from (add_eq_zero_iff_eq_neg.mp (zmod2_add_self_mod t)).symm]
          · intro j _ hji; exact Pi.single_eq_of_ne hji.symm _
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
      rw [hdiff]
      exact K.sum_mem fun i hi => hsingle_mem i (Finset.mem_erase.mp hi).1
  refine branchwidth_congr_rank (extCols g t) (fun x : ↥S => K.mkQ (extCols (seriesCols r g) (fun _ => t) x.1)) e ?_ hminor
  intro A
  unfold matroidRank
  have hmap : (Submodule.span (ZMod 2) (extCols g t '' (A : Set (Option E)))).map φ =
      Submodule.span (ZMod 2) ((fun x : ↥S => K.mkQ (extCols (seriesCols r g) (fun _ => t) x.1)) '' ((A.image e : Finset ↥S) : Set ↥S)) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1; ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, (hφ_eq x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hφ_eq x⟩
  rw [← hmap, finrank_submodule_map_of_injective φ hφ_inj]

/-- Minor-monotonicity for full `2`-sum substitution: given a minimal recovery `R₀` of `t₂`
(i.e. `∑ j ∈ R₀, g₂ j = t₂` and no proper subset of `R₀` sums to `t₂`), contracting `R₀ \ {j₀}`
in each copy and deleting everything outside `R₀` recovers `(g₁, t₁)` as a minor of
`(fullSubstCols g₁ g₂ t₂ φ, (t₁, 0))`. -/
theorem fullSubstCols_minor_branchwidth_le {E₁ E₂ V₁ V₂ : Type*} {w : ℕ}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [Module.Finite (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] [Module.Finite (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (R₀ : Finset E₂) (hR₀_rec : ∑ j ∈ R₀, g₂ j = t₂)
    (hR₀_min : ∀ R ⊂ R₀, ∑ j ∈ R, g₂ j ≠ t₂)
    (hbw : HasBranchwidthLe (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) w) :
    HasBranchwidthLe (extCols g₁ t₁) w := by
  -- Pick j₀ ∈ R₀ (exists since φ t₂ = 1)
  have hR₀_ne : R₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    simp only [Finset.sum_empty] at hR₀_rec
    have := congrArg φ hR₀_rec; rw [map_zero, hφ] at this; exact zero_ne_one this
  obtain ⟨j₀, hj₀⟩ := hR₀_ne
  let R₀' : Finset E₂ := R₀.erase j₀
  let S : Finset (Option (E₁ × E₂)) :=
    insert none (Finset.univ.image (fun a : E₁ => some (a, j₀)))
  let C : Finset (Option (E₁ × E₂)) :=
    ((Finset.univ : Finset E₁) ×ˢ R₀').image some
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]; intro x hxS hxC
    rcases Finset.mem_image.mp hxC with ⟨⟨a, j⟩, haj, rfl⟩
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_product.mp haj).2).1
    rcases Finset.mem_insert.mp hxS with h | hx_img
    · cases h
    · rcases Finset.mem_image.mp hx_img with ⟨a', _, hEq⟩
      exact hj_ne (Prod.mk.inj (Option.some.inj hEq)).2.symm
  have hS_ne : S.Nonempty := ⟨none, Finset.mem_insert_self _ _⟩
  have hminor := minor_branchwidth_le (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0)) hdisj hS_ne hbw
  set K : Submodule (ZMod 2) (V₁ × (E₁ → V₂)) :=
    Submodule.span (ZMod 2) (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) '' (C : Set (Option (E₁ × E₂))))
  let e : Option E₁ ≃ ↥S :=
    { toFun := fun x => match x with
        | none => ⟨none, Finset.mem_insert_self _ _⟩
        | some a => ⟨some (a, j₀), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)⟩
      invFun := fun ⟨x, _⟩ => match x with
        | none => none
        | some (a, _) => some a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        rcases Finset.mem_insert.mp hx with rfl | hx_img
        · rfl
        · rcases Finset.mem_image.mp hx_img with ⟨a, _, rfl⟩; rfl }
  -- Embedding ψ : V₁ →ₗ (V₁ × (E₁ → V₂)) ⧸ K sending v₁ ↦ K.mkQ (v₁, 0)
  let ψ : V₁ →ₗ[ZMod 2] (V₁ × (E₁ → V₂)) ⧸ K := K.mkQ.comp (LinearMap.inl (ZMod 2) V₁ (E₁ → V₂))
  -- Key: if (v₁, 0) ∈ K, then v₁ = 0 (by minimality of R₀!)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v₁ hv₁
    have hmem : (v₁, (0 : E₁ → V₂)) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hv₁
    -- Every element of K is a sum ∑_{p ∈ T} fullSubstCols ... p for some T ⊆ univ ×ˢ R₀'
    have hK_rep : ∀ w ∈ K, ∃ T : Finset (E₁ × E₂), T ⊆ (Finset.univ : Finset E₁) ×ˢ R₀' ∧
        w = ∑ p ∈ T, fullSubstCols g₁ g₂ t₂ φ p := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp [extCols]⟩
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · rintro u₁ u₂ _ _ ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩
        refine ⟨symmDiff T₁ T₂, fun p hp => by
          rcases Finset.mem_symmDiff.mp hp with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hT₁ h1
          · exact hT₂ h2, ?_⟩
        -- Over ZMod 2, ∑_{T₁} + ∑_{T₂} = ∑_{T₁ Δ T₂}
        rw [binary_sum_symmDiff]
      · rintro c u _ ⟨T, hT, rfl⟩
        rcases zmod2_zero_or_one c with rfl | rfl
        · exact ⟨∅, Finset.empty_subset _, by simp⟩
        · exact ⟨T, hT, by simp⟩
    obtain ⟨T, hTsub, hTeq⟩ := hK_rep (v₁, 0) hmem
    have h1 : v₁ = ∑ a : E₁, (∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ T), φ (g₂ j)) • g₁ a := by
      have hfst := congrArg Prod.fst hTeq
      rw [Prod.fst_sum] at hfst
      have hpart : T = Finset.univ.biUnion (fun a : E₁ =>
          (Finset.univ.filter (fun j : E₂ => (a, j) ∈ T)).image (fun j => (a, j))) := by
        ext ⟨a, j⟩; simp
      rw [hpart, Finset.sum_biUnion] at hfst
      · dsimp only at hfst; rw [hfst]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        simp [fullSubstCols, Finset.sum_smul]
      · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro p hpa hpb
        rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
        exact hab (Prod.mk.inj hEq).1.symm
    have h2 : ∀ a : E₁, ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ T), φ (g₂ j) = 0 := by
      intro a
      have hsnd := congrFun (congrArg Prod.snd hTeq) a
      rw [Prod.snd_sum, Finset.sum_apply] at hsnd
      have hfilt : ∑ p ∈ T, (fullSubstCols g₁ g₂ t₂ φ p).2 a =
          ∑ j ∈ Finset.univ.filter (fun j => (a, j) ∈ T), (g₂ j + φ (g₂ j) • t₂) := by
        have hpart : T = Finset.univ.biUnion (fun b : E₁ =>
            (Finset.univ.filter (fun j : E₂ => (b, j) ∈ T)).image (fun j => (b, j))) := by
          ext ⟨b, j⟩; simp
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
            refine Finset.sum_congr rfl fun j _ => by simp [fullSubstCols, Pi.single_eq_same]
          · intro b _ hba
            refine Finset.sum_eq_zero fun p hp => ?_
            rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
            simp [fullSubstCols, Pi.single_eq_of_ne (Ne.symm hba)]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro b _ c _ hbc; rw [Function.onFun, Finset.disjoint_left]; intro p hpb hpc
          rcases Finset.mem_image.mp hpb with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hpc with ⟨_, _, hEq⟩
          exact hbc (Prod.mk.inj hEq).1.symm
      rw [hfilt, Finset.sum_add_distrib, ← Finset.sum_smul] at hsnd
      set Sa := Finset.univ.filter (fun j : E₂ => (a, j) ∈ T)
      rcases zmod2_zero_or_one (∑ j ∈ Sa, φ (g₂ j)) with h0 | h1'
      · exact h0
      · exfalso
        rw [h1', one_smul] at hsnd
        have hrec : ∑ j ∈ Sa, g₂ j = t₂ := by
          have hadd := congrArg (· + t₂) hsnd
          have ht2 : t₂ + t₂ = 0 := by
            have : (2 : ZMod 2) • t₂ = 0 := by
              have h20 : (2 : ZMod 2) = 0 := by decide
              rw [h20, zero_smul]
            simpa [two_smul] using this
          simpa [add_assoc, ht2] using hadd.symm
        have hSa_ssub : Sa ⊂ R₀ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => ?_, fun hEq => ?_⟩
          · exact Finset.erase_subset j₀ R₀ (Finset.mem_product.mp (hTsub (Finset.mem_filter.mp hj).2)).2
          · have hmem' : j₀ ∈ Sa := hEq.symm ▸ hj₀
            exact (Finset.mem_erase.mp (Finset.mem_product.mp (hTsub (Finset.mem_filter.mp hmem').2)).2).1 rfl
        exact hR₀_min Sa hSa_ssub hrec
    rw [h1]; exact Finset.sum_eq_zero fun a _ => by rw [h2 a, zero_smul]
  -- ψ (extCols g₁ t₁ x) = K.mkQ (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (e x).1)
  have hψ_eq : ∀ x : Option E₁,
      ψ (extCols g₁ t₁ x) = K.mkQ (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) (e x).1) := by
    intro x
    cases x with
    | none => rfl
    | some a =>
      change K.mkQ (g₁ a, 0) = K.mkQ (fullSubstCols g₁ g₂ t₂ φ (a, j₀))
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hsum_R0 : ∑ j ∈ R₀, fullSubstCols g₁ g₂ t₂ φ (a, j) = (g₁ a, 0) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; dsimp only [fullSubstCols]
          rw [← Finset.sum_smul, ← map_sum, hR₀_rec, hφ, one_smul]
        · rw [Prod.snd_sum]; funext b; rw [Finset.sum_apply]; dsimp only [fullSubstCols]
          by_cases hb : b = a
          · subst hb
            simp_rw [Pi.single_eq_same]
            rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← map_sum, hR₀_rec, hφ, one_smul]
            have : (2 : ZMod 2) • t₂ = 0 := by
              have h20 : (2 : ZMod 2) = 0 := by decide
              rw [h20, zero_smul]
            simpa [two_smul] using this
          · exact Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne hb _
      have hsplit : (g₁ a, (0 : E₁ → V₂)) - fullSubstCols g₁ g₂ t₂ φ (a, j₀) =
          ∑ j ∈ R₀', fullSubstCols g₁ g₂ t₂ φ (a, j) := by
        rw [← hsum_R0, ← Finset.add_sum_erase _ _ hj₀]
        have h2 : fullSubstCols g₁ g₂ t₂ φ (a, j₀) + fullSubstCols g₁ g₂ t₂ φ (a, j₀) = 0 := by
          have : (2 : ZMod 2) • fullSubstCols g₁ g₂ t₂ φ (a, j₀) = 0 := by
            have h20 : (2 : ZMod 2) = 0 := by decide
            rw [h20, zero_smul]
          simpa [two_smul] using this
        have hsub : ∀ u v : V₁ × (E₁ → V₂), u - v = u + v := fun u v => by
          rw [sub_eq_add_neg]; congr 1
          have : v + v = 0 := by
            have h20 : (2 : ZMod 2) = 0 := by decide
            have : (2 : ZMod 2) • v = 0 := by rw [h20, zero_smul]
            simpa [two_smul] using this
          exact (add_eq_zero_iff_eq_neg.mp this).symm
        rw [hsub, add_comm (fullSubstCols g₁ g₂ t₂ φ (a, j₀)), add_assoc, h2, add_zero]
      rw [hsplit]
      exact K.sum_mem fun j hj => Submodule.subset_span ⟨some (a, j),
        Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨Finset.mem_univ a, hj⟩, rfl⟩, rfl⟩
  refine branchwidth_congr_rank (extCols g₁ t₁)
    (fun x : ↥S => K.mkQ (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) x.1)) e ?_ hminor
  intro A
  unfold matroidRank
  have hmap : (Submodule.span (ZMod 2) (extCols g₁ t₁ '' (A : Set (Option E₁)))).map ψ =
      Submodule.span (ZMod 2) ((fun x : ↥S => K.mkQ (extCols (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) x.1)) ''
        ((A.image e : Finset ↥S) : Set ↥S)) := by
    rw [Submodule.map_span, ← Set.image_comp]
    congr 1; ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, (hψ_eq x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hψ_eq x⟩
  rw [← hmap, finrank_submodule_map_of_injective ψ hψ_inj]

/-- **Theorem 5, Part 1 (`bw(M_{r,k}) ≥ 3`, hence `bw(M_{r,k}) = 3`):**
For every `r ≥ 1` and `k ≥ 1`, `M_{r,k}` does NOT have branchwidth `≤ 2`. -/
theorem Mrk_not_branchwidth_le_two (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ¬ HasBranchwidthLe (extCols (seriesCols r (L7Cols k)) (fun _ => L7Target k)) 2 := by
  intro hbw
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨_, ⟨R₁, _, hR₁⟩, _, _, _, _⟩ := L7_exact_invariants (k' + 1)
  have ht_span : L7Target (k' + 1) ∈ Submodule.span (ZMod 2)
      (L7Cols (k' + 1) '' ((Finset.univ : Finset (L7Elem (k' + 1))) : Set (L7Elem (k' + 1)))) := by
    rw [← hR₁]; exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩
  have hbw_L7 := seriesCols_minor_branchwidth_le hr (L7Cols (k' + 1)) (L7Target (k' + 1)) ht_span hbw
  obtain ⟨hrec_lb, ⟨R₀, hR₀_card, hR₀_rec⟩, _, _, _, _⟩ := L7_exact_invariants k'
  have hR₀_min : ∀ R ⊂ R₀, ∑ j ∈ R, L7Cols k' j ≠ L7Target k' := fun R hR hsum => by
    have h1 := hrec_lb R hsum
    have h2 := Finset.card_lt_card hR
    omega
  have hbw_ag32 := fullSubstCols_minor_branchwidth_le ag32Cols ag32Target (L7Cols k') (L7Target k')
    (L7Phi k') (L7Phi_target k') R₀ hR₀_rec hR₀_min hbw_L7
  -- extCols ag32Cols ag32Target is rank-isomorphic to ag32FullCols
  let e : Fin 8 ≃ Option (Fin 7) :=
    { toFun := fun i => if h : i.1 < 7 then some ⟨i.1, h⟩ else none
      invFun := fun x => match x with | none => 7 | some j => ⟨j.1, by omega⟩
      left_inv := fun i => by by_cases h : i.1 < 7 <;> simp [h]; ext; omega
      right_inv := fun x => by cases x with | none => simp | some j => simp [j.isLt] }
  have hcols_eq : ∀ i : Fin 8, ag32FullCols i = extCols ag32Cols ag32Target (e i) := fun i => by
    fin_cases i <;> rfl
  have hbw_full : HasBranchwidthLe ag32FullCols 2 := by
    refine branchwidth_congr_rank ag32FullCols (extCols ag32Cols ag32Target) e ?_ hbw_ag32
    exact matroidRank_congr_columns (e := e) hcols_eq
  exact ag32_not_branchwidth_le_two hbw_full

/-- **Theorem 5, Part 1 (Exact Fractional Blocker Packing `w*(M_{r,k}, e) = r * (7/3)^k`):** -/
theorem Mrk_wStar_eq (r k : ℕ) (hr : 1 ≤ r) :
    (linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)).wStar (fun _ => 1) =
      (r : ℝ) * ((7 : ℝ) / 3) ^ k := by
  set P := linPortClutter (seriesCols r (L7Cols k)) (fun _ => L7Target k)
  set P₀ := linPortClutter (L7Cols k) (L7Target k)
  obtain ⟨_, _, hblk_lb, _, _, hw₀⟩ := L7_exact_invariants k
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  -- Upper bound: every blocker of M_{r,k} has size ≥ 3^k, so ∑ x_B ≤ (r * 7^k) / 3^k = r * (7/3)^k
  have hub : ∀ w ∈ {w : ℝ | ∃ x, P.IsPacking (fun _ => 1) x ∧ w = ∑ B, x B},
      w ≤ (r : ℝ) * ((7 : ℝ) / 3) ^ k := by
    rintro w ⟨x, hx, rfl⟩
    have hmul : (3 : ℝ) ^ k * ∑ B : Finset (Fin r × L7Elem k), x B ≤ ((r * 7 ^ k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ B : Finset (Fin r × L7Elem k), (3 : ℝ) ^ k * x B
          ≤ ∑ B : Finset (Fin r × L7Elem k), (B.card : ℝ) * x B := by
            refine Finset.sum_le_sum fun B _ => ?_
            by_cases hB : x B = 0
            · rw [hB, mul_zero, mul_zero]
            · have hpos : 0 < x B := lt_of_le_of_ne (hx.1 B) (Ne.symm hB)
              have hblk : P.isBlk B := hx.2.1 B hpos
              change ¬ ∃ R ⊆ Finset.univ \ B, ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k) at hblk
              rw [seriesCols_blocker_iff] at hblk
              obtain ⟨i, hi⟩ := hblk
              have hcard : 3 ^ k ≤ B.card := calc 3 ^ k
                  ≤ (Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ B)).card := hblk_lb _ hi
                _ = ((Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ B)).image (fun j => (i, j))).card :=
                    (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
                _ ≤ B.card := Finset.card_le_card fun p hp => by
                    rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hx.1 B)
        _ = ∑ p : Fin r × L7Elem k, ∑ B ∈ Finset.univ.filter (fun B => p ∈ B), x B := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [show Finset.univ.filter (fun p => p ∈ B) = B by ext p; simp]
        _ ≤ ∑ _p : Fin r × L7Elem k, (1 : ℝ) := Finset.sum_le_sum fun p _ => hx.2.2 p
        _ = ((r * 7 ^ k : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, L7Elem_card k, nsmul_eq_mul, mul_one]
    have hdiv := (le_div_iff₀' h3k_pos).mpr hmul
    have heq : ((r * 7 ^ k : ℕ) : ℝ) / (3 : ℝ) ^ k = (r : ℝ) * ((7 : ℝ) / 3) ^ k := by
      rw [Nat.cast_mul, Nat.cast_pow, div_pow]; ring
    rwa [heq] at hdiv
  -- Nonemptiness of the feasible set (zero packing)
  have hne : {w : ℝ | ∃ x, P.IsPacking (fun _ => 1) x ∧ w = ∑ B, x B}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim, fun _ => by simp⟩, by simp⟩
  -- Lower bound: lift any feasible packing x₀ of L7Cols k to all r series copies
  have hlb : (r : ℝ) * ((7 : ℝ) / 3) ^ k ≤ P.wStar (fun _ => 1) := by
    rw [← hw₀]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlt : P₀.wStar (fun _ => 1) - ε / (r : ℝ) < P₀.wStar (fun _ => 1) := by
      linarith [div_pos hε hr_pos]
    have hne₀ : {w : ℝ | ∃ x, P₀.IsPacking (fun _ => 1) x ∧ w = ∑ B, x B}.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim, fun _ => by simp⟩, by simp⟩
    obtain ⟨w₀, ⟨x₀, hx₀, rfl⟩, hw₀_gt⟩ := exists_lt_of_lt_csSup hne₀ hlt
    -- Lift x₀ to x on Fin r × L7Elem k: x B = ∑ i : Fin r, if B = B₀.image (i, ·) then x₀ B₀ else 0
    let lift (i : Fin r) (B₀ : Finset (L7Elem k)) : Finset (Fin r × L7Elem k) :=
      B₀.image (fun j => (i, j))
    let x : Finset (Fin r × L7Elem k) → ℝ := fun B =>
      ∑ i : Fin r, ∑ B₀ : Finset (L7Elem k), if lift i B₀ = B then x₀ B₀ else 0
    have hx_pack : P.IsPacking (fun _ => 1) x := by
      refine ⟨fun B => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun B₀ _ => by split_ifs; exact hx₀.1 B₀; exact le_rfl,
        fun B hB => ?_, fun ⟨i, j⟩ => ?_⟩
      · -- Some term is positive, so B = lift i B₀ with x₀ B₀ > 0, hence B₀ is a blocker of P₀, so B is a blocker of P
        have hex : ∃ i : Fin r, ∃ B₀ : Finset (L7Elem k), lift i B₀ = B ∧ 0 < x₀ B₀ := by
          by_contra hall; push Not at hall
          have hle0 : x B ≤ 0 := Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun B₀ _ => by
            split_ifs with h
            · exact hall i B₀ h
            · exact le_rfl
          linarith
        obtain ⟨i, B₀, rfl, hx₀_pos⟩ := hex
        change ¬ ∃ R ⊆ Finset.univ \ lift i B₀, ∑ p ∈ R, seriesCols r (L7Cols k) p = (fun _ => L7Target k)
        rw [seriesCols_blocker_iff]; refine ⟨i, ?_⟩
        have hs : Finset.univ.filter (fun j : L7Elem k => (i, j) ∈ lift i B₀) = B₀ := by ext j; simp [lift]
        rw [hs]; exact hx₀.2.1 B₀ hx₀_pos
      · -- Load at (i, j) equals ∑_{B₀ ∋ j} x₀ B₀ ≤ 1
        have hload : ∑ B ∈ Finset.univ.filter (fun B => (i, j) ∈ B), x B =
            ∑ B₀ ∈ Finset.univ.filter (fun B₀ => j ∈ B₀), x₀ B₀ := by
          dsimp [x]
          rw [Finset.sum_comm]
          have hterm : ∀ i' : Fin r,
              ∑ B ∈ Finset.univ.filter (fun B => (i, j) ∈ B),
                ∑ B₀ : Finset (L7Elem k), (if lift i' B₀ = B then x₀ B₀ else 0) =
              if i' = i then ∑ B₀ ∈ Finset.univ.filter (fun B₀ => j ∈ B₀), x₀ B₀ else 0 := by
            intro i'
            rw [Finset.sum_comm]
            have hinner : ∀ B₀ : Finset (L7Elem k),
                ∑ B ∈ Finset.univ.filter (fun B => (i, j) ∈ B), (if lift i' B₀ = B then x₀ B₀ else 0) =
                if (i, j) ∈ lift i' B₀ then x₀ B₀ else 0 := fun B₀ => by
              by_cases hmem : (i, j) ∈ lift i' B₀
              · rw [if_pos hmem, Finset.sum_eq_single (lift i' B₀)]
                · simp
                · intro B _ hB; simp [hB.symm]
                · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)).elim
              · rw [if_neg hmem]
                refine Finset.sum_eq_zero fun B hB => ?_
                have hneB : lift i' B₀ ≠ B := fun hEq => hmem (hEq ▸ (Finset.mem_filter.mp hB).2)
                simp [hneB]
            simp_rw [hinner]
            by_cases hi' : i' = i
            · subst hi'; rw [if_pos rfl, ← Finset.sum_filter]
              refine Finset.sum_congr (by ext B₀; simp [lift]) (fun _ _ => rfl)
            · rw [if_neg hi']
              refine Finset.sum_eq_zero fun B₀ _ => ?_
              have hnot : (i, j) ∉ lift i' B₀ := by simp [lift, hi']
              simp [hnot]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ i]; simp
        rw [hload]; exact hx₀.2.2 j
    have hx_sum : ∑ B : Finset (Fin r × L7Elem k), x B = (r : ℝ) * ∑ B₀ : Finset (L7Elem k), x₀ B₀ := by
      dsimp [x]; rw [Finset.sum_comm]
      have hterm : ∀ i : Fin r, ∑ B : Finset (Fin r × L7Elem k),
          ∑ B₀ : Finset (L7Elem k), (if lift i B₀ = B then x₀ B₀ else 0) = ∑ B₀, x₀ B₀ := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B₀ _ => by rw [Finset.sum_ite_eq Finset.univ (lift i B₀)]; simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hle_sup : ∑ B : Finset (Fin r × L7Elem k), x B ≤ P.wStar (fun _ => 1) :=
      le_csSup ⟨(r : ℝ) * ((7 : ℝ) / 3) ^ k, hub⟩ ⟨x, hx_pack, rfl⟩
    rw [hx_sum] at hle_sup
    have hmul : (r : ℝ) * (P₀.wStar (fun _ => 1) - ε / (r : ℝ)) < (r : ℝ) * ∑ B₀, x₀ B₀ :=
      mul_lt_mul_of_pos_left hw₀_gt hr_pos
    have hcancel : (r : ℝ) * (P₀.wStar (fun _ => 1) - ε / (r : ℝ)) = (r : ℝ) * P₀.wStar (fun _ => 1) - ε := by
      field_simp [hr_pos.ne']
    linarith
  exact le_antisymm (csSup_le hne hub) hlb

/-! ### 2. Matching `Θ` Bounds for `BEC(p)` on `M_{r,k}` (Theorem 5, Part 2) -/

/-- **Theorem 5, Part 2 (Matching `Θ` Scaling for `BEC(p)` on `M_{r,k}`):**
For every `p ∈ (0, 1/2)` and `η ∈ (0, 1)`, there exist `c > 0` and `C > 0` such that for every
`t ≥ 2`, there exist `r ≥ 1, k ≥ 1` with `d = r * 3^k ≥ t`, `becBlockProb ≤ η`, and
`c * t * (ln t)^{ln(7/3)/ln 3} ≤ r * 7^k ≤ C * t * (ln t)^{ln(7/3)/ln 3}`. -/
theorem ag32_bec_theta_end_to_end {p η : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        r = (t + 3 ^ k - 1) / 3 ^ k ∧
        a * Real.log (t : ℝ) ≤ (3 : ℝ) ^ k ∧ (3 : ℝ) ^ k ≤ b * Real.log (t : ℝ) ∧
        t ≤ r * 3 ^ k ∧
        becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p ≤ η ∧
        c * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) ≤ ((r * 7 ^ k : ℕ) : ℝ) ∧
        ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) := by
  obtain ⟨k₀, hk₀⟩ := ag32_bec_reaches_threshold hp0 hp1 (show (0 : ℝ) < 1 / (2 * Real.sqrt 7) by positivity)
  set γ : ℝ := Real.log (7 / 3 : ℝ) / Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog3_pos
  set Kη : ℝ := (2 + Real.log (1 / η) / Real.log 2) / Real.log 2
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  have hKη_pos : 0 < Kη := by dsimp [Kη]; positivity
  let c : ℝ := (1 / Real.log 2) ^ γ
  let C : ℝ := (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (3 * Kη) ^ γ
  refine ⟨1 / Real.log 2, by positivity, (3 : ℝ)^k₀ * (3 * Kη), by positivity,
    c, by dsimp [c]; positivity, C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  set L : ℝ := Real.log ((t : ℝ) / η) / Real.log 2
  have hL_pos : 0 < L := div_pos (Real.log_pos (by rw [one_lt_div hη0]; linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht])) hlog2_pos
  set j : ℕ := max 1 (Nat.ceil (Real.log (max 1 L) / Real.log 3))
  set k : ℕ := k₀ + j
  set r : ℕ := (t + 3 ^ k - 1) / 3 ^ k
  have hj1 : 1 ≤ j := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) h3k_pos
  have hd_ge : t ≤ r * 3 ^ k := by
    have hdiv := Nat.div_add_mod (t + 3 ^ k - 1) (3 ^ k)
    have hmod := Nat.mod_lt (t + 3 ^ k - 1) (show 0 < 3 ^ k by omega)
    have hcomm : r * 3 ^ k = 3 ^ k * ((t + 3 ^ k - 1) / 3 ^ k) := mul_comm _ _
    omega
  have hr_le_t : r ≤ t := by
    dsimp [r]
    have hsub : t + 3 ^ k - 1 ≤ t * 3 ^ k := by
      have : t + 3 ^ k ≤ t * 3 ^ k + 1 := by nlinarith
      omega
    calc (t + 3 ^ k - 1) / 3 ^ k ≤ (t * 3 ^ k) / 3 ^ k := Nat.div_le_div_right hsub
      _ = t := Nat.mul_div_cancel t (by omega)
  have h3j_ge : L ≤ (3 : ℝ) ^ j := by
    have hj_ge : Real.log (max 1 L) / Real.log 3 ≤ (j : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : Real.log (max 1 L) ≤ Real.log 3 * (j : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hlog3_pos).mp hj_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast] at h2
    exact le_trans (le_max_right _ _) h2
  have hbec_le : becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p ≤ η := by
    have h1 := series_becBlockProb_le r (L7Cols k) (L7Target k) hp0.le (by linarith)
    rw [L7_becBlockProb_eq k p] at h1
    have hiter : ag32BecPoly^[k] p = ag32BecPoly^[j] (ag32BecPoly^[k₀] p) := by
      rw [show k = j + k₀ by omega, Function.iterate_add_apply]
    rw [hiter] at h1
    have hmem0 := ag32_bec_iter_mem hp0.le hp1 k₀
    have hdec := ag32_bec_iter_decay hmem0.1 hk₀ j
    have hpow2 : (1 / 2 : ℝ) ^ (3 ^ j) ≤ η / (t : ℝ) := by
      have hlog_le : Real.log ((t : ℝ) / η) ≤ Real.log 2 * ((3 ^ j : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right (by exact_mod_cast h3j_ge : L ≤ ((3 ^ j : ℕ) : ℝ)) hlog2_pos.le
        rw [div_mul_cancel₀ _ hlog2_pos.ne'] at this; rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (div_pos ht_pos hη0), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
      rw [one_div_pow, one_div, inv_le_comm₀ (by positivity) (div_pos hη0 ht_pos)]
      simpa [inv_div] using hexp
    have hs7 : (1 : ℝ) ≤ Real.sqrt 7 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    calc becBlockProb (seriesCols r (L7Cols k)) (fun _ => L7Target k) p
        ≤ (r : ℝ) * ag32BecPoly^[j] (ag32BecPoly^[k₀] p) := h1
      _ ≤ (t : ℝ) * ((1 / Real.sqrt 7) * (1 / 2 : ℝ) ^ (3 ^ j)) :=
          mul_le_mul hr_le' hdec (ag32_bec_iter_mem hmem0.1 (lt_of_le_of_lt hk₀ (by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            linarith [show (1 : ℝ) < Real.sqrt 7 by rw [Real.lt_sqrt (by norm_num)]; norm_num])) j).1 ht_pos.le
      _ ≤ (t : ℝ) * (1 * (η / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (div_le_one_of_le₀ hs7 (by positivity)) hpow2 (by positivity) zero_le_one) ht_pos.le
      _ = η := by field_simp [ht_pos.ne']
  have h73_pow : ((7 / 3 : ℝ) ^ j) = ((3 : ℝ) ^ j) ^ γ := by
    rw [← Real.rpow_natCast (7 / 3 : ℝ) j, ← Real.rpow_natCast (3 : ℝ) j, ← Real.rpow_mul (by norm_num)]
    have heq : (7 / 3 : ℝ) = (3 : ℝ) ^ γ := by
      dsimp [γ]; rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3_pos.ne', Real.exp_log (by norm_num)]
    conv_lhs => rw [heq]
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have hL_ge : (1 / Real.log 2) * Real.log (t : ℝ) ≤ L := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
      rw [one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_right (div_nonneg hlogη_nn hlog2_pos.le)
  -- Lower bound: r * 7^k = (r * 3^k) * (7/3)^k ≥ t * (7/3)^j ≥ t * (L)^γ ≥ c * t * (log t)^γ
  have hm_lb : c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ ≤ ((r * 7 ^ k : ℕ) : ℝ) := by
    have h73j_ge : c * (Real.log (t : ℝ)) ^ γ ≤ (7 / 3 : ℝ) ^ j := by
      rw [h73_pow]; dsimp [c]; rw [← Real.mul_rpow (by positivity) hlogt_pos.le]
      exact Real.rpow_le_rpow (by positivity) (le_trans hL_ge h3j_ge) hγ_pos.le
    have h73k_ge : (7 / 3 : ℝ) ^ j ≤ (7 / 3 : ℝ) ^ k := by
      rw [show k = k₀ + j from rfl, pow_add]
      have h1 : (1 : ℝ) ≤ (7 / 3 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 3) j]
    have hd_ge' : (t : ℝ) ≤ (r : ℝ) * (3 : ℝ) ^ k := by exact_mod_cast hd_ge
    calc c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ
        = (t : ℝ) * (c * (Real.log (t : ℝ)) ^ γ) := by ring
      _ ≤ ((r : ℝ) * (3 : ℝ) ^ k) * (7 / 3 : ℝ) ^ k :=
          mul_le_mul hd_ge' (le_trans h73j_ge h73k_ge) (by positivity) (by positivity)
      _ = ((r * 7 ^ k : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, div_pow]; push_cast; field_simp
  -- Upper bound (identical to ag32_bec_end_to_end)
  have h3j_le : (3 : ℝ) ^ j ≤ 3 * (1 + L) := by
    by_cases h1 : Nat.ceil (Real.log (max 1 L) / Real.log 3) ≤ 1
    · rw [show j = 1 from max_eq_left h1, pow_one]; linarith
    · have hj_eq : j = Nat.ceil (Real.log (max 1 L) / Real.log 3) := max_eq_right (by omega)
      have hj_lt : (j : ℝ) < Real.log (max 1 L) / Real.log 3 + 1 := by
        rw [hj_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog3_pos.le)
      have h1' : Real.log 3 * (j : ℝ) ≤ Real.log (max 1 L) + Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hj_lt.le hlog3_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog3_pos.ne', one_mul] at this; rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, Real.exp_add,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_log (by norm_num)] at hexp
      linarith [max_le (show (1 : ℝ) ≤ 1 + L by linarith) (show L ≤ 1 + L by linarith)]
  have h1L_le : 1 + L ≤ Kη * Real.log (t : ℝ) := by
    have hL_eq : L = Real.log (t : ℝ) / Real.log 2 + Real.log (1 / η) / Real.log 2 := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
    rw [hL_eq]
    have hratio : 1 ≤ Real.log (t : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have h1 : 1 + Real.log (1 / η) / Real.log 2 ≤ (1 + Real.log (1 / η) / Real.log 2) * (Real.log (t : ℝ) / Real.log 2) := by
      nlinarith [div_nonneg hlogη_nn hlog2_pos.le]
    dsimp [Kη]; ring_nf at h1 ⊢; linarith
  have h73_le : (7 / 3 : ℝ) ^ j ≤ (3 * Kη) ^ γ * (Real.log (t : ℝ)) ^ γ := by
    rw [h73_pow, ← Real.mul_rpow (by positivity) hlogt_pos.le]
    exact Real.rpow_le_rpow (by positivity) (le_trans h3j_le (by linarith)) hγ_pos.le
  have hm_ub : ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
    have hr_le_real : (r : ℝ) ≤ (t : ℝ) / (3 : ℝ) ^ k + 1 := by
      have hdiv' : (r : ℝ) * (3 : ℝ) ^ k ≤ (t : ℝ) + (3 : ℝ) ^ k := by
        exact_mod_cast le_trans (Nat.div_mul_le_self (t + 3 ^ k - 1) (3 ^ k)) (Nat.sub_le _ _)
      have h3k_rpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      have := (le_div_iff₀ h3k_rpos).mpr hdiv'
      rwa [add_div, div_self h3k_rpos.ne'] at this
    have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := le_trans (Real.log_le_sub_one_of_pos ht_pos) (by linarith)
    have h3j_le_t : (3 : ℝ) ^ j ≤ 3 * Kη * (t : ℝ) := by
      calc (3 : ℝ) ^ j ≤ 3 * (1 + L) := h3j_le
        _ ≤ 3 * (Kη * Real.log (t : ℝ)) := by linarith
        _ ≤ 3 * (Kη * (t : ℝ)) := by nlinarith [hKη_pos]
        _ = 3 * Kη * (t : ℝ) := by ring
    have h1_le_3k0 : (1 : ℝ) ≤ (3 : ℝ) ^ k₀ := by exact_mod_cast Nat.one_le_pow k₀ 3 (by omega)
    have h7k_split : ((7 : ℝ) ^ k) = (7 : ℝ) ^ k₀ * (3 : ℝ) ^ j * (7 / 3 : ℝ) ^ j := by
      rw [show k = k₀ + j from rfl, pow_add, div_pow]; field_simp
    have h73k_split : (7 / 3 : ℝ) ^ k = (7 / 3 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j := by
      rw [show k = k₀ + j from rfl, pow_add]
    have h73_k0_le : (7 / 3 : ℝ) ^ k₀ ≤ (7 : ℝ) ^ k₀ := by
      rw [div_pow]; exact div_le_self (by positivity) h1_le_3k0
    calc ((r * 7 ^ k : ℕ) : ℝ)
        = (r : ℝ) * (7 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((t : ℝ) / (3 : ℝ) ^ k + 1) * (7 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr_le_real (by positivity)
      _ = (t : ℝ) * (7 / 3 : ℝ) ^ k + (7 : ℝ) ^ k := by rw [add_mul, one_mul, div_pow]; ring
      _ = (t : ℝ) * (7 / 3 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j + (7 : ℝ) ^ k₀ * (3 : ℝ) ^ j * (7 / 3 : ℝ) ^ j := by
          rw [h73k_split, h7k_split]; ring
      _ ≤ (t : ℝ) * (7 : ℝ) ^ k₀ * (7 / 3 : ℝ) ^ j + (7 : ℝ) ^ k₀ * (3 * Kη * (t : ℝ)) * (7 / 3 : ℝ) ^ j := by gcongr
      _ = (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (t : ℝ) * (7 / 3 : ℝ) ^ j := by ring
      _ ≤ (1 + 3 * Kη) * (7 : ℝ) ^ k₀ * (t : ℝ) * ((3 * Kη) ^ γ * (Real.log (t : ℝ)) ^ γ) :=
          mul_le_mul_of_nonneg_left h73_le (by positivity)
      _ = C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C]; ring
  refine ⟨r, k, hr1, hk1, rfl, ?_, ?_, hd_ge, hbec_le, hm_lb, hm_ub⟩
  · exact (hL_ge.trans h3j_ge).trans (pow_le_pow_right₀ (by norm_num) (show j ≤ k by omega))
  · rw [show k = k₀ + j from rfl, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3j_le.trans (by linarith)) (by positivity)

/-! ### 3. Exact MAP-`BSC(α)` Mean Signed Target Correlation on `M_{r,k}` (Theorem 5, Part 3) -/

instance L7Vec.instFintype : ∀ k, Fintype (L7Vec k)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | k + 1 => letI := L7Vec.instFintype k; inferInstanceAs (Fintype ((Fin 4 → ZMod 2) × (Fin 7 → L7Vec k)))

lemma L7Target_ne_zero : ∀ k, L7Target k ≠ 0
  | 0 => by decide
  | k + 1 => fun h => by
      have h1 : ag32Target = 0 := (Prod.mk.inj h).1
      exact absurd (congrFun h1 0) (by decide)

/-- Base case `k = 0`: `(linViewBMS (L7Cols 0) (L7Target 0) α).bhatt = 2√(α(1 - α))`. -/
lemma linViewBMS_L7_bhatt_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (linViewBMS (L7Cols 0) (L7Target 0) α hα0 hα1 (L7Target_ne_zero 0)).bhatt =
      2 * Real.sqrt (α * (1 - α)) := by
  have hS0 : (dualFinset (ZMod 2)).filter (fun ψ => ψ (1 : ZMod 2) = 0) = {0} := by
    apply Finset.ext; intro ψ; simp only [Finset.mem_filter, Finset.mem_singleton, mem_dualFinset, true_and]
    constructor
    · intro h; apply LinearMap.ext; intro x; rcases zmod2_zero_or_one x with rfl | rfl
      · simp
      · exact h
    · rintro rfl; rfl
  have hS1 : (dualFinset (ZMod 2)).filter (fun ψ => ψ (1 : ZMod 2) = 1) = {LinearMap.id} := by
    apply Finset.ext; intro ψ; simp only [Finset.mem_filter, Finset.mem_singleton, mem_dualFinset, true_and]
    constructor
    · intro h; apply LinearMap.ext; intro x; rcases zmod2_zero_or_one x with rfl | rfl
      · simp
      · exact h
    · rintro rfl; rfl
  change (linViewBMS (fun _ : Fin 1 => (1 : ZMod 2)) 1 α hα0 hα1 one_ne_zero).bhatt = _
  simp only [BMSChannel.bhatt, linViewBMS, hS0, hS1, Finset.card_singleton,
    Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]
  let e : (Fin 1 → ZMod 2) ≃ ZMod 2 :=
    { toFun := fun y => y 0
      invFun := fun b _ => b
      left_inv := fun y => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_one, LinearMap.zero_apply, LinearMap.id_apply]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp [bscKernel, mul_comm]; ring

/-- Exact `L₇` Bhattacharyya step directly on `linViewBMS (L7Cols k)`:
`Z(L₇^{∘ (k+1)}) ≤ 8 * Z(L₇^{∘ k})^3`. -/
theorem linViewBMS_L7_bhatt_step (k : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (linViewBMS (L7Cols (k + 1)) (L7Target (k + 1)) α hα0 hα1 (L7Target_ne_zero (k + 1))).bhatt ≤
      8 * (linViewBMS (L7Cols k) (L7Target k) α hα0 hα1 (L7Target_ne_zero k)).bhatt ^ 3 := by
  have hcard : (dualFinset (Fin 4 → ZMod 2)).card ≤ 2 * 8 := by
    let f : ((Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2) → Fin 4 → ZMod 2 :=
      fun ψ r => ψ (Pi.single r 1)
    have hf : Function.Injective f := by
      intro ψ φ h
      apply LinearMap.ext
      intro v
      have hv : v = ∑ r : Fin 4, v r • Pi.single r (1 : ZMod 2) := by
        funext s; rw [Finset.sum_apply, Finset.sum_eq_single s]
        · simp
        · intro r _ hrs; simp [Pi.single_eq_of_ne (Ne.symm hrs)]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hv, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, map_smul, show ψ (Pi.single r 1) = φ (Pi.single r 1) from congrFun h r]
    rw [← Finset.card_image_of_injective _ hf]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide)
  have hstep := linViewBMS_fullSubst_bhatt_le (M := 8) (d₀ := 3) ag32Cols ag32Target
    (L7Cols k) (L7Target k) (L7Phi k) (L7Phi_target k) α hα0 hα1 (by decide)
    (L7Target_ne_zero k) (fun B hB => by
      obtain ⟨r, hr⟩ := (ag32_blocker_iff_contains_line B).mp hB
      exact (ag32Lines_card r).symm.le.trans (Finset.card_le_card hr)) (Or.inr hcard)
  norm_num only [Nat.cast_ofNat] at hstep
  exact hstep

/-- The threshold on crossover probability in Theorem 5, part 3. -/
lemma ag32_bsc_threshold_iff {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    α < (1 - Real.sqrt (7/8)) / 2 ↔ 2 * Real.sqrt (α * (1 - α)) < (Real.sqrt 8)⁻¹ := by
  have h : α < (1 - Real.sqrt (7/8)) / 2 ↔ Real.sqrt (7/8) < 1 - 2*α := by
    constructor <;> intro h <;> linarith
  rw [h, ← sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith), Real.sq_sqrt (by norm_num),
      ← sq_lt_sq₀ (show 0 ≤ 2 * Real.sqrt (α * (1 - α)) by positivity) (by positivity),
      mul_pow, Real.sq_sqrt (mul_nonneg h0 (by linarith)), inv_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> nlinarith

/-- **Theorem 5, Part 3 (End-to-End Exact MAP Mean Signed Target Correlation on `M_{r,k}` with `Θ` Bounds):**
For every `α ∈ (0, 1/2)` with `2√(α(1-α)) < 1/√8` and every `η ∈ (0, 1)`, there exist `c, C > 0`
such that for every `t ≥ 2`, there exist `r, k ≥ 1` with `d = r * 3^k ≥ t`, exact MAP mean signed
target correlation `≥ 1 - η` directly on the uniform linear view `M_{r,k}` under `BSC(α)`, and
`c * t * (ln t)^{ln(7/3)/ln 3} ≤ r * 7^k ≤ C * t * (ln t)^{ln(7/3)/ln 3}`. -/
theorem ag32_bsc_map_corr_end_to_end {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hZ0 : 2 * Real.sqrt (α * (1 - α)) < (Real.sqrt 8)⁻¹) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℕ, 2 ≤ t →
      ∃ r k : ℕ, 1 ≤ r ∧ 1 ≤ k ∧
        t ≤ r * 3 ^ k ∧
        (∃ htr : (fun _ : Fin r => L7Target k) ≠ 0,
          1 - η ≤ linViewCorr (seriesCols r (L7Cols k)) (fun _ => L7Target k) α
            (linViewMapDec (seriesCols r (L7Cols k)) (fun _ => L7Target k) α hα0.le (by linarith) htr)) ∧
        c * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) ≤ ((r * 7 ^ k : ℕ) : ℝ) ∧
        ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ (Real.log (7 / 3 : ℝ) / Real.log 3) := by
  set Z₀ : ℝ := 2 * Real.sqrt (α * (1 - α))
  set ρ : ℝ := Real.sqrt 8 * Z₀
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hZ0_pos : 0 < Z₀ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hα0 (by linarith)))
  have hρ_pos : 0 < ρ := mul_pos hs8_pos hZ0_pos
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; rw [← lt_div_iff₀' hs8_pos, one_div]; exact hZ0
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_lt_div hρ_pos]; exact hρ_lt1)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := log_two_pos
  set γ : ℝ := Real.log (7 / 3 : ℝ) / Real.log 3
  have hγ_pos : 0 < γ := div_pos (Real.log_pos (by norm_num)) hlog3_pos
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [one_le_div hη0]; linarith)
  set K : ℝ := (1 + Real.log (1 / η) / Real.log (1 / ρ)) / Real.log 2 + 1 / Real.log (1 / ρ)
  have hK_pos : 0 < K :=
    add_pos (div_pos (by linarith [div_nonneg hlogη_nn hlogρ_pos.le]) hlog2_pos) (div_pos one_pos hlogρ_pos)
  let c : ℝ := (1 / Real.log (1 / ρ)) ^ γ
  let C : ℝ := (1 + 3 * K) * (3 * K) ^ γ
  refine ⟨c, by dsimp [c]; positivity, C, by dsimp [C]; positivity, ?_⟩
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  set L : ℝ := Real.log ((t : ℝ) / η) / Real.log (1 / ρ)
  have h1_lt_tη : 1 < (t : ℝ) / η := by rw [one_lt_div hη0]; linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  have hL_pos : 0 < L := div_pos (Real.log_pos h1_lt_tη) hlogρ_pos
  set k : ℕ := max 1 (Nat.ceil (Real.log (max 1 L) / Real.log 3))
  set r : ℕ := (t + 3 ^ k - 1) / 3 ^ k
  have hk1 : 1 ≤ k := le_max_left _ _
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) h3k_pos
  have hd_ge : t ≤ r * 3 ^ k := by
    have hdiv := Nat.div_add_mod (t + 3 ^ k - 1) (3 ^ k)
    have hmod := Nat.mod_lt (t + 3 ^ k - 1) (show 0 < 3 ^ k by omega)
    have hcomm : r * 3 ^ k = 3 ^ k * ((t + 3 ^ k - 1) / 3 ^ k) := mul_comm _ _
    omega
  have hr_le_t : r ≤ t := by
    dsimp [r]
    have hsub : t + 3 ^ k - 1 ≤ t * 3 ^ k := by
      have : t + 3 ^ k ≤ t * 3 ^ k + 1 := by nlinarith
      omega
    calc (t + 3 ^ k - 1) / 3 ^ k ≤ (t * 3 ^ k) / 3 ^ k := Nat.div_le_div_right hsub
      _ = t := Nat.mul_div_cancel t (by omega)
  have hZk_le : (linViewBMS (L7Cols k) (L7Target k) α hα0.le (by linarith) (L7Target_ne_zero k)).bhatt ≤
      (Real.sqrt 8)⁻¹ * ρ ^ (3 ^ k) := by
    have hdec := ag32_bsc_iter_decay
      (fun m => (linViewBMS (L7Cols m) (L7Target m) α hα0.le (by linarith) (L7Target_ne_zero m)).bhatt)
      (fun m => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (fun m => linViewBMS_L7_bhatt_step m hα0.le (by linarith)) k
    exact hdec.trans_eq (congrArg (fun z : ℝ => (Real.sqrt 8)⁻¹ * (Real.sqrt 8 * z) ^ (3 ^ k : ℕ))
      (linViewBMS_L7_bhatt_zero hα0.le (by linarith)))
  have h3k_ge : L ≤ (3 : ℝ) ^ k := by
    have hk_ge : Real.log (max 1 L) / Real.log 3 ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : Real.log (max 1 L) ≤ Real.log 3 * (k : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hlog3_pos).mp hk_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast] at h2
    exact le_trans (le_max_right _ _) h2
  have hρ_pow_le : ρ ^ (3 ^ k) ≤ η / (t : ℝ) := by
    have hlog_le : Real.log ((t : ℝ) / η) ≤ Real.log (1 / ρ) * ((3 ^ k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by exact_mod_cast h3k_ge : L ≤ ((3 ^ k : ℕ) : ℝ)) hlogρ_pos.le
      rw [div_mul_cancel₀ _ hlogρ_pos.ne'] at this; rwa [mul_comm] at this
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos ht_pos hη0), Real.exp_mul, Real.exp_log (div_pos one_pos hρ_pos), Real.rpow_natCast] at hexp
    rw [one_div_pow] at hexp
    have hinv : (η / (t : ℝ))⁻¹ ≤ (ρ ^ (3 ^ k))⁻¹ := by simpa [inv_div] using hexp
    exact (inv_le_inv₀ (div_pos hη0 ht_pos) (pow_pos hρ_pos _)).mp hinv
  have hcorr : ∀ htr : (fun _ : Fin r => L7Target k) ≠ 0,
      1 - η ≤ linViewCorr (seriesCols r (L7Cols k)) (fun _ => L7Target k) α
        (linViewMapDec (seriesCols r (L7Cols k)) (fun _ => L7Target k) α hα0.le (by linarith) htr) := by
    intro htr
    have hge := series_linViewMapCorr_ge hr1 (L7Cols k) (L7Target k) α hα0.le (by linarith) (L7Target_ne_zero k)
    have hs8_ge1 : (1 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv8 : (Real.sqrt 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs8_ge1
    have hr_le' : (r : ℝ) ≤ (t : ℝ) := by exact_mod_cast hr_le_t
    have h2r_le : (r : ℝ) * (linViewBMS (L7Cols k) (L7Target k) α hα0.le (by linarith) (L7Target_ne_zero k)).bhatt ≤ η := by
      calc (r : ℝ) * (linViewBMS (L7Cols k) (L7Target k) α hα0.le (by linarith) (L7Target_ne_zero k)).bhatt
        ≤ (t : ℝ) * ((Real.sqrt 8)⁻¹ * ρ ^ (3 ^ k)) :=
            mul_le_mul hr_le' hZk_le (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) ht_pos.le
        _ ≤ (t : ℝ) * (1 * (η / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hinv8 hρ_pow_le (pow_nonneg hρ_pos.le _) zero_le_one) ht_pos.le
        _ = η := by field_simp [ht_pos.ne']
    exact (sub_le_sub_left h2r_le 1).trans hge
  have h73_pow : ((7 / 3 : ℝ) ^ k) = ((3 : ℝ) ^ k) ^ γ := by
    rw [← Real.rpow_natCast (7 / 3 : ℝ) k, ← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num)]
    have heq : (7 / 3 : ℝ) = (3 : ℝ) ^ γ := by
      dsimp [γ]; rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog3_pos.ne', Real.exp_log (by norm_num)]
    conv_lhs => rw [heq]
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  have hm_lb : c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ ≤ ((r * 7 ^ k : ℕ) : ℝ) := by
    have hL_ge : (1 / Real.log (1 / ρ)) * Real.log (t : ℝ) ≤ L := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
      rw [one_div, inv_mul_eq_div]
      exact le_add_of_nonneg_right (div_nonneg hlogη_nn hlogρ_pos.le)
    have h73k_ge : c * (Real.log (t : ℝ)) ^ γ ≤ (7 / 3 : ℝ) ^ k := by
      rw [h73_pow]; dsimp [c]; rw [← Real.mul_rpow (by positivity) hlogt_pos.le]
      exact Real.rpow_le_rpow (by positivity) (le_trans hL_ge h3k_ge) hγ_pos.le
    have hd_ge' : (t : ℝ) ≤ (r : ℝ) * (3 : ℝ) ^ k := by exact_mod_cast hd_ge
    calc c * (t : ℝ) * (Real.log (t : ℝ)) ^ γ
        = (t : ℝ) * (c * (Real.log (t : ℝ)) ^ γ) := by ring
      _ ≤ ((r : ℝ) * (3 : ℝ) ^ k) * (7 / 3 : ℝ) ^ k :=
          mul_le_mul hd_ge' h73k_ge (by positivity) (by positivity)
      _ = ((r * 7 ^ k : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_pow, div_pow]; push_cast; field_simp
  have h3k_le : (3 : ℝ) ^ k ≤ 3 * (1 + L) := by
    by_cases h1 : Nat.ceil (Real.log (max 1 L) / Real.log 3) ≤ 1
    · rw [show k = 1 from max_eq_left h1, pow_one]; linarith
    · have hk_eq : k = Nat.ceil (Real.log (max 1 L) / Real.log 3) := max_eq_right (by omega)
      have hk_lt : (k : ℝ) < Real.log (max 1 L) / Real.log 3 + 1 := by
        rw [hk_eq]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog3_pos.le)
      have h1' : Real.log 3 * (k : ℝ) ≤ Real.log (max 1 L) + Real.log 3 := by
        have := mul_le_mul_of_nonneg_right hk_lt.le hlog3_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog3_pos.ne', one_mul] at this; rwa [mul_comm] at this
      have hexp := Real.exp_le_exp.mpr h1'
      rw [Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, Real.exp_add,
          Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), Real.exp_log (by norm_num)] at hexp
      linarith [max_le (show (1 : ℝ) ≤ 1 + L by linarith) (show L ≤ 1 + L by linarith)]
  have h1L_le : 1 + L ≤ K * Real.log (t : ℝ) := by
    have hL_eq : L = Real.log (t : ℝ) / Real.log (1 / ρ) + Real.log (1 / η) / Real.log (1 / ρ) := by
      dsimp [L]; rw [div_eq_mul_inv (t : ℝ) η, Real.log_mul ht_pos.ne' (inv_ne_zero hη0.ne'), ← one_div, add_div]
    rw [hL_eq]
    have hratio : 1 ≤ Real.log (t : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have h1 : 1 + Real.log (1 / η) / Real.log (1 / ρ) ≤
        (1 + Real.log (1 / η) / Real.log (1 / ρ)) * (Real.log (t : ℝ) / Real.log 2) := by
      nlinarith [div_nonneg hlogη_nn hlogρ_pos.le]
    dsimp [K]; ring_nf at h1 ⊢; linarith
  have h73_le : (7 / 3 : ℝ) ^ k ≤ (3 * K) ^ γ * (Real.log (t : ℝ)) ^ γ := by
    rw [h73_pow, ← Real.mul_rpow (by positivity) hlogt_pos.le]
    exact Real.rpow_le_rpow (by positivity) (le_trans h3k_le (by linarith)) hγ_pos.le
  have hm_ub : ((r * 7 ^ k : ℕ) : ℝ) ≤ C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by
    have hr_le_real : (r : ℝ) ≤ (t : ℝ) / (3 : ℝ) ^ k + 1 := by
      have hdiv' : (r : ℝ) * (3 : ℝ) ^ k ≤ (t : ℝ) + (3 : ℝ) ^ k := by
        exact_mod_cast le_trans (Nat.div_mul_le_self (t + 3 ^ k - 1) (3 ^ k)) (Nat.sub_le _ _)
      have h3k_rpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      have := (le_div_iff₀ h3k_rpos).mpr hdiv'
      rwa [add_div, div_self h3k_rpos.ne'] at this
    have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := le_trans (Real.log_le_sub_one_of_pos ht_pos) (by linarith)
    have h3k_le_t : (3 : ℝ) ^ k ≤ 3 * K * (t : ℝ) := by
      calc (3 : ℝ) ^ k ≤ 3 * (1 + L) := h3k_le
        _ ≤ 3 * (K * Real.log (t : ℝ)) := by linarith
        _ ≤ 3 * (K * (t : ℝ)) := by nlinarith [hK_pos]
        _ = 3 * K * (t : ℝ) := by ring
    calc ((r * 7 ^ k : ℕ) : ℝ)
        = (r : ℝ) * (7 : ℝ) ^ k := by push_cast; rfl
      _ ≤ ((t : ℝ) / (3 : ℝ) ^ k + 1) * (7 : ℝ) ^ k := mul_le_mul_of_nonneg_right hr_le_real (by positivity)
      _ = ((t : ℝ) + (3 : ℝ) ^ k) * (7 / 3 : ℝ) ^ k := by rw [div_pow]; field_simp
      _ ≤ ((t : ℝ) + 3 * K * (t : ℝ)) * (7 / 3 : ℝ) ^ k := by gcongr
      _ = (1 + 3 * K) * (t : ℝ) * (7 / 3 : ℝ) ^ k := by ring
      _ ≤ (1 + 3 * K) * (t : ℝ) * ((3 * K) ^ γ * (Real.log (t : ℝ)) ^ γ) :=
          mul_le_mul_of_nonneg_left h73_le (by positivity)
      _ = C * (t : ℝ) * (Real.log (t : ℝ)) ^ γ := by dsimp [C]; ring
  have htr : (fun _ : Fin r => L7Target k) ≠ 0 :=
    fun h => L7Target_ne_zero k (congrFun h ⟨0, by omega⟩)
  exact ⟨r, k, hr1, hk1, hd_ge, ⟨htr, hcorr htr⟩, hm_lb, hm_ub⟩

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
