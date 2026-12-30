import InfoTheory.PaperProofs.MrdAgreementProcessSupport.Fourier

/-!
# Extra Agreements Inside a Direct Span and Lemma 2 (`lem:extra`)

Establishes:
- `card_linMap_domRestrict_eq`: number of `A : F^n →ₗ F^m` extending a fixed linear map on a
  subspace `S` is `Q^{n - dim S}`.
- Independence and uniform label distribution on any ordered direct family of `t`-subspaces.
- Conditional match probability `1/Q` for spaces meeting `S = ⨁ U_i` in dimension `1 ≤ j < t`.
- Fourier inversion for spaces contained in `S`, vanishing for singular coordinate projections,
  embedding-averaged Cauchy–Schwarz bound via Lemma 1 (`lem:energy`), and counting of
  invertible-projection subspaces.
- **Lemma 2** (`lem:extra`): expected number of additional matched spaces meeting `S`
  nontrivially, averaged over a uniform direct family and its labels, is at most
  `δ_s = 2 λ q^{-n/2} + 4 s^2 q^{4 - n/2}` for `R = ⌊n / (2t)⌋ ≥ 12` and `1 ≤ s < R`.
-/

namespace InfoTheory.PaperProofs.MrdAgreementProcess

open scoped BigOperators
open Classical

section DirectFamilyIndependence

variable {F : Type*} [Field F] [Fintype F]

/-- Whether a `t`-subspace `U` is matched by some codeword `B ∈ C` for received matrix `A`. -/
def isMatched {n m t : ℕ} (C : Finset (LinMap F n m)) (A : LinMap F n m)
    (U : Grassmannian F n t) : Prop :=
  ∃ B ∈ C, A.domRestrict U.1 = B.domRestrict U.1

/-- For any subspace `S ≤ F^n` and any `f : S →ₗ F^m`, the number of `A : F^n →ₗ F^m`
extending `f` is `Q^{n - dim S}`. -/
lemma card_linMap_domRestrict_eq {n m : ℕ} (S : Submodule F (Fin n → F))
    (f : S →ₗ[F] (Fin m → F)) :
    (Finset.univ.filter (fun A : LinMap F n m => A.domRestrict S = f)).card =
      (Fintype.card F ^ m) ^ (n - Module.finrank F S) := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
  have hdimK : Module.finrank F K = n - Module.finrank F S := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hK
    rw [Module.finrank_fin_fun] at h1
    omega
  rw [← hdimK, ← card_linearMap_submodule K m, ← Fintype.card_coe]
  let e : (S × K) ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl S K hK
  refine Fintype.card_congr ?_
  refine Equiv.ofBijective
    (fun A => A.1.domRestrict K)
    ⟨?_, ?_⟩
  · intro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ hKeq
    have hS₁ : A₁.domRestrict S = f := (Finset.mem_filter.mp hA₁).2
    have hS₂ : A₂.domRestrict S = f := (Finset.mem_filter.mp hA₂).2
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u, k⟩, rfl⟩ := e.surjective x
    change A₁ ((u : Fin n → F) + (k : Fin n → F)) = A₂ ((u : Fin n → F) + (k : Fin n → F))
    rw [map_add, map_add]
    have hu : A₁ u = A₂ u := by
      have h1 := LinearMap.congr_fun (hS₁.trans hS₂.symm) u
      simpa using h1
    have hk : A₁ k = A₂ k := by
      have h1 := LinearMap.congr_fun hKeq k
      simpa using h1
    rw [hu, hk]
  · intro g
    let A : LinMap F n m := (LinearMap.coprod f g).comp e.symm.toLinearMap
    have hAS : A.domRestrict S = f := by
      ext u i
      have hpre : e.symm (u : Fin n → F) = (u, 0) := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        change (u : Fin n → F) = (u : Fin n → F) + 0
        simp
      change ((LinearMap.coprod f g) (e.symm (u : Fin n → F))) i = f u i
      rw [hpre]
      simp [LinearMap.coprod_apply]
    have hAK : A.domRestrict K = g := by
      ext k i
      have hpre : e.symm (k : Fin n → F) = (0, k) := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply]
        change (k : Fin n → F) = 0 + (k : Fin n → F)
        simp
      change ((LinearMap.coprod f g) (e.symm (k : Fin n → F))) i = g k i
      rw [hpre]
      simp [LinearMap.coprod_apply]
    exact ⟨⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS⟩⟩, hAK⟩

/-- Direct sum equivalence `(∀ i : Fin s, (U i).1) ≃ₗ[F] ⨆ i, (U i).1` for a direct family `U`. -/
noncomputable def directSumEquiv {n t s : ℕ}
    (U : Fin s → Grassmannian F n t) (hU : IsDirectFamily U) :
    (∀ i : Fin s, (U i).1) ≃ₗ[F] ↥(⨆ i : Fin s, (U i).1) := by
  let S : Submodule F (Fin n → F) := ⨆ i : Fin s, (U i).1
  let sumMap : (∀ i : Fin s, (U i).1) →ₗ[F] S :=
    LinearMap.lsum F (fun i : Fin s => (U i).1) F
      (fun i => Submodule.inclusion (le_iSup (fun j : Fin s => (U j).1) i))
  have hsurj : Function.Surjective sumMap := by
    rw [← LinearMap.range_eq_top]
    have hmap : (LinearMap.range sumMap).map S.subtype = S := by
      apply le_antisymm
      · rintro _ ⟨⟨v, hv⟩, _, rfl⟩; exact hv
      · change (⨆ i : Fin s, (U i).1) ≤ Submodule.map S.subtype (LinearMap.range sumMap)
        rw [iSup_le_iff]
        intro i v hv
        refine ⟨⟨v, Submodule.mem_iSup_of_mem i hv⟩, ⟨Pi.single i ⟨v, hv⟩, ?_⟩, rfl⟩
        apply Subtype.ext
        simp only [sumMap, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Submodule.coe_sum]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, map_zero, ZeroMemClass.coe_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    ext ⟨v, hv⟩
    simp only [Submodule.mem_top, iff_true]
    have hv' : v ∈ (LinearMap.range sumMap).map S.subtype := hmap.symm ▸ hv
    obtain ⟨w, hw, hwv⟩ := hv'
    have hweq : w = ⟨v, hv⟩ := Subtype.ext hwv
    exact hweq ▸ hw
  have hcard : Fintype.card (∀ i : Fin s, (U i).1) = Fintype.card S := by
    rw [Fintype.card_pi, card_submodule n S, hU]
    have h1 : ∀ i : Fin s, Fintype.card (U i).1 = Fintype.card F ^ t := fun i => by
      rw [card_submodule n (U i).1, (U i).2]
    simp_rw [h1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  exact LinearEquiv.ofBijective sumMap
    ((Fintype.bijective_iff_surjective_and_card sumMap).mpr ⟨hsurj, hcard⟩)

/-- The unique linear map `S →ₗ F^m` on `S = ⨆ i, U i` agreeing with `B i` on each `U i`. -/
noncomputable def directGlueMap {n m t s : ℕ}
    (U : Fin s → Grassmannian F n t) (hU : IsDirectFamily U)
    (B : Fin s → LinMap F n m) : ↥(⨆ i : Fin s, (U i).1) →ₗ[F] (Fin m → F) :=
  (LinearMap.lsum F (fun i : Fin s => (U i).1) F
    (fun i => (B i).domRestrict (U i).1)).comp (directSumEquiv U hU).symm.toLinearMap

/-- `A` agrees with `B i` on `U i` for all `i` iff `A|_S = directGlueMap U hU B`. -/
lemma domRestrict_iSup_eq_directGlueMap_iff {n m t s : ℕ}
    (U : Fin s → Grassmannian F n t) (hU : IsDirectFamily U)
    (B : Fin s → LinMap F n m) (A : LinMap F n m) :
    A.domRestrict (⨆ i : Fin s, (U i).1) = directGlueMap U hU B ↔
      ∀ i : Fin s, A.domRestrict (U i).1 = (B i).domRestrict (U i).1 := by
  let eS := directSumEquiv U hU
  have heS_single : ∀ (i : Fin s) (u : (U i).1),
      (eS (Pi.single i u) : Fin n → F) = u.1 := by
    intro i u
    simp only [eS, directSumEquiv, LinearEquiv.ofBijective_apply, LinearMap.lsum_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.coe_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero, ZeroMemClass.coe_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hglue_single : ∀ (i : Fin s) (u : (U i).1),
      directGlueMap U hU B (eS (Pi.single i u)) = B i u.1 := by
    intro i u
    unfold directGlueMap
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [eS.symm_apply_apply]
    simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  constructor
  · intro h i
    ext u r
    have h1 := LinearMap.congr_fun h (eS (Pi.single i u))
    have h2 : A.domRestrict (⨆ j : Fin s, (U j).1) (eS (Pi.single i u)) = A u.1 := by
      change A (eS (Pi.single i u) : Fin n → F) = A u.1
      rw [heS_single]
    rw [h2, hglue_single] at h1
    exact congrFun h1 r
  · intro hall
    apply LinearMap.ext
    intro w
    obtain ⟨x, rfl⟩ := eS.surjective w
    have hx : x = ∑ i : Fin s, Pi.single i (x i) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact Pi.single_eq_of_ne (Ne.symm hji) _
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have heS_sum : eS x = ∑ i : Fin s, eS (Pi.single i (x i)) := by
      conv_lhs => rw [hx]
      exact map_sum eS.toLinearMap _ _
    rw [heS_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : A.domRestrict (⨆ j : Fin s, (U j).1) (eS (Pi.single i (x i))) = A (x i).1 := by
      change A (eS (Pi.single i (x i)) : Fin n → F) = A (x i).1
      rw [heS_single]
    rw [h1, hglue_single]
    exact LinearMap.congr_fun (hall i) (x i)

/-- Number of matrices `A ∈ Hom(F^n, F^m)` matching a prescribed codeword tuple `B`
on an ordered direct family `U : Fin s → G(n, t)` is `Q^{n - s*t}`. -/
lemma card_agree_direct_tuple {n m t s : ℕ}
    (U : Fin s → Grassmannian F n t) (hU : IsDirectFamily U)
    (B : Fin s → LinMap F n m) :
    (Finset.univ.filter (fun A : LinMap F n m =>
      ∀ i : Fin s, A.domRestrict (U i).1 = (B i).domRestrict (U i).1)).card =
      (Fintype.card F ^ m) ^ (n - s * t) := by
  have hfilt : Finset.univ.filter (fun A : LinMap F n m =>
      ∀ i : Fin s, A.domRestrict (U i).1 = (B i).domRestrict (U i).1) =
      Finset.univ.filter (fun A : LinMap F n m =>
        A.domRestrict (⨆ i : Fin s, (U i).1) = directGlueMap U hU B) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (domRestrict_iSup_eq_directGlueMap_iff U hU B A).symm
  rw [hfilt, card_linMap_domRestrict_eq, hU]

/-- For a direct family `U : Fin s → G(n, k+1)`, the number of `A` matching all `s` spaces
with codewords from `C` is `Q^{n - s}` (so `Pr(allMatched U A) = Q^{-s}`). -/
lemma card_allMatched_direct {n m k s : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk : k < n) (hst : s * (k + 1) ≤ n)
    (U : Fin s → Grassmannian F n (k + 1)) (hU : IsDirectFamily U) :
    (Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U i))).card =
      (Fintype.card F ^ m) ^ (n - s) := by
  -- Partition by the unique tuple `B : Fin s → C` matching `A` on `U`.
  let parts : (Fin s → { B : LinMap F n m // B ∈ C }) → Finset (LinMap F n m) :=
    fun B => Finset.univ.filter (fun A : LinMap F n m =>
      ∀ i : Fin s, A.domRestrict (U i).1 = (B i).1.domRestrict (U i).1)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s → { B : LinMap F n m // B ∈ C })) parts := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    apply hne
    funext i
    apply Subtype.ext
    exact match_unique hC hk (B₁ i).2 (B₂ i).2
      ((Finset.mem_filter.mp hA₁).2 i) ((Finset.mem_filter.mp hA₂).2 i)
  have hunion : Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U i)) =
      Finset.univ.biUnion parts := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, parts]
    constructor
    · intro h
      have h' : ∀ i : Fin s, ∃ B ∈ C, A.domRestrict (U i).1 = B.domRestrict (U i).1 := h
      choose B hBC hBeq using h'
      exact ⟨fun i => ⟨B i, hBC i⟩, fun i => hBeq i⟩
    · rintro ⟨B, hB⟩ i
      exact ⟨(B i).1, (B i).2, hB i⟩
  rw [hunion, Finset.card_biUnion hdisj]
  have hcard_part : ∀ B : Fin s → { B : LinMap F n m // B ∈ C },
      (parts B).card = (Fintype.card F ^ m) ^ (n - s * (k + 1)) :=
    fun B => card_agree_direct_tuple U hU (fun i => (B i).1)
  simp_rw [hcard_part, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]
  simp only [Fintype.card_coe, hC.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_add]
  congr 1
  have h1 : k * s + (n - s * (k + 1)) = n - s := by
    have : s * (k + 1) = k * s + s := by ring
    omega
  exact h1

/-- Conditional match count for a space `W` meeting `S = ⨆ U_i` in dimension `1 ≤ j < t`:
for every fixed `B : Fin s → C`, the number of `A` matching `B` on `U` AND matching `W`
is `Q^{n - s*t - 1}` (conditional probability `1/Q`). -/
lemma card_partial_match {n m k s : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk : k < n) (hst : (s + 1) * (k + 1) ≤ n)
    (U : Fin s → Grassmannian F n (k + 1)) (hU : IsDirectFamily U)
    (B : Fin s → LinMap F n m)
    (W : Grassmannian F n (k + 1))
    (hWnotle : ¬ (W.1 ≤ ⨆ i : Fin s, (U i).1)) :
    (Finset.univ.filter (fun A : LinMap F n m =>
      (∀ i : Fin s, A.domRestrict (U i).1 = (B i).domRestrict (U i).1) ∧
      isMatched C A W)).card = (Fintype.card F ^ m) ^ (n - s * (k + 1) - 1) := by
  let S : Submodule F (Fin n → F) := ⨆ i : Fin s, (U i).1
  let fB : S →ₗ[F] (Fin m → F) := directGlueMap U hU B
  let I : Submodule F (Fin n → F) := W.1 ⊓ S
  let j : ℕ := Module.finrank F I
  have hjk : j ≤ k := by
    have hlt : j < k + 1 := by
      have hle : Module.finrank F I ≤ Module.finrank F W.1 := Submodule.finrank_mono inf_le_left
      rw [W.2] at hle
      by_contra hge
      have heq : Module.finrank F I = Module.finrank F W.1 := by omega
      have hIeqW : I = W.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left heq
      have hWleS : W.1 ≤ S := hIeqW ▸ inf_le_right
      exact hWnotle hWleS
    omega
  -- Filter to codewords `B' ∈ C` agreeing with `fB` on `I = W ⊓ S`.
  let fBI : I →ₗ[F] (Fin m → F) := fB.comp (Submodule.inclusion inf_le_right)
  let Ccompat : Finset (LinMap F n m) := C.filter (fun B' => B'.domRestrict I = fBI)
  have hCcompat_card : Ccompat.card = (Fintype.card F ^ m) ^ (k - j) :=
    mrd_card_extensions hC (le_of_lt hk) rfl hjk fBI
  -- For each `B' ∈ Ccompat`, count `A` with `A|_S = fB` and `A|_W = B'|_W`.
  let partW : LinMap F n m → Finset (LinMap F n m) := fun B' =>
    Finset.univ.filter (fun A : LinMap F n m =>
      A.domRestrict S = fB ∧ A.domRestrict W.1 = B'.domRestrict W.1)
  have hdisj : Set.PairwiseDisjoint (Ccompat : Set (LinMap F n m)) partW := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA₁ hA₂
    exact hne (match_unique hC hk (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1
      (Finset.mem_filter.mp hA₁).2.2 (Finset.mem_filter.mp hA₂).2.2)
  have hunion : Finset.univ.filter (fun A : LinMap F n m =>
      (∀ i : Fin s, A.domRestrict (U i).1 = (B i).domRestrict (U i).1) ∧ isMatched C A W) =
      Ccompat.biUnion partW := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hAU, B', hB'C, hAW⟩
      have hAS := (domRestrict_iSup_eq_directGlueMap_iff U hU B A).mpr hAU
      refine ⟨B', Finset.mem_filter.mpr ⟨hB'C, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAS, hAW⟩⟩
      ext ⟨v, hv⟩ r
      have h1 := LinearMap.congr_fun hAW ⟨v, hv.1⟩
      have h2 := LinearMap.congr_fun hAS ⟨v, hv.2⟩
      exact congrFun (h1.symm.trans h2) r
    · rintro ⟨B', hB'comp, hApart⟩
      have hB'C := (Finset.mem_filter.mp hB'comp).1
      obtain ⟨hAS, hAW⟩ := (Finset.mem_filter.mp hApart).2
      exact ⟨(domRestrict_iSup_eq_directGlueMap_iff U hU B A).mp hAS, B', hB'C, hAW⟩
  rw [hunion, Finset.card_biUnion hdisj]
  -- For each `B' ∈ Ccompat`, `fB` and `B'|_W` agree on `W ⊓ S`, hence glue to a unique map on `S ⊔ W`.
  have hpart_card : ∀ B' ∈ Ccompat,
      (partW B').card = (Fintype.card F ^ m) ^ (n - (s * (k + 1) + (k + 1) - j)) := by
    intro B' hB'
    have hcompat : B'.domRestrict I = fBI := (Finset.mem_filter.mp hB').2
    -- Extend `I` to a complement `K_W` inside `W` (or just glue `fB` on `S` and `B'` on `W` via a complement of `S ⊓ W` in `W`).
    obtain ⟨KW, hKW⟩ := Submodule.exists_isCompl (I.comap W.1.subtype)
    let KW' : Submodule F (Fin n → F) := KW.map W.1.subtype
    have hdisjSK : Disjoint S KW' := by
      rw [Submodule.disjoint_def]
      intro v hvS hvK
      obtain ⟨w, hwK, rfl⟩ := hvK
      have hwI : w ∈ I.comap W.1.subtype := ⟨w.2, hvS⟩
      have hw0 : w ∈ (I.comap W.1.subtype) ⊓ KW := ⟨hwI, hwK⟩
      rw [hKW.disjoint.eq_bot, Submodule.mem_bot] at hw0
      simp [hw0]
    have hsupSK : S ⊔ KW' = S ⊔ W.1 := by
      apply le_antisymm
      · exact sup_le le_sup_left (le_trans (by rintro _ ⟨w, _, rfl⟩; exact w.2) le_sup_right)
      · refine sup_le le_sup_left ?_
        intro v hvW
        have htop : (⟨v, hvW⟩ : W.1) ∈ (I.comap W.1.subtype) ⊔ KW := by
          rw [hKW.sup_eq_top]; trivial
        obtain ⟨u, huI, k₀, hk₀, huk⟩ := Submodule.mem_sup.mp htop
        have hv_eq : v = (u : Fin n → F) + (k₀ : Fin n → F) := (congrArg Subtype.val huk).symm
        rw [hv_eq]
        exact Submodule.add_mem_sup huI.2 ⟨k₀, hk₀, rfl⟩
    -- Build glued linear map `g : (S ⊔ W.1) →ₗ F^m` agreeing with `fB` on `S` and `B'` on `W.1`.
    have hSWdim : Module.finrank F ↥(S ⊔ W.1) = s * (k + 1) + (k + 1) - j := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S W.1
      have hinf : S ⊓ W.1 = I := inf_comm S W.1
      rw [hinf, hU, W.2] at h1
      omega
    -- Construct `eSK : (S × KW') ≃ₗ (S ⊔ W.1)` via `hdisjSK` and `hsupSK`.
    have hSK_uniq : ∀ v : ↥(S ⊔ W.1), ∃! p : S × KW', (p.1 : Fin n → F) + (p.2 : Fin n → F) = v.1 := by
      intro ⟨v, hv⟩
      rw [← hsupSK] at hv
      obtain ⟨u, hu, k₀, hk₀, huk⟩ := Submodule.mem_sup.mp hv
      refine ⟨(⟨u, hu⟩, ⟨k₀, hk₀⟩), huk, ?_⟩
      rintro ⟨⟨u', hu'⟩, ⟨k₀', hk₀'⟩⟩ h'
      have hdiff : u' - u = k₀ - k₀' := by
        have : u' + k₀' = u + k₀ := h'.trans huk.symm
        rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using this
      have hmem : u' - u ∈ S ⊓ KW' := ⟨S.sub_mem hu' hu, hdiff ▸ KW'.sub_mem hk₀ hk₀'⟩
      rw [hdisjSK.eq_bot, Submodule.mem_bot] at hmem
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem))
        (Subtype.ext (sub_eq_zero.mp (hdiff ▸ hmem)).symm)
    let eSK : (S × KW') ≃ₗ[F] ↥(S ⊔ W.1) :=
      LinearEquiv.ofBijective
        (LinearMap.coprod (Submodule.inclusion le_sup_left)
          (Submodule.inclusion (le_trans (by rintro _ ⟨w, _, rfl⟩; exact w.2) le_sup_right)))
        ⟨fun ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h =>
          (hSK_uniq ⟨(u₂ : Fin n → F) + (k₂ : Fin n → F), by
            rw [← hsupSK]; exact Submodule.add_mem_sup u₂.2 k₂.2⟩).unique
            (congrArg Subtype.val h) rfl,
        fun v => let ⟨p, hp, _⟩ := hSK_uniq v; ⟨p, Subtype.ext hp⟩⟩
    let g : ↥(S ⊔ W.1) →ₗ[F] (Fin m → F) :=
      (LinearMap.coprod fB (B'.domRestrict KW')).comp eSK.symm.toLinearMap
    have hgS : ∀ u : S, g ⟨u.1, Submodule.mem_sup_left u.2⟩ = fB u := by
      intro u
      have hpre : eSK.symm ⟨u.1, Submodule.mem_sup_left u.2⟩ = (u, 0) := by
        apply eSK.injective
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        change (u : Fin n → F) = (u : Fin n → F) + 0
        simp
      change (LinearMap.coprod fB (B'.domRestrict KW')) (eSK.symm ⟨u.1, Submodule.mem_sup_left u.2⟩) = fB u
      rw [hpre]
      simp [LinearMap.coprod_apply]
    have hgK : ∀ k₀ : KW', g ⟨k₀.1, hsupSK ▸ Submodule.mem_sup_right k₀.2⟩ = B' k₀.1 := by
      intro k₀
      have hpre : eSK.symm ⟨k₀.1, hsupSK ▸ Submodule.mem_sup_right k₀.2⟩ = (0, k₀) := by
        apply eSK.injective
        rw [LinearEquiv.apply_symm_apply]
        apply Subtype.ext
        change (k₀ : Fin n → F) = 0 + (k₀ : Fin n → F)
        simp
      change (LinearMap.coprod fB (B'.domRestrict KW')) (eSK.symm ⟨k₀.1, _⟩) = B' k₀.1
      rw [hpre]
      simp [LinearMap.coprod_apply]
    have hgW : ∀ w : W.1, g ⟨w.1, Submodule.mem_sup_right w.2⟩ = B' w.1 := by
      intro w
      have htop : w ∈ (I.comap W.1.subtype) ⊔ KW := by rw [hKW.sup_eq_top]; trivial
      obtain ⟨u, huI, k₀, hk₀, huk⟩ := Submodule.mem_sup.mp htop
      have hweq : (⟨w.1, Submodule.mem_sup_right w.2⟩ : ↥(S ⊔ W.1)) =
          ⟨u.1, Submodule.mem_sup_left huI.2⟩ + ⟨k₀.1, hsupSK ▸ Submodule.mem_sup_right ⟨k₀, hk₀, rfl⟩⟩ := by
        apply Subtype.ext
        exact (congrArg Subtype.val huk).symm
      rw [hweq, map_add, hgS ⟨u.1, huI.2⟩, hgK ⟨k₀.1, ⟨k₀, hk₀, rfl⟩⟩]
      have huB' : fB ⟨u.1, huI.2⟩ = B' u.1 := by
        have h1 := LinearMap.congr_fun hcompat ⟨u.1, huI⟩
        exact h1.symm
      rw [huB', ← map_add]
      congr 1
      exact congrArg Subtype.val huk
    have hfilt : partW B' = Finset.univ.filter (fun A : LinMap F n m => A.domRestrict (S ⊔ W.1) = g) := by
      ext A
      simp only [partW, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hAS, hAW⟩
        apply LinearMap.ext
        rintro ⟨v, hv⟩
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
        have hsplit : (⟨u + w, hv⟩ : ↥(S ⊔ W.1)) =
            ⟨u, Submodule.mem_sup_left hu⟩ + ⟨w, Submodule.mem_sup_right hw⟩ := Subtype.ext rfl
        rw [hsplit, map_add, map_add, hgS ⟨u, hu⟩, hgW ⟨w, hw⟩]
        have h1 : A u = fB ⟨u, hu⟩ := LinearMap.congr_fun hAS ⟨u, hu⟩
        have h2 : A w = B' w := LinearMap.congr_fun hAW ⟨w, hw⟩
        change A u + A w = fB ⟨u, hu⟩ + B' w
        rw [h1, h2]
      · intro hAg
        constructor
        · ext u r
          have h1 := LinearMap.congr_fun hAg ⟨u.1, Submodule.mem_sup_left u.2⟩
          rw [hgS u] at h1
          exact congrFun h1 r
        · ext w r
          have h1 := LinearMap.congr_fun hAg ⟨w.1, Submodule.mem_sup_right w.2⟩
          rw [hgW w] at h1
          exact congrFun h1 r
    rw [hfilt, card_linMap_domRestrict_eq, hSWdim]
  rw [Finset.sum_congr rfl hpart_card, Finset.sum_const, smul_eq_mul, hCcompat_card, ← pow_add]
  congr 1
  have hst1 : (s + 1) * (k + 1) = s * (k + 1) + (k + 1) := by ring
  omega

end DirectFamilyIndependence

section FourierInsideSpan

variable {F : Type*} [Field F] [Fintype F]

/-- Fourier inversion formula (eq. `eq:inversion`): for a fixed injective `G : F^t →ₗ F^n`
and fixed maps `D : Fin s → LinMap F t n`, the fraction of codeword tuples `B : Fin s → C`
for which `∑ i, B i ∘ D i` equals `B' ∘ G` for some `B' ∈ C` is
`(1 / Q) * ∑_{P : F^m →ₗ F^t} conj(b_P(G)) * ∏ i, b_P(D i)`. -/
lemma fourier_inversion_inside {n m k s : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk : k < n) (χ : AddChar F ℂ) (hχ : ∃ a : F, χ a ≠ 1)
    (G : LinMap F (k + 1) n) (hG : Function.Injective G)
    (D : Fin s → LinMap F (k + 1) n) :
    (((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
        ∃ B' ∈ C, B'.comp G = ∑ i : Fin s, (B i).1.comp (D i))).card : ℝ) /
      ((C.card : ℝ) ^ s) : ℂ) =
      (1 / ((Fintype.card F : ℂ) ^ m)) *
        ∑ P : LinMap F m (k + 1),
          starRingEnd ℂ (bP χ C P G) * ∏ i : Fin s, bP χ C P (D i) := by
  let t := k + 1
  have hCpos : 0 < C.card := Finset.card_pos.mpr (mrd_nonempty hC)
  have hCne : (C.card : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hCpos)
  have hQne : ((Fintype.card F : ℂ) ^ m) ≠ 0 :=
    pow_ne_zero m (by exact_mod_cast (ne_of_gt (Fintype.card_pos (α := F))))
  have hcardP : (Fintype.card (LinMap F m t) : ℂ) = ((Fintype.card F : ℂ) ^ m) ^ t := by
    have h1 := card_linMap (F := F) m t
    have h2 : (Fintype.card F ^ t) ^ m = (Fintype.card F ^ m) ^ t := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h2] at h1
    exact_mod_cast h1
  have hcardC : (C.card : ℂ) = ((Fintype.card F : ℂ) ^ m) ^ k := by exact_mod_cast hC.1
  -- For each `B : Fin s → C`, at most one `B' ∈ C` satisfies `B' ∘ G = ∑ i, B_i ∘ D_i`.
  have huniq : ∀ (B : Fin s → { B : LinMap F n m // B ∈ C }) (B₁ B₂ : LinMap F n m),
      B₁ ∈ C → B₂ ∈ C →
      B₁.comp G = ∑ i : Fin s, (B i).1.comp (D i) →
      B₂.comp G = ∑ i : Fin s, (B i).1.comp (D i) → B₁ = B₂ := by
    intro B B₁ B₂ hB₁ hB₂ h1 h2
    have hdom : B₁.domRestrict (LinearMap.range G) = B₂.domRestrict (LinearMap.range G) := by
      ext ⟨v, ⟨x, rfl⟩⟩ r
      have hx : B₁ (G x) = B₂ (G x) := LinearMap.congr_fun (h1.trans h2.symm) x
      exact congrFun hx r
    have hdim : Module.finrank F (LinearMap.range G) = k + 1 := by
      rw [LinearMap.finrank_range_of_inj hG, Module.finrank_fin_fun]
    exact match_unique hC hk (U := ⟨LinearMap.range G, hdim⟩) hB₁ hB₂ hdom.symm rfl
  -- Count pairs `(B, B')` with `B' ∘ G = ∑ i, B_i ∘ D_i` via Fourier inversion over `P : F^m →ₗ F^t`.
  have hcount :
      ((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
        ∃ B' ∈ C, B'.comp G = ∑ i : Fin s, (B i).1.comp (D i))).card : ℂ) *
        (Fintype.card (LinMap F m t) : ℂ) =
      ∑ P : LinMap F m t,
        (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp G))) *
          ∏ i : Fin s, (∑ Bi ∈ C, χ (linTrace ((P.comp Bi).comp (D i)))) := by
    -- Expand the RHS by pushing sums inside.
    have hprod : ∀ P : LinMap F m t,
        ∏ i : Fin s, (∑ Bi ∈ C, χ (linTrace ((P.comp Bi).comp (D i)))) =
          ∑ B : Fin s → { B : LinMap F n m // B ∈ C },
            χ (linTrace (P.comp (∑ i : Fin s, (B i).1.comp (D i)))) := by
      intro P
      have hsub : ∀ i : Fin s,
          ∑ Bi ∈ C, χ (linTrace ((P.comp Bi).comp (D i))) =
            ∑ Bi : { B : LinMap F n m // B ∈ C }, χ (linTrace ((P.comp Bi.1).comp (D i))) := by
        intro i
        exact (Finset.sum_coe_sort C (fun Bi => χ (linTrace ((P.comp Bi).comp (D i))))).symm
      simp_rw [hsub]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hmap_sum : ∀ (S : Finset (Fin s)) (f : Fin s → F),
          χ (∑ i ∈ S, f i) = ∏ i ∈ S, χ (f i) := by
        intro S f
        induction S using Finset.induction_on with
        | empty => simp [AddChar.map_zero_eq_one]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
      rw [← hmap_sum Finset.univ (fun i => linTrace ((P.comp (B i).1).comp (D i)))]
      congr 1
      have hcomp_sum : P.comp (∑ i : Fin s, (B i).1.comp (D i)) =
          ∑ i : Fin s, P.comp ((B i).1.comp (D i)) := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      rw [hcomp_sum]
      have htr : linTrace (∑ i : Fin s, P.comp ((B i).1.comp (D i))) =
          ∑ i : Fin s, linTrace (P.comp ((B i).1.comp (D i))) := by
        unfold linTrace
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [LinearMap.sum_apply, Finset.sum_apply]
      rw [htr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.comp_assoc]
    simp_rw [hprod]
    have hRHS_expand :
        ∑ P : LinMap F m t,
          (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp G))) *
            (∑ B : Fin s → { B : LinMap F n m // B ∈ C },
              χ (linTrace (P.comp (∑ i : Fin s, (B i).1.comp (D i))))) =
        ∑ B : Fin s → { B : LinMap F n m // B ∈ C },
          ∑ B' ∈ C, ∑ P : LinMap F m t,
            χ (linTrace (P.comp ((∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G))) := by
      have h1 : ∀ P : LinMap F m t,
          (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp G))) *
            (∑ B : Fin s → { B : LinMap F n m // B ∈ C },
              χ (linTrace (P.comp (∑ i : Fin s, (B i).1.comp (D i))))) =
          ∑ B : Fin s → { B : LinMap F n m // B ∈ C },
            ∑ B' ∈ C, χ (linTrace (P.comp ((∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G))) := by
        intro P
        rw [Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B' _ => ?_
        rw [← AddChar.map_add_eq_mul, add_comm, ← sub_eq_add_neg, ← linTrace_sub,
          LinearMap.comp_assoc, ← LinearMap.comp_sub]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => Finset.sum_comm
    rw [hRHS_expand]
    have hinner : ∀ B : Fin s → { B : LinMap F n m // B ∈ C },
        ∑ B' ∈ C, ∑ P : LinMap F m t,
            χ (linTrace (P.comp ((∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G))) =
          if ∃ B' ∈ C, B'.comp G = ∑ i : Fin s, (B i).1.comp (D i)
          then (Fintype.card (LinMap F m t) : ℂ) else 0 := by
      intro B
      have hterm : ∀ B' ∈ C,
          ∑ P : LinMap F m t,
            χ (linTrace (P.comp ((∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G))) =
          if B'.comp G = ∑ i : Fin s, (B i).1.comp (D i)
          then (Fintype.card (LinMap F m t) : ℂ) else 0 := by
        intro B' _
        rw [sum_addChar_linTrace χ hχ ((∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G)]
        have hiff : (∑ i : Fin s, (B i).1.comp (D i)) - B'.comp G = 0 ↔
            B'.comp G = ∑ i : Fin s, (B i).1.comp (D i) := by
          rw [sub_eq_zero, eq_comm]
        simp [hiff, t]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hex
      · obtain ⟨B₀, hB₀C, hB₀eq⟩ := hex
        rw [Finset.sum_eq_single B₀]
        · simp [hB₀eq]
        · intro B' hB'C hne
          have hne_eq : B'.comp G ≠ ∑ i : Fin s, (B i).1.comp (D i) :=
            fun heq => hne (huniq B B' B₀ hB'C hB₀C heq hB₀eq)
          simp [hne_eq]
        · intro hnot; exact absurd hB₀C hnot
      · push Not at hex
        refine Finset.sum_eq_zero fun B' hB'C => ?_
        simp [hex B' hB'C]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  -- Now divide `hcount` by `|C|^{s+1} * Q` (using `|Hom(F^m, F^t)| = Q^t = Q * |C|`).
  have hRHS_bP :
      ∑ P : LinMap F m t,
        starRingEnd ℂ (bP χ C P G) * ∏ i : Fin s, bP χ C P (D i) =
      (1 / ((C.card : ℂ) ^ (s + 1))) *
        ∑ P : LinMap F m t,
          (∑ B' ∈ C, χ (-linTrace ((P.comp B').comp G))) *
            ∏ i : Fin s, (∑ Bi ∈ C, χ (linTrace ((P.comp Bi).comp (D i)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    unfold bP
    simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, addChar_star_eq_neg,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_succ]
    ring
  rw [hRHS_bP, ← hcount, hcardP, show t = k + 1 from rfl, pow_succ]
  push_cast
  rw [hcardC]
  have hQkne : ((Fintype.card F : ℂ) ^ m) ^ k ≠ 0 := pow_ne_zero k hQne
  field_simp [hQne, hQkne]
  ring

/-- Cauchy–Schwarz product expectation bound over `h ≥ 2` independent uniform maps in a finite
additive group `X`:
`(1 / |X|^h) * ∑_{D : Fin h → X} g(∑ i, D i) * ∏ i, g(D i) ≤ M * (√M)^{h - 1}`,
where `M = (1 / |X|) * ∑ x : X, g(x)^2`. -/
lemma cauchy_schwarz_product_expectation {X : Type*} [AddCommGroup X] [Fintype X]
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) {h : ℕ} (hh : 2 ≤ h) :
    let M : ℝ := (1 / (Fintype.card X : ℝ)) * ∑ x : X, (g x) ^ 2
    (1 / ((Fintype.card X : ℝ) ^ h)) *
      ∑ D : Fin h → X, g (∑ i : Fin h, D i) * ∏ i : Fin h, g (D i) ≤
      M * (Real.sqrt M) ^ (h - 1) := by
  intro M
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos (α := X)
  have hMnn : 0 ≤ M := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg (g x))
  -- Helper 1: `(1 / |X|) * ∑ x, g x ≤ √M`.
  have hmean : (1 / (Fintype.card X : ℝ)) * ∑ x : X, g x ≤ Real.sqrt M := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun _ => (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hsq : ((1 / (Fintype.card X : ℝ)) * ∑ x : X, g x) ^ 2 ≤ M := by
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hXpos 2)]
      calc (∑ x : X, g x) ^ 2
          ≤ (Fintype.card X : ℝ) * ∑ x : X, g x ^ 2 := hcs
        _ = M * (Fintype.card X : ℝ) ^ 2 := by
            dsimp only [M]; field_simp [ne_of_gt hXpos]
    exact Real.le_sqrt_of_sq_le hsq
  -- Helper 2: for any shift `s₀ : X`, `(1 / |X|) * ∑ x, g (x + s₀) * g x ≤ M`.
  have hshift : ∀ s₀ : X, (1 / (Fintype.card X : ℝ)) * ∑ x : X, g (x + s₀) * g x ≤ M := by
    intro s₀
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) (fun x => g (x + s₀)) g
    have htrans : ∑ x : X, g (x + s₀) ^ 2 = ∑ x : X, g x ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight s₀) _ _ (fun _ => rfl)
    rw [htrans, ← sq] at hcs
    have hsum_le : ∑ x : X, g (x + s₀) * g x ≤ ∑ x : X, g x ^ 2 := by
      have h1 : (∑ x : X, g (x + s₀) * g x) ^ 2 ≤ (∑ x : X, g x ^ 2) ^ 2 := hcs
      have hnn1 : 0 ≤ ∑ x : X, g (x + s₀) * g x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hg _) (hg _)
      have hnn2 : 0 ≤ ∑ x : X, g x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  -- Split `Fin h` into `Fin 1` and `Fin (h - 1)` via `h = (h - 1) + 1`.
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- Equivalence `(Fin (r + 1) → X) ≃ X × (Fin r → X)` splitting off `Fin.last r`.
  let eSplit : (Fin (r + 1) → X) ≃ X × (Fin r → X) :=
    { toFun := fun D => (D (Fin.last r), Fin.init D)
      invFun := fun p => Fin.snoc p.2 p.1
      left_inv := fun D => by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.init]
      right_inv := fun ⟨d₀, D'⟩ => by
        ext
        · simp
        · simp [Fin.init] }
  have hsum_eq :
      ∑ D : Fin (r + 1) → X, g (∑ i : Fin (r + 1), D i) * ∏ i : Fin (r + 1), g (D i) =
      ∑ D' : Fin r → X,
        (∑ d₀ : X, g (d₀ + ∑ j : Fin r, D' j) * g d₀) * ∏ j : Fin r, g (D' j) := by
    rw [Fintype.sum_equiv eSplit _ (fun p =>
      (g (p.1 + ∑ j : Fin r, p.2 j) * g p.1) * ∏ j : Fin r, g (p.2 j))]
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun D' _ => ?_
      rw [Finset.sum_mul]
    · intro D
      have hsumD : ∑ i : Fin (r + 1), D i = D (Fin.last r) + ∑ j : Fin r, Fin.init D j := by
        rw [Fin.sum_univ_castSucc, add_comm]; rfl
      have hprodD : ∏ i : Fin (r + 1), g (D i) = g (D (Fin.last r)) * ∏ j : Fin r, g (Fin.init D j) := by
        rw [Fin.prod_univ_castSucc, mul_comm]; rfl
      simp only [eSplit, Equiv.coe_fn_mk]
      rw [hsumD, hprodD]
      ring
  rw [hsum_eq, pow_succ]
  calc (1 / ((Fintype.card X : ℝ) ^ r * (Fintype.card X : ℝ))) *
        ∑ D' : Fin r → X,
          (∑ d₀ : X, g (d₀ + ∑ j : Fin r, D' j) * g d₀) * ∏ j : Fin r, g (D' j)
      = (1 / (Fintype.card X : ℝ) ^ r) *
        ∑ D' : Fin r → X,
          ((1 / (Fintype.card X : ℝ)) * ∑ d₀ : X, g (d₀ + ∑ j : Fin r, D' j) * g d₀) *
            ∏ j : Fin r, g (D' j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D' _ => by ring
    _ ≤ (1 / (Fintype.card X : ℝ) ^ r) *
        ∑ D' : Fin r → X, M * ∏ j : Fin r, g (D' j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D' _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (hshift _)
          (Finset.prod_nonneg fun j _ => hg _)
    _ = M * ((1 / (Fintype.card X : ℝ)) * ∑ x : X, g x) ^ r := by
        rw [← Finset.mul_sum, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [mul_pow, one_div_pow]
        ring
    _ ≤ M * (Real.sqrt M) ^ r := by
        refine mul_le_mul_of_nonneg_left ?_ hMnn
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x))
          hmean r

/-- Unrestricted expectation over block maps `M : (Fin s → Fin t → F) →ₗ F^n`
reduces via coordinate bijections on `H ⊆ Fin s` to `cauchy_schwarz_product_expectation`. -/
private lemma unrestricted_block_expectation_le {n t s : ℕ}
    (g : LinMap F t n → ℝ) (hg : ∀ f, 0 ≤ g f)
    (H : Finset (Fin s)) (hh2 : 2 ≤ H.card)
    (A : Fin s → LinMap F t t) (hA : ∀ i ∈ H, Function.Bijective (A i)) :
    let AllBlock := (Fin s → Fin t → F) →ₗ[F] (Fin n → F)
    let Mval : ℝ := (1 / (Fintype.card (LinMap F t n) : ℝ)) * ∑ f : LinMap F t n, (g f) ^ 2
    (1 / (Fintype.card AllBlock : ℝ)) *
      ∑ M : AllBlock,
        g (∑ i ∈ H, (blockOf M i).comp (A i)) *
          ∏ i ∈ H, g ((blockOf M i).comp (A i)) ≤
      Mval * (Real.sqrt Mval) ^ (H.card - 1) := by
  intro AllBlock Mval
  set h := H.card
  let eBlock : AllBlock ≃ (Fin s → LinMap F t n) :=
    { toFun := fun M i => blockOf M i
      invFun := fun fs => LinearMap.lsum F (fun _ : Fin s => Fin t → F) F fs
      left_inv := fun M => by
        apply LinearMap.ext; intro x
        have hx : x = ∑ i : Fin s, Pi.single i (x i) := by
          ext j r
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro c _ hcj; simp [Pi.single_eq_of_ne (Ne.symm hcj)]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        conv_rhs => rw [hx, map_sum]
        simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, blockOf, LinearMap.single_apply]
      right_inv := fun fs => by
        funext i; apply LinearMap.ext; intro v
        simp only [blockOf, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.lsum_apply,
          LinearMap.sum_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  let eAct : (Fin s → LinMap F t n) ≃ (Fin s → LinMap F t n) :=
    Equiv.piCongrRight fun i =>
      if hi : i ∈ H then
        let eAi : (Fin t → F) ≃ₗ[F] (Fin t → F) := LinearEquiv.ofBijective (A i) (hA i hi)
        { toFun := fun f => f.comp eAi.toLinearMap
          invFun := fun f => f.comp eAi.symm.toLinearMap
          left_inv := fun f => by ext x r; simp
          right_inv := fun f => by ext x r; simp }
      else Equiv.refl _
  let eH : Fin h ≃ { i : Fin s // i ∈ H } := (Fintype.equivFinOfCardEq (by simp [h])).symm
  let eSplit : (Fin s → LinMap F t n) ≃
      (Fin h → LinMap F t n) × ({ i : Fin s // i ∉ H } → LinMap F t n) :=
    { toFun := fun D => (fun j => D (eH j).1, fun j => D j.1)
      invFun := fun p i => if hi : i ∈ H then p.1 (eH.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
      left_inv := fun D => by funext i; by_cases hi : i ∈ H <;> simp [hi]
      right_inv := fun ⟨p₁, p₂⟩ => by
        ext j x r
        · simp [(eH j).2]
        · simp [j.2] }
  let eAll := (eBlock.trans eAct).trans eSplit
  have heAll_eval : ∀ (M : AllBlock) (j : Fin h),
      (eAll M).1 j = (blockOf M (eH j).1).comp (A (eH j).1) := by
    intro M j
    change (eAct (eBlock M)) (eH j).1 = _
    simp only [eAct, Equiv.piCongrRight_apply, Pi.map_apply, (eH j).2, ↓reduceDIte]
    rfl
  have hcard_All : (Fintype.card AllBlock : ℝ) =
      ((Fintype.card (LinMap F t n) : ℝ) ^ h) *
        (Fintype.card ({ i : Fin s // i ∉ H } → LinMap F t n) : ℝ) := by
    rw [Fintype.card_congr eAll, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast; rfl
  have hsum_All :
      ∑ M : AllBlock,
        g (∑ i ∈ H, (blockOf M i).comp (A i)) * ∏ i ∈ H, g ((blockOf M i).comp (A i)) =
      (Fintype.card ({ i : Fin s // i ∉ H } → LinMap F t n) : ℝ) *
        ∑ D : Fin h → LinMap F t n, g (∑ j : Fin h, D j) * ∏ j : Fin h, g (D j) := by
    rw [Fintype.sum_equiv eAll _ (fun p =>
      g (∑ j : Fin h, p.1 j) * ∏ j : Fin h, g (p.1 j))]
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    · intro M
      have hsum_eq : ∑ i ∈ H, (blockOf M i).comp (A i) = ∑ j : Fin h, (eAll M).1 j := by
        rw [← Finset.sum_coe_sort H (fun i => (blockOf M i).comp (A i))]
        exact (Fintype.sum_equiv eH (fun j => (eAll M).1 j)
          (fun i => (blockOf M i.1).comp (A i.1)) (fun j => heAll_eval M j)).symm
      have hprod_eq : ∏ i ∈ H, g ((blockOf M i).comp (A i)) = ∏ j : Fin h, g ((eAll M).1 j) := by
        rw [← Finset.prod_coe_sort H (fun i => g ((blockOf M i).comp (A i)))]
        exact (Fintype.prod_equiv eH (fun j => g ((eAll M).1 j))
          (fun i => g ((blockOf M i.1).comp (A i.1)))
          (fun j => congrArg g (heAll_eval M j))).symm
      rw [hsum_eq, hprod_eq]
  rw [hsum_All, hcard_All]
  have hc2_ne : (Fintype.card ({ i : Fin s // i ∉ H } → LinMap F t n) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := { i : Fin s // i ∉ H } → LinMap F t n)))
  have hsimp :
      1 / ((Fintype.card (LinMap F t n) : ℝ) ^ h *
        (Fintype.card ({ i : Fin s // i ∉ H } → LinMap F t n) : ℝ)) *
        ((Fintype.card ({ i : Fin s // i ∉ H } → LinMap F t n) : ℝ) *
          ∑ D : Fin h → LinMap F t n, g (∑ j : Fin h, D j) * ∏ j : Fin h, g (D j)) =
      1 / (Fintype.card (LinMap F t n) : ℝ) ^ h *
        ∑ D : Fin h → LinMap F t n, g (∑ j : Fin h, D j) * ∏ j : Fin h, g (D j) := by
    field_simp [hc2_ne]
  rw [hsimp]
  exact cauchy_schwarz_product_expectation g hg hh2

/-- Probability that a uniform linear map `(Fin s → Fin t → F) →ₗ F^n` is injective is at least
`1/2` whenever `s * t < n`. -/
lemma card_injective_block_ge_half {n t s : ℕ} (hst : s * t < n) :
    Fintype.card ((Fin s → Fin t → F) →ₗ[F] (Fin n → F)) ≤
      2 * Fintype.card { M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) // Function.Injective M } := by
  have hcard_tot : Fintype.card ((Fin s → Fin t → F) →ₗ[F] (Fin n → F)) =
      (Fintype.card F ^ n) ^ (s * t) := by
    let e : ((Fin s → Fin t → F) →ₗ[F] (Fin n → F)) ≃ₗ[F] LinMap F (s * t) n :=
      LinearEquiv.arrowCongr (blockLinEquiv F s t) (LinearEquiv.refl F (Fin n → F))
    rw [Fintype.card_congr e.toEquiv, card_linMap]
  have hcard_inj : Fintype.card { M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) // Function.Injective M } =
      Fintype.card { f : LinMap F (s * t) n // Function.Injective f } := by
    let e : ((Fin s → Fin t → F) →ₗ[F] (Fin n → F)) ≃ₗ[F] LinMap F (s * t) n :=
      LinearEquiv.arrowCongr (blockLinEquiv F s t) (LinearEquiv.refl F (Fin n → F))
    refine Fintype.card_congr ?_
    exact Equiv.subtypeEquiv e.toEquiv fun M => by
      change Function.Injective M ↔ Function.Injective (M.comp (blockLinEquiv F s t).symm.toLinearMap)
      constructor
      · intro hM; exact hM.comp (blockLinEquiv F s t).symm.injective
      · intro h x y hxy
        have hxy' : (M.comp (blockLinEquiv F s t).symm.toLinearMap) (blockLinEquiv F s t x) =
            (M.comp (blockLinEquiv F s t).symm.toLinearMap) (blockLinEquiv F s t y) := by
          simpa using hxy
        exact (blockLinEquiv F s t).injective (h hxy')
  rw [hcard_tot, hcard_inj, card_injective_linMap]
  -- Show `(q^n)^{st} ≤ 2 * ∏_{i < st} (q^n - q^i)` by union bound over nonzero vectors in `F^{st}`!
  -- Actually, even simpler: in `ℝ`, `∏_{i < st} (1 - q^{i-n}) ≥ 1 - ∑_{i < st} q^{i-n} ≥ 1/2`!
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  suffices hR : ((q : ℝ) ^ n) ^ (s * t) ≤
      2 * ∏ i ∈ Finset.range (s * t), ((q : ℝ) ^ n - (q : ℝ) ^ i) by
    have hcast : ((∏ i ∈ Finset.range (s * t), (q ^ n - q ^ i) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range (s * t), ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_lt : i < s * t := Finset.mem_range.mp hi
      have hle : q ^ i ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    rw [← hcast] at hR
    exact_mod_cast hR
  -- Prove by induction on `m ≤ n - 1`: `∏_{i < m} (1 - q^{i-n}) ≥ 1 - (q^m - 1) / ((q - 1) * q^n) ≥ 1 - q^{m - n}`.
  have hbernoulli : ∀ d : ℕ, d ≤ n →
      1 - ((q : ℝ) ^ d - 1) / ((q : ℝ) ^ n) ≤
        ∏ i ∈ Finset.range d, (1 - (q : ℝ) ^ i / (q : ℝ) ^ n) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ]
      have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by exact_mod_cast pow_pos (by omega : 0 < q) n
      have h1 : 0 ≤ 1 - (q : ℝ) ^ d / (q : ℝ) ^ n := by
        have hle : (q : ℝ) ^ d ≤ (q : ℝ) ^ n :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
        rw [sub_nonneg, div_le_one hqn_pos]
        exact hle
      have hih := ih (by omega)
      have hmul : (1 - ((q : ℝ) ^ d - 1) / (q : ℝ) ^ n) * (1 - (q : ℝ) ^ d / (q : ℝ) ^ n) ≤
          (∏ i ∈ Finset.range d, (1 - (q : ℝ) ^ i / (q : ℝ) ^ n)) *
            (1 - (q : ℝ) ^ d / (q : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hih h1
      have hstep : 1 - ((q : ℝ) ^ (d + 1) - 1) / (q : ℝ) ^ n ≤
          (1 - ((q : ℝ) ^ d - 1) / (q : ℝ) ^ n) * (1 - (q : ℝ) ^ d / (q : ℝ) ^ n) := by
        have hqge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have hqd1 : (1 : ℝ) ≤ (q : ℝ) ^ d := one_le_pow₀ (by linarith)
        have hnonneg : (0 : ℝ) ≤ (((q : ℝ) ^ d - 1) / (q : ℝ) ^ n) * ((q : ℝ) ^ d / (q : ℝ) ^ n) := by
          positivity
        have hpow : (q : ℝ) ^ (d + 1) ≥ 2 * (q : ℝ) ^ d := by
          rw [pow_succ]; nlinarith
        have hdiff : ((q : ℝ) ^ d - 1) / (q : ℝ) ^ n + (q : ℝ) ^ d / (q : ℝ) ^ n ≤
            ((q : ℝ) ^ (d + 1) - 1) / (q : ℝ) ^ n := by
          rw [← add_div, div_le_div_iff_of_pos_right hqn_pos]
          linarith
        nlinarith
      exact le_trans hstep hmul
  have hb := hbernoulli (s * t) (le_of_lt hst)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by exact_mod_cast pow_pos (by omega : 0 < q) n
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ((q : ℝ) ^ (s * t) - 1) / (q : ℝ) ^ n := by
    have hle : 2 * (q : ℝ) ^ (s * t) ≤ (q : ℝ) ^ n := by
      have h1 : (q : ℝ) ^ (s * t + 1) ≤ (q : ℝ) ^ n :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      rw [pow_succ] at h1
      have h3 : (0 : ℝ) ≤ (q : ℝ) ^ (s * t) := by positivity
      nlinarith
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hqn_pos]
    linarith
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (s * t), (1 - (q : ℝ) ^ i / (q : ℝ) ^ n) :=
    le_trans hhalf hb
  have hfac : ∏ i ∈ Finset.range (s * t), ((q : ℝ) ^ n - (q : ℝ) ^ i) =
      ((q : ℝ) ^ n) ^ (s * t) * ∏ i ∈ Finset.range (s * t), (1 - (q : ℝ) ^ i / (q : ℝ) ^ n) := by
    have hconst : ((q : ℝ) ^ n) ^ (s * t) = ∏ _i ∈ Finset.range (s * t), ((q : ℝ) ^ n) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hqn_pos)]
  rw [hfac]
  have hpow_nn : (0 : ℝ) ≤ ((q : ℝ) ^ n) ^ (s * t) := by positivity
  nlinarith

/-- Arithmetic helper: `16 * n^2 ≤ 2^n` for all `n ≥ 48`. -/
lemma sixteen_mul_sq_le_two_pow {n : ℕ} (hn : 48 ≤ n) : 16 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc 16 * (m + 1) ^ 2 ≤ 16 * (2 * m ^ 2) := Nat.mul_le_mul_left 16 hsq
      _ = 16 * m ^ 2 * 2 := by ring
      _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 ih

/-- Arithmetic helper for Lemma 2:
`2 * ∑_{h=2}^s (s.choose h) * (q^{t^2 - n*k/2})^{h-1} ≤ 4 * s^2 * q^{4 - n/2}`. -/
lemma lemma2_arith_bound {q n k s : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hR : 12 ≤ n / (2 * (k + 1))) (hs : s < n / (2 * (k + 1))) :
    let t := k + 1
    let z : ℝ := (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - (n : ℝ) * (k : ℝ) / 2)
    2 * ∑ h ∈ Finset.Icc 2 s, (Nat.choose s h : ℝ) * z ^ (h - 1) ≤
      4 * (s : ℝ) ^ 2 * (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) := by
  intro t z
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by linarith
  have ht2 : 2 ≤ t := by omega
  have hn_ge : 24 * t ≤ n := by
    have h1 := Nat.mul_div_le n (2 * t)
    have h2 : 2 * t * 12 ≤ 2 * t * (n / (2 * t)) := Nat.mul_le_mul_left (2 * t) hR
    linarith
  have hn48 : 48 ≤ n := by omega
  have hs_le : 4 * s ≤ n := by
    have : 2 * t * s ≤ n := by
      have h1 : s ≤ n / (2 * t) := le_of_lt hs
      calc 2 * t * s ≤ 2 * t * (n / (2 * t)) := Nat.mul_le_mul_left _ h1
        _ ≤ n := Nat.mul_div_le n (2 * t)
    nlinarith
  -- Step 1: `z ≤ q^{4 - n/2}`.
  have hz_le : z ≤ (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
    have hk_eq : (k : ℝ) = (t : ℝ) - 1 := by simp [t]
    have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hnR : 24 * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    rw [hk_eq]
    push_cast
    nlinarith
  have hz_nn : 0 ≤ z := by positivity
  -- Step 2: `s * z ≤ 1`.
  have hsz_le1 : (s : ℝ) * z ≤ 1 := by
    have h1 : (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) ≤ (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) := by
      have hexp : (4 : ℝ) - (n : ℝ) / 2 ≤ 0 := by
        have : (48 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn48
        linarith
      have hinv : (2 : ℝ) ^ (-((4 : ℝ) - (n : ℝ) / 2)) ≤ (q : ℝ) ^ (-((4 : ℝ) - (n : ℝ) / 2)) :=
        Real.rpow_le_rpow (by norm_num) hqR (by linarith)
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)] at hinv
      have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2))⁻¹ := by positivity
      have hle_inv := inv_anti₀ hpos2 hinv
      simpa using hle_inv
    have h2 : (s : ℝ) * (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) ≤ 1 := by
      have h16 := sixteen_mul_sq_le_two_pow hn48
      have h16R : (16 : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast h16
      have hsR : 4 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
      have hsq : ((s : ℝ) * (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2)) ^ 2 ≤ 1 := by
        have hrpow2 : ((2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (8 : ℝ) / (2 : ℝ) ^ n := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          have hex : ((4 : ℝ) - (n : ℝ) / 2) * (2 : ℕ) = (8 : ℝ) - (n : ℝ) := by push_cast; ring
          rw [hex, Real.rpow_sub (by norm_num), Real.rpow_natCast]
        rw [mul_pow, hrpow2, ← mul_div_assoc, div_le_one (by positivity)]
        have h28 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
        rw [h28]
        nlinarith
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((4 : ℝ) - (n : ℝ) / 2))]
    calc (s : ℝ) * z ≤ (s : ℝ) * (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hz_le (Nat.cast_nonneg _)
      _ ≤ (s : ℝ) * (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ 1 := h2
  -- Step 3: Bound the sum by `s^2 * z * exp(s * z) ≤ 4 * s^2 * q^{4 - n/2}`.
  have hterm : ∀ h ∈ Finset.Icc 2 s,
      2 * ((Nat.choose s h : ℝ) * z ^ (h - 1)) ≤
        (s : ℝ) ^ 2 * z * (((s : ℝ) * z) ^ (h - 2) / ((Nat.factorial (h - 2)) : ℝ)) := by
    intro h hh
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
    have hch : 2 * Nat.choose s h * Nat.factorial (h - 2) ≤ s ^ h := by
      have hfac : 2 * Nat.factorial (h - 2) ≤ Nat.factorial h := by
        obtain ⟨d, rfl⟩ : ∃ d, h = d + 2 := ⟨h - 2, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]
        have hpos : 0 < Nat.factorial d := Nat.factorial_pos d
        have h2le : 2 ≤ (d + 2) * (d + 1) := by nlinarith
        calc 2 * Nat.factorial d ≤ (d + 2) * (d + 1) * Nat.factorial d :=
              Nat.mul_le_mul_right _ h2le
          _ = (d + 1 + 1) * ((d + 1) * Nat.factorial d) := by ring
      calc 2 * Nat.choose s h * Nat.factorial (h - 2)
          = Nat.choose s h * (2 * Nat.factorial (h - 2)) := by ring
        _ ≤ Nat.choose s h * Nat.factorial h := Nat.mul_le_mul_left _ hfac
        _ = Nat.descFactorial s h := by rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose s h).symm
        _ ≤ s ^ h := Nat.descFactorial_le_pow s h
    have hchR : 2 * (Nat.choose s h : ℝ) * (Nat.factorial (h - 2) : ℝ) ≤ (s : ℝ) ^ h := by
      exact_mod_cast hch
    have hfac_pos : (0 : ℝ) < (Nat.factorial (h - 2) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (h - 2)
    have hpow_z : z ^ (h - 1) = z * z ^ (h - 2) := by
      rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
    have hpow_s : (s : ℝ) ^ h = (s : ℝ) ^ 2 * (s : ℝ) ^ (h - 2) := by
      rw [← pow_add, show 2 + (h - 2) = h by omega]
    rw [hpow_z, mul_pow]
    have hdiv : 2 * (Nat.choose s h : ℝ) ≤ (s : ℝ) ^ 2 * (s : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, ← hpow_s]
      exact hchR
    calc 2 * ((Nat.choose s h : ℝ) * (z * z ^ (h - 2)))
        = (2 * (Nat.choose s h : ℝ)) * (z * z ^ (h - 2)) := by ring
      _ ≤ ((s : ℝ) ^ 2 * (s : ℝ) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ)) * (z * z ^ (h - 2)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (s : ℝ) ^ 2 * z * ((s : ℝ) ^ (h - 2) * z ^ (h - 2) / (Nat.factorial (h - 2) : ℝ)) := by
          ring
  rw [Finset.mul_sum]
  calc ∑ h ∈ Finset.Icc 2 s, 2 * ((Nat.choose s h : ℝ) * z ^ (h - 1))
      ≤ ∑ h ∈ Finset.Icc 2 s,
          (s : ℝ) ^ 2 * z * (((s : ℝ) * z) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (s : ℝ) ^ 2 * z *
          ∑ h ∈ Finset.Icc 2 s, ((s : ℝ) * z) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (s : ℝ) ^ 2 * z * Real.exp ((s : ℝ) * z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hreindex : ∑ h ∈ Finset.Icc 2 s, ((s : ℝ) * z) ^ (h - 2) / (Nat.factorial (h - 2) : ℝ) =
            ∑ j ∈ Finset.range (s - 1), ((s : ℝ) * z) ^ j / (Nat.factorial j : ℝ) := by
          refine Finset.sum_bij (fun h _ => h - 2) ?_ ?_ ?_ ?_
          · intro h hh
            have h1 := Finset.mem_Icc.mp hh
            exact Finset.mem_range.mpr (by omega)
          · intro h₁ hh₁ h₂ hh₂ heq
            have h1 := (Finset.mem_Icc.mp hh₁).1
            have h2 := (Finset.mem_Icc.mp hh₂).1
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h _; rfl
        rw [hreindex]
        exact Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hz_nn) (s - 1)
    _ ≤ (s : ℝ) ^ 2 * z * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsz_le1) (by positivity)
    _ ≤ 4 * (s : ℝ) ^ 2 * (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) := by
        have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h1 : (s : ℝ) ^ 2 * z * Real.exp 1 ≤ 4 * (s : ℝ) ^ 2 * z := by
          have hnn : 0 ≤ (s : ℝ) ^ 2 * z := by positivity
          nlinarith
        have h2 : 4 * (s : ℝ) ^ 2 * z ≤ 4 * (s : ℝ) ^ 2 * (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hz_le (by positivity)
        exact le_trans h1 h2

end FourierInsideSpan

section Lemma2Main

variable {F : Type*} [Field F] [Fintype F]

/-- Number of additional matched `t`-subspaces `W` distinct from `U_1, ..., U_s`
meeting `S = ⨆ U_i` nontrivially. -/
noncomputable def extraMeetCount {n m t s : ℕ} (C : Finset (LinMap F n m))
    (U : Fin s → Grassmannian F n t) (A : LinMap F n m) : ℕ :=
  (Finset.univ.filter (fun W : Grassmannian F n t =>
    isMatched C A W ∧ (∀ i : Fin s, W ≠ U i) ∧ W.1 ⊓ (⨆ i : Fin s, (U i).1) ≠ ⊥)).card

set_option maxHeartbeats 400000 in
/-- **Lemma 2** (`lem:extra`): Choose an ordered direct family `U_1, ..., U_s` uniformly,
independently of `A`, where `1 ≤ s < R` and `R = ⌊n / (2t)⌋ ≥ 12`. Conditioned on all `s`
spaces being matched (which has probability `Q^{-s}` for every direct family), the expected
number of other matched spaces meeting `S = ⨁ U_i` nontrivially is at most
`δ_s = 2 λ q^{-n/2} + 4 s^2 q^{4 - n/2}`. -/
theorem lemma2_extra_matches {n m k s : ℕ} {C : Finset (LinMap F n m)}
    (hC : IsMRDCode k C) (hk1 : 1 ≤ k) (hk : k < n)
    (hR : 12 ≤ n / (2 * (k + 1))) (hs1 : 1 ≤ s) (hs : s < n / (2 * (k + 1))) :
    let t := k + 1
    let DirFam := { U : Fin s → Grassmannian F n t // IsDirectFamily U }
    ((Fintype.card F : ℝ) ^ m) ^ s /
      ((Fintype.card DirFam : ℝ) * (Fintype.card (LinMap F n m) : ℝ)) *
      ∑ U : DirFam,
        ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
          (extraMeetCount C U.1 A : ℝ) ≤
      deltaS F n m t s := by
  intro t DirFam
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hst_le : (s + 1) * t ≤ n / 2 := by
    have h1 : s + 1 ≤ n / (2 * t) := hs
    have h2 : 2 * t * (s + 1) ≤ n :=
      le_trans (Nat.mul_le_mul_left (2 * t) h1) (Nat.mul_div_le n (2 * t))
    have h3 : 2 * ((s + 1) * t) ≤ n := by linarith
    omega
  have hst_lt_n : s * t < n := by
    have ht_pos : 0 < t := by omega
    have h1 : s * t < (s + 1) * t := by nlinarith
    omega
  have hst_le_n : s * t ≤ n := le_of_lt hst_lt_n
  have hst1_le_n : (s + 1) * t ≤ n := by omega
  have ht_le_n : t ≤ n := by omega
  have hn_pos : 1 ≤ n := by omega
  -- `DirFam` is nonempty because `s * t ≤ n` gives an injective map `F^{s*t} →ₗ F^n`.
  have hDirFam_pos : 0 < Fintype.card DirFam := by
    have hprod_pos : 0 < ∏ i ∈ Finset.range (s * t), (q ^ n - q ^ i) := by
      refine Finset.prod_pos fun i hi => ?_
      have hi_lt : i < s * t := Finset.mem_range.mp hi
      have : q ^ i < q ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rw [← card_injective_linMap (F := F) (s * t) n] at hprod_pos
    obtain ⟨⟨f, hf⟩⟩ := Fintype.card_pos_iff.mp hprod_pos
    let M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) := f.comp (blockLinEquiv F s t).toLinearMap
    have hM : Function.Injective M := hf.comp (blockLinEquiv F s t).injective
    exact Fintype.card_pos_iff.mpr ⟨⟨_, isDirectFamily_of_injective M hM⟩⟩
  have hDirFam_posR : (0 : ℝ) < (Fintype.card DirFam : ℝ) := by exact_mod_cast hDirFam_pos
  have hHom_posR : (0 : ℝ) < (Fintype.card (LinMap F n m) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := LinMap F n m)
  -- Obtain a nontrivial additive character `χ` of `F`.
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar (F := F)
  -- Step 1: For every fixed direct family `U : DirFam`, split the sum over `A` by `W`.
  -- For `W ⊈ S`, conditional match probability is `1/Q` (by `card_partial_match`).
  -- For `W ≤ S`, we charge `1/Q` plus the excess `Pr(W matched | allMatched U) - 1/Q`.
  -- The total `1/Q` charge over all `W` with `W ⊓ S ≠ ⊥` is at most `2 λ q^{-n/2}`.
  have hQ_s_pos : (0 : ℝ) < ((q : ℝ) ^ m) ^ s := pow_pos hQ_pos s
  have hCpos : 0 < C.card := Finset.card_pos.mpr (mrd_nonempty hC)
  have hCposR : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCpos
  have hcard_Hom : (Fintype.card (LinMap F n m) : ℝ) = ((q : ℝ) ^ m) ^ n := by
    exact_mod_cast card_linMap (F := F) n m
  -- Helper: for any `U : DirFam` and `W : Grassmannian F n t`, rewrite the matched-pair count
  -- `∑_{A : allMatched U A} 1_{isMatched C A W}` by partitioning `A` by `B : Fin s → C`.
  have hcount_W : ∀ (U : DirFam) (W : Grassmannian F n t),
      (Finset.univ.filter (fun A : LinMap F n m =>
        (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card =
      ∑ B : Fin s → { B : LinMap F n m // B ∈ C },
        (Finset.univ.filter (fun A : LinMap F n m =>
          (∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) ∧
          isMatched C A W)).card := by
    intro U W
    let parts : (Fin s → { B : LinMap F n m // B ∈ C }) → Finset (LinMap F n m) :=
      fun B => Finset.univ.filter (fun A : LinMap F n m =>
        (∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) ∧ isMatched C A W)
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s → { B : LinMap F n m // B ∈ C })) parts := by
      intro B₁ _ B₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro A hA₁ hA₂
      apply hne
      funext i
      apply Subtype.ext
      exact match_unique hC hk (B₁ i).2 (B₂ i).2
        ((Finset.mem_filter.mp hA₁).2.1 i) ((Finset.mem_filter.mp hA₂).2.1 i)
    have hunion : Finset.univ.filter (fun A : LinMap F n m =>
        (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W) =
        Finset.univ.biUnion parts := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, parts]
      constructor
      · rintro ⟨hU, hW⟩
        have hU' : ∀ i : Fin s, ∃ B ∈ C, A.domRestrict (U.1 i).1 = B.domRestrict (U.1 i).1 := hU
        choose B hBC hBeq using hU'
        exact ⟨fun i => ⟨B i, hBC i⟩, fun i => hBeq i, hW⟩
      · rintro ⟨B, hBA, hW⟩
        exact ⟨fun i => ⟨(B i).1, (B i).2, hBA i⟩, hW⟩
    rw [hunion, Finset.card_biUnion hdisj]
  -- Helper: for `W ⊈ S`, `Q^s / Q^n * |{A : allMatched U A ∧ isMatched C A W}| = 1 / Q`.
  have houtside_prob : ∀ (U : DirFam) (W : Grassmannian F n t),
      ¬ (W.1 ≤ ⨆ i : Fin s, (U.1 i).1) →
      ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
        ((Finset.univ.filter (fun A : LinMap F n m =>
          (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card : ℝ) =
        1 / ((q : ℝ) ^ m) := by
    intro U W hWnot
    rw [hcount_W U W]
    have hcard_each : ∀ B : Fin s → { B : LinMap F n m // B ∈ C },
        (Finset.univ.filter (fun A : LinMap F n m =>
          (∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) ∧
          isMatched C A W)).card = (q ^ m) ^ (n - s * t - 1) :=
      fun B => card_partial_match hC hk hst1_le_n U.1 U.2 (fun i => (B i).1) W hWnot
    simp_rw [hcard_each, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]
    simp only [Fintype.card_coe, hC.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
      ((((q ^ m) ^ k) ^ s * (q ^ m) ^ (n - s * t - 1) : ℕ) : ℝ) = 1 / ((q : ℝ) ^ m)
    rw [hcard_Hom]
    push_cast
    have hQne : (q : ℝ) ^ m ≠ 0 := ne_of_gt hQ_pos
    have hpow : ((q : ℝ) ^ m) ^ s * ((((q : ℝ) ^ m) ^ k) ^ s * ((q : ℝ) ^ m) ^ (n - s * t - 1)) *
        ((q : ℝ) ^ m) = ((q : ℝ) ^ m) ^ n := by
      rw [← pow_mul ((q : ℝ) ^ m) k s, ← pow_add, ← pow_add, ← pow_succ]
      congr 1
      have : s * t = k * s + s := by dsimp [t]; ring
      omega
    have hpow' : (q : ℝ) ^ (m * s) * ((((q : ℝ) ^ m) ^ k) ^ s * ((q : ℝ) ^ m) ^ (n - s * t - 1)) *
        ((q : ℝ) ^ m) = ((q : ℝ) ^ m) ^ n := by
      rw [pow_mul]; exact hpow
    field_simp [hQne]
    linarith
  -- Helper: for `W ≤ S`, `Q^s / Q^n * |{A : allMatched U A ∧ isMatched C A W}|`
  -- equals the fraction of `B : Fin s → C` matching some `B' ∈ C` on `W`.
  have hinside_prob : ∀ (U : DirFam) (W : Grassmannian F n t)
      (hWle : W.1 ≤ ⨆ i : Fin s, (U.1 i).1),
      ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
        ((Finset.univ.filter (fun A : LinMap F n m =>
          (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card : ℝ) =
        ((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
          ∃ B' ∈ C, ∀ w : W.1, directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, hWle w.2⟩ =
            B' w.1)).card : ℝ) / ((C.card : ℝ) ^ s) := by
    intro U W hWle
    rw [hcount_W U W]
    have hterm : ∀ B : Fin s → { B : LinMap F n m // B ∈ C },
        (Finset.univ.filter (fun A : LinMap F n m =>
          (∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) ∧
          isMatched C A W)).card =
        if (∃ B' ∈ C, ∀ w : W.1, directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, hWle w.2⟩ = B' w.1)
        then (q ^ m) ^ (n - s * t) else 0 := by
      intro B
      split_ifs with hmatch
      · have hfilt : Finset.univ.filter (fun A : LinMap F n m =>
            (∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) ∧
            isMatched C A W) =
            Finset.univ.filter (fun A : LinMap F n m =>
              ∀ i : Fin s, A.domRestrict (U.1 i).1 = (B i).1.domRestrict (U.1 i).1) := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hA
          obtain ⟨B', hB'C, hB'eq⟩ := hmatch
          refine ⟨B', hB'C, ?_⟩
          have hAS := (domRestrict_iSup_eq_directGlueMap_iff U.1 U.2 (fun i => (B i).1) A).mpr hA
          ext w r
          have h1 := LinearMap.congr_fun hAS ⟨w.1, hWle w.2⟩
          exact congrFun (h1.trans (hB'eq w)) r
        rw [hfilt, card_agree_direct_tuple U.1 U.2 (fun i => (B i).1)]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _ hA
        apply hmatch
        obtain ⟨hAU, B', hB'C, hAW⟩ := hA
        have hAS := (domRestrict_iSup_eq_directGlueMap_iff U.1 U.2 (fun i => (B i).1) A).mpr hAU
        refine ⟨B', hB'C, fun w => ?_⟩
        have h1 := LinearMap.congr_fun hAS ⟨w.1, hWle w.2⟩
        have h2 := LinearMap.congr_fun hAW w
        exact h1.symm.trans h2
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
    rw [hcard_Hom, show (C.card : ℝ) = ((q : ℝ) ^ m) ^ k by exact_mod_cast hC.1]
    push_cast
    have hQne : (q : ℝ) ^ m ≠ 0 := ne_of_gt hQ_pos
    have hks : ((q : ℝ) ^ m) ^ s * ((q : ℝ) ^ m) ^ (n - s * t) * (((q : ℝ) ^ m) ^ k) ^ s =
        ((q : ℝ) ^ m) ^ n := by
      rw [← pow_mul ((q : ℝ) ^ m) k s, ← pow_add, ← pow_add]
      congr 1
      have : s * t = k * s + s := by dsimp [t]; ring
      omega
    have hks' : (q : ℝ) ^ (m * s) * ((q : ℝ) ^ m) ^ (n - s * t) * (((q : ℝ) ^ m) ^ k) ^ s =
        ((q : ℝ) ^ m) ^ n := by
      rw [pow_mul]; exact hks
    field_simp [hQne]
    nlinarith
  -- Step 2: For each `U : DirFam`, bound the `1/Q` term by `2 λ q^{-n/2}` and isolate the inside-span excess.
  let insideExcess (U : DirFam) : ℝ :=
    ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t =>
        W.1 ≤ ⨆ i : Fin s, (U.1 i).1 ∧ ∀ i : Fin s, W ≠ U.1 i),
      (((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
        ∃ B' ∈ C, ∀ w : W.1, (h : w.1 ∈ ⨆ i : Fin s, (U.1 i).1) →
          directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, h⟩ = B' w.1)).card : ℝ) /
        ((C.card : ℝ) ^ s) - 1 / ((q : ℝ) ^ m))
  have hU_bound : ∀ U : DirFam,
      ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
        ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
          (extraMeetCount C U.1 A : ℝ) ≤
        2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) + insideExcess U := by
    intro U
    -- Swap sums over `A` and `W`.
    have hswap :
        ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
          (extraMeetCount C U.1 A : ℝ) =
        ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t =>
            (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥),
          ((Finset.univ.filter (fun A : LinMap F n m =>
            (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card : ℝ) := by
      have hnat :
          ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
            extraMeetCount C U.1 A =
          ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t =>
              (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥),
            (Finset.univ.filter (fun A : LinMap F n m =>
              (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card := by
        simp only [extraMeetCount, Finset.card_eq_sum_ones, Finset.sum_filter]
        have hL : ∑ A : LinMap F n m, (if ∀ i : Fin s, isMatched C A (U.1 i) then
            ∑ W : Grassmannian F n t,
              if isMatched C A W ∧ (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥
              then 1 else 0 else 0) =
            ∑ A : LinMap F n m, ∑ W : Grassmannian F n t,
              if (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W ∧
                 (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥
              then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          by_cases hA : ∀ i : Fin s, isMatched C A (U.1 i)
          · simp [hA]
          · simp [hA]
        have hR : ∑ W : Grassmannian F n t,
            (if (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥ then
              ∑ A : LinMap F n m, if (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W
              then 1 else 0 else 0) =
            ∑ W : Grassmannian F n t, ∑ A : LinMap F n m,
              if (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W ∧
                 (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥
              then 1 else 0 := by
          refine Finset.sum_congr rfl fun W _ => ?_
          by_cases hW : (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥
          · rw [if_pos hW]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hA : (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W
            · have hyes : (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W ∧
                (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥ :=
                ⟨hA.1, hA.2, hW.1, hW.2⟩
              rw [if_pos hA, if_pos hyes]
            · have hnot : ¬ ((∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W ∧
                (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥) :=
                fun hc => hA ⟨hc.1, hc.2.1⟩
              rw [if_neg hA, if_neg hnot]
          · rw [if_neg hW]
            symm
            refine Finset.sum_eq_zero fun A _ => ?_
            have hnot : ¬ ((∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W ∧
                (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥) :=
              fun hc => hW ⟨hc.2.2.1, hc.2.2.2⟩
            rw [if_neg hnot]
        rw [hL, hR, Finset.sum_comm]
      exact_mod_cast hnat
    rw [hswap, Finset.mul_sum]
    -- Split `W` into `W ≤ S` and `¬(W ≤ S)`.
    let Wset := Finset.univ.filter (fun W : Grassmannian F n t =>
      (∀ i : Fin s, W ≠ U.1 i) ∧ W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥)
    have hsplit_sum :
        ∑ W ∈ Wset, ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
          ((Finset.univ.filter (fun A : LinMap F n m =>
            (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card : ℝ) =
        (Wset.card : ℝ) * (1 / ((q : ℝ) ^ m)) + insideExcess U := by
      have hdecomp : ∀ W ∈ Wset,
          ((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
            ((Finset.univ.filter (fun A : LinMap F n m =>
              (∀ i : Fin s, isMatched C A (U.1 i)) ∧ isMatched C A W)).card : ℝ) =
          (1 / ((q : ℝ) ^ m)) +
            if W.1 ≤ ⨆ i : Fin s, (U.1 i).1 then
              (((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
                ∃ B' ∈ C, ∀ w : W.1, (h : w.1 ∈ ⨆ i : Fin s, (U.1 i).1) →
                  directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, h⟩ = B' w.1)).card : ℝ) /
                ((C.card : ℝ) ^ s) - 1 / ((q : ℝ) ^ m))
            else 0 := by
        intro W _
        by_cases hWle : W.1 ≤ ⨆ i : Fin s, (U.1 i).1
        · simp only [hWle, ↓reduceIte]
          rw [hinside_prob U W hWle]
          have hfilt_eq :
              Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
                ∃ B' ∈ C, ∀ w : W.1, directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, hWle w.2⟩ = B' w.1) =
              Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
                ∃ B' ∈ C, ∀ w : W.1, (h : w.1 ∈ ⨆ i : Fin s, (U.1 i).1) →
                  directGlueMap U.1 U.2 (fun i => (B i).1) ⟨w.1, h⟩ = B' w.1) := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨B', hB'C, h⟩; exact ⟨B', hB'C, fun w _ => h w⟩
            · rintro ⟨B', hB'C, h⟩; exact ⟨B', hB'C, fun w => h w (hWle w.2)⟩
          rw [hfilt_eq]; ring
        · simp only [hWle, ↓reduceIte, add_zero]
          exact houtside_prob U W hWle
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [← Finset.sum_filter]
      congr 1
      ext W
      simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hne, _⟩, hle⟩; exact ⟨hle, hne⟩
      · rintro ⟨hle, hne⟩
        refine ⟨⟨hne, ?_⟩, hle⟩
        rw [inf_eq_left.mpr hle]
        intro hbot
        have h0 : Module.finrank F W.1 = 0 := by rw [hbot, finrank_bot]
        rw [W.2] at h0
        omega
    rw [hsplit_sum]
    suffices hle : (Wset.card : ℝ) * (1 / ((q : ℝ) ^ m)) ≤
        2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) by linarith
    -- Bound `(Wset.card : ℝ) * (1 / Q) ≤ 2 λ q^{-n/2}` via `prob_meet_subspace_le`.
    have hWsub : Wset ⊆ Finset.univ.filter (fun W : Grassmannian F n t =>
        W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥) := by
      intro W hW
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.2⟩
    have hmeet := prob_meet_subspace_le (F := F) hn_pos ht_le_n (⨆ i : Fin s, (U.1 i).1) U.2
    have hG_pos : (0 : ℝ) < (Fintype.card (Grassmannian F n t) : ℝ) := by
      exact_mod_cast card_grassmannian_pos (F := F) ht_le_n
    have hcard_meet : ((Finset.univ.filter (fun W : Grassmannian F n t =>
        W.1 ⊓ (⨆ i : Fin s, (U.1 i).1) ≠ ⊥)).card : ℝ) ≤
        (Fintype.card (Grassmannian F n t) : ℝ) *
          (2 * (q : ℝ) ^ (((s * t : ℕ) : ℤ) + (t : ℤ) - (n : ℤ))) := by
      have h1 := le_trans hmeet.1 hmeet.2
      rw [div_le_iff₀ hG_pos] at h1
      dsimp only [q]
      linarith
    have hcard_Wset : (Wset.card : ℝ) ≤
        (Fintype.card (Grassmannian F n t) : ℝ) *
          (2 * (q : ℝ) ^ (((s * t : ℕ) : ℤ) + (t : ℤ) - (n : ℤ))) :=
      le_trans (by exact_mod_cast Finset.card_le_card hWsub) hcard_meet
    have hexp_le : (q : ℝ) ^ (((s * t : ℕ) : ℤ) + (t : ℤ) - (n : ℤ)) ≤ (q : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
      have h2 : 2 * (s * t + t) ≤ n := by
        have : (s + 1) * t = s * t + t := by ring
        omega
      have h2R : (2 : ℝ) * ((s : ℝ) * (t : ℝ) + (t : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h2
      push_cast
      linarith
    calc (Wset.card : ℝ) * (1 / ((q : ℝ) ^ m))
        ≤ ((Fintype.card (Grassmannian F n t) : ℝ) *
            (2 * (q : ℝ) ^ (((s * t : ℕ) : ℤ) + (t : ℤ) - (n : ℤ)))) * (1 / ((q : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_right hcard_Wset (by positivity)
      _ = 2 * lambdaParam F n m t * (q : ℝ) ^ (((s * t : ℕ) : ℤ) + (t : ℤ) - (n : ℤ)) := by
          unfold lambdaParam; ring
      _ ≤ 2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) := by
          refine mul_le_mul_of_nonneg_left hexp_le ?_
          unfold lambdaParam; positivity
  -- Step 3: Average `hU_bound` over `U : DirFam` and bound `(1 / |DirFam|) * ∑ U, insideExcess U ≤ 4 s^2 q^{4 - n/2}`.
  have havg_split :
      ((q : ℝ) ^ m) ^ s / ((Fintype.card DirFam : ℝ) * (Fintype.card (LinMap F n m) : ℝ)) *
        ∑ U : DirFam,
          ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
            (extraMeetCount C U.1 A : ℝ) ≤
        2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) +
          (1 / (Fintype.card DirFam : ℝ)) * ∑ U : DirFam, insideExcess U := by
    have h1 :
        ((q : ℝ) ^ m) ^ s / ((Fintype.card DirFam : ℝ) * (Fintype.card (LinMap F n m) : ℝ)) *
          ∑ U : DirFam,
            ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
              (extraMeetCount C U.1 A : ℝ) =
        (1 / (Fintype.card DirFam : ℝ)) *
          ∑ U : DirFam, (((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
            ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
              (extraMeetCount C U.1 A : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => by ring
    rw [h1]
    calc (1 / (Fintype.card DirFam : ℝ)) *
          ∑ U : DirFam, (((q : ℝ) ^ m) ^ s / (Fintype.card (LinMap F n m) : ℝ) *
            ∑ A ∈ Finset.univ.filter (fun A : LinMap F n m => ∀ i : Fin s, isMatched C A (U.1 i)),
              (extraMeetCount C U.1 A : ℝ))
        ≤ (1 / (Fintype.card DirFam : ℝ)) *
          ∑ U : DirFam, (2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) + insideExcess U) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun U _ => hU_bound U) (by positivity)
      _ = 2 * lambdaParam F n m t * (q : ℝ) ^ (-(n : ℝ) / 2) +
          (1 / (Fintype.card DirFam : ℝ)) * ∑ U : DirFam, insideExcess U := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
          congr 1
          field_simp [ne_of_gt hDirFam_posR]
  -- Now bound `(1 / |DirFam|) * ∑ U, insideExcess U` by passing to uniform injective block maps `M`.
  unfold deltaS
  suffices hexcess : (1 / (Fintype.card DirFam : ℝ)) * ∑ U : DirFam, insideExcess U ≤
      4 * (s : ℝ) ^ 2 * (q : ℝ) ^ ((4 : ℝ) - (n : ℝ) / 2) by
    linarith [havg_split]
  let InjBlock := { M : (Fin s → Fin t → F) →ₗ[F] (Fin n → F) // Function.Injective M }
  let toDirFam : InjBlock → DirFam := fun ⟨M, hM⟩ =>
    ⟨fun i => ⟨LinearMap.range (blockOf M i), by
      have hinj : Function.Injective (blockOf M i) :=
        hM.comp (Pi.single_injective (M := fun _ : Fin s => Fin t → F) i)
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]⟩,
    isDirectFamily_of_injective M hM⟩
  let glCard : ℕ := (∏ i ∈ Finset.range t, (q ^ t - q ^ i)) ^ s
  have hglCard_pos : 0 < glCard := by
    refine pow_pos (Finset.prod_pos fun i hi => ?_) s
    have hi_lt : i < t := Finset.mem_range.mp hi
    have : q ^ i < q ^ t := Nat.pow_lt_pow_right (by omega) hi_lt
    omega
  have hfiber_card : ∀ U : DirFam,
      (Finset.univ.filter (fun M : InjBlock => toDirFam M = U)).card = glCard := by
    intro U
    rw [← Fintype.card_subtype]
    have h1 := card_injective_block_fiber U.1 U.2
    dsimp only [glCard]
    rw [← h1]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨M, hM⟩, hEq⟩ => ⟨M, hM, fun i => by
          have := congrArg (fun d : DirFam => (d.1 i).1) hEq
          exact this⟩
        invFun := fun ⟨M, hM, hR⟩ => ⟨⟨M, hM⟩, Subtype.ext (funext fun i => Subtype.ext (hR i))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcard_InjBlock : Fintype.card InjBlock = Fintype.card DirFam * glCard := by
    rw [Fintype.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := toDirFam) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hsum : ∀ U : DirFam,
        ∑ _M ∈ Finset.univ.filter (fun M : InjBlock => toDirFam M = U), 1 = glCard := by
      intro U
      rw [Finset.sum_const, smul_eq_mul, mul_one, hfiber_card U]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hInjBlock_posR : (0 : ℝ) < (Fintype.card InjBlock : ℝ) := by
    rw [hcard_InjBlock]; exact_mod_cast mul_pos hDirFam_pos hglCard_pos
  have havg_eq_InjBlock :
      (1 / (Fintype.card DirFam : ℝ)) * ∑ U : DirFam, insideExcess U =
      (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, insideExcess (toDirFam M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := toDirFam) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ U : DirFam,
        ∑ M ∈ Finset.univ.filter (fun M : InjBlock => toDirFam M = U), insideExcess (toDirFam M) =
          (glCard : ℝ) * insideExcess U := by
      intro U
      have hcongr : ∑ M ∈ Finset.univ.filter (fun M : InjBlock => toDirFam M = U), insideExcess (toDirFam M) =
          ∑ _M ∈ Finset.univ.filter (fun M : InjBlock => toDirFam M = U), insideExcess U :=
        Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card U]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hcard_InjBlock]
    push_cast
    have hglne : (glCard : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hglCard_pos)
    field_simp [ne_of_gt hDirFam_posR, hglne]
  rw [havg_eq_InjBlock]
  -- Define abstract non-coordinate `t`-subspaces `W₀ ⊆ (Fin s → Fin t → F)`.
  let coordBlock (i : Fin s) : Submodule F (Fin s → Fin t → F) :=
    LinearMap.range (LinearMap.single F (fun _ : Fin s => Fin t → F) i)
  let AbsSub := { W₀ : Submodule F (Fin s → Fin t → F) //
    Module.finrank F W₀ = t ∧ ∀ i : Fin s, W₀ ≠ coordBlock i }
  -- Note: `Fintype AbsSub` exists because `Fin s → Fin t → F` is finite.
  letI : Fintype (Submodule F (Fin s → Fin t → F)) :=
    Fintype.ofInjective (fun U : Submodule F (Fin s → Fin t → F) => (U : Set (Fin s → Fin t → F)))
      SetLike.coe_injective
  letI : Fintype AbsSub := Subtype.fintype _
  -- For each `W₀ : AbsSub`, choose an injective parametrization `α : (Fin t → F) →ₗ (Fin s → Fin t → F)`
  -- with `range α = W₀`.
  let paramOf (W₀ : AbsSub) : (Fin t → F) →ₗ[F] (Fin s → Fin t → F) :=
    W₀.1.subtype.comp ((Module.finBasis F W₀.1).equivFun.trans
      (LinearEquiv.funCongrLeft F F (finCongr W₀.2.1.symm))).symm.toLinearMap
  have hparam_inj : ∀ W₀ : AbsSub, Function.Injective (paramOf W₀) := fun W₀ =>
    W₀.1.injective_subtype.comp (LinearEquiv.injective _)
  have hparam_range : ∀ W₀ : AbsSub, LinearMap.range (paramOf W₀) = W₀.1 := by
    intro W₀
    ext v
    constructor
    · rintro ⟨x, rfl⟩; exact ((Module.finBasis F W₀.1).equivFun.trans
        (LinearEquiv.funCongrLeft F F (finCongr W₀.2.1.symm))).symm x |>.2
    · intro hv
      let e := (Module.finBasis F W₀.1).equivFun.trans
        (LinearEquiv.funCongrLeft F F (finCongr W₀.2.1.symm))
      exact ⟨e ⟨v, hv⟩, by simp [paramOf, e]⟩
  let coordProj (W₀ : AbsSub) (i : Fin s) : LinMap F t t :=
    (LinearMap.proj i).comp (paramOf W₀)
  -- For any `M : InjBlock`, `insideExcess (toDirFam M)` equals the sum over `W₀ : AbsSub` of the
  -- Fourier excess for `G = M ∘ paramOf W₀` and `D_i = blockOf M i ∘ coordProj W₀ i`.
  let termAbs (M : InjBlock) (W₀ : AbsSub) : ℝ :=
    ((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
      ∃ B' ∈ C, B'.comp (M.1.comp (paramOf W₀)) =
        ∑ i : Fin s, (B i).1.comp ((blockOf M.1 i).comp (coordProj W₀ i)))).card : ℝ) /
      ((C.card : ℝ) ^ s) - 1 / ((q : ℝ) ^ m)
  have hinside_eq_abs : ∀ M : InjBlock,
      insideExcess (toDirFam M) = ∑ W₀ : AbsSub, termAbs M W₀ := by
    intro M
    unfold insideExcess
    -- Bijection between `AbsSub` and `{W ∈ G(n, t) | W ≤ range M ∧ ∀ i, W ≠ U_i}` via `W₀ ↦ W₀.map M`.
    have hrangeM : (⨆ i : Fin s, ((toDirFam M).1 i).1) = LinearMap.range M.1 :=
      (range_eq_iSup_blockOf M.1).symm
    let mapSub : AbsSub → Grassmannian F n t := fun W₀ =>
      ⟨W₀.1.map M.1, by
        rw [(LinearEquiv.finrank_eq (Submodule.equivMapOfInjective M.1 M.2 W₀.1)).symm, W₀.2.1]⟩
    refine (Finset.sum_bij (fun W₀ _ => mapSub W₀) ?_ ?_ ?_ ?_).symm
    · intro W₀ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hrangeM]
        rintro _ ⟨x, _, rfl⟩
        exact LinearMap.mem_range_self M.1 x
      · intro i heq
        apply W₀.2.2 i
        have hsub : W₀.1.map M.1 = (coordBlock i).map M.1 := by
          have h1 : (mapSub W₀).1 = ((toDirFam M).1 i).1 := congrArg Subtype.val heq
          change (mapSub W₀).1 = (coordBlock i).map M.1
          rw [h1]
          ext v
          simp only [toDirFam, blockOf, coordBlock, Submodule.mem_map, LinearMap.mem_range]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨LinearMap.single F (fun _ : Fin s => Fin t → F) i x, ⟨x, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        ext x
        constructor
        · intro hx
          have : M.1 x ∈ (coordBlock i).map M.1 := hsub ▸ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := this
          exact M.2 hyx ▸ hy
        · intro hx
          have : M.1 x ∈ W₀.1.map M.1 := hsub.symm ▸ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hyx⟩ := this
          exact M.2 hyx ▸ hy
    · intro W₁ _ W₂ _ heq
      have hsub : W₁.1.map M.1 = W₂.1.map M.1 := congrArg Subtype.val heq
      apply Subtype.ext
      apply Submodule.ext
      intro x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (hsub ▸ ⟨x, hx, rfl⟩ : M.1 x ∈ W₂.1.map M.1)
        exact M.2 hyx ▸ hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := (hsub.symm ▸ ⟨x, hx, rfl⟩ : M.1 x ∈ W₁.1.map M.1)
        exact M.2 hyx ▸ hy
    · intro W hW
      have hWle : W.1 ≤ LinearMap.range M.1 := hrangeM ▸ (Finset.mem_filter.mp hW).2.1
      have hWne : ∀ i : Fin s, W ≠ (toDirFam M).1 i := (Finset.mem_filter.mp hW).2.2
      let W₀ : Submodule F (Fin s → Fin t → F) := W.1.comap M.1
      have hmapW₀ : W₀.map M.1 = W.1 := by
        ext v
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hv
          obtain ⟨x, rfl⟩ := hWle hv
          exact ⟨x, hv, rfl⟩
      have hW₀dim : Module.finrank F W₀ = t := by
        have := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective M.1 M.2 W₀)
        rw [hmapW₀, W.2] at this
        exact this
      have hW₀ne : ∀ i : Fin s, W₀ ≠ coordBlock i := by
        intro i heq
        apply hWne i
        apply Subtype.ext
        rw [← hmapW₀, heq]
        apply Submodule.ext
        intro v
        simp only [toDirFam, blockOf, coordBlock, Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨LinearMap.single F (fun _ : Fin s => Fin t → F) i x, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨W₀, hW₀dim, hW₀ne⟩, Finset.mem_univ _, Subtype.ext hmapW₀⟩
    · intro W₀ _
      dsimp only [termAbs]
      congr 4
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      -- Show the two `∃ B' ∈ C, ...` conditions are identical.
      have hglueM : ∀ (B' : LinMap F n m),
          (∀ w : (mapSub W₀).1, (h : w.1 ∈ ⨆ i : Fin s, ((toDirFam M).1 i).1) →
            directGlueMap (toDirFam M).1 (toDirFam M).2 (fun i => (B i).1) ⟨w.1, h⟩ = B' w.1) ↔
          B'.comp (M.1.comp (paramOf W₀)) =
            ∑ i : Fin s, (B i).1.comp ((blockOf M.1 i).comp (coordProj W₀ i)) := by
        intro B'
        -- Helper: for any `y : Fin s → Fin t → F`, `directGlueMap ... (M y) = ∑ i, B i (blockOf M i (y i))`.
        have hglue_eval : ∀ (y : Fin s → Fin t → F) (hy : M.1 y ∈ ⨆ i : Fin s, ((toDirFam M).1 i).1),
            directGlueMap (toDirFam M).1 (toDirFam M).2 (fun i => (B i).1) ⟨M.1 y, hy⟩ =
              ∑ i : Fin s, (B i).1 (blockOf M.1 i (y i)) := by
          intro y hy
          -- Pick any `A` agreeing with `B i` on `range (blockOf M i)` (e.g. extending `directGlueMap`).
          have hcard_pos : 0 < (Finset.univ.filter (fun A : LinMap F n m =>
              ∀ i : Fin s, A.domRestrict ((toDirFam M).1 i).1 =
                (B i).1.domRestrict ((toDirFam M).1 i).1)).card := by
            have hce := card_agree_direct_tuple (toDirFam M).1 (toDirFam M).2 (fun i => (B i).1)
            have hpos : 0 < (Fintype.card F ^ m) ^ (n - s * t) :=
              pow_pos (pow_pos Fintype.card_pos m) _
            convert hce ▸ hpos
          obtain ⟨A, hA⟩ := Finset.card_pos.mp hcard_pos
          have hAeq := (Finset.mem_filter.mp hA).2
          have hAS := (domRestrict_iSup_eq_directGlueMap_iff (toDirFam M).1 (toDirFam M).2
            (fun i => (B i).1) A).mpr hAeq
          have h1 : directGlueMap (toDirFam M).1 (toDirFam M).2 (fun i => (B i).1) ⟨M.1 y, hy⟩ =
              A (M.1 y) := (LinearMap.congr_fun hAS ⟨M.1 y, hy⟩).symm
          rw [h1]
          have hy_sum : y = ∑ i : Fin s, Pi.single i (y i) := by
            ext j r
            rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
            · simp
            · intro c _ hcj; simp [Pi.single_eq_of_ne (Ne.symm hcj)]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          conv_lhs => rw [hy_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmem : blockOf M.1 i (y i) ∈ ((toDirFam M).1 i).1 := ⟨y i, rfl⟩
          exact LinearMap.congr_fun (hAeq i) ⟨blockOf M.1 i (y i), hmem⟩
        constructor
        · intro h
          apply LinearMap.ext
          intro x
          have hxW : paramOf W₀ x ∈ W₀.1 := hparam_range W₀ ▸ LinearMap.mem_range_self _ x
          have hMx : M.1 (paramOf W₀ x) ∈ (mapSub W₀).1 := ⟨paramOf W₀ x, hxW, rfl⟩
          have hMxS : M.1 (paramOf W₀ x) ∈ ⨆ i : Fin s, ((toDirFam M).1 i).1 :=
            hrangeM.symm ▸ LinearMap.mem_range_self M.1 _
          have h1 := h ⟨M.1 (paramOf W₀ x), hMx⟩ hMxS
          rw [hglue_eval (paramOf W₀ x) hMxS] at h1
          simpa [LinearMap.sum_apply, coordProj] using h1.symm
        · intro h ⟨v, hv⟩ hvS
          obtain ⟨y, hyW₀, rfl⟩ := hv
          obtain ⟨x, rfl⟩ : y ∈ LinearMap.range (paramOf W₀) := hparam_range W₀ ▸ hyW₀
          rw [hglue_eval (paramOf W₀ x) hvS]
          have h1 := LinearMap.congr_fun h x
          simpa [LinearMap.sum_apply, coordProj] using h1.symm
      constructor
      · rintro ⟨B', hB'C, h⟩; exact ⟨B', hB'C, (hglueM B').mpr h⟩
      · rintro ⟨B', hB'C, h⟩; exact ⟨B', hB'C, (hglueM B').mp h⟩
  simp_rw [hinside_eq_abs]
  rw [Finset.sum_comm, Finset.mul_sum]
  -- Step 4: Bound `(1 / |InjBlock|) * ∑ M : InjBlock, termAbs M W₀` for each `W₀ : AbsSub`.
  -- Partition `AbsSub` by whether all nonzero `coordProj W₀ i` are invertible!
  let isAllInv (W₀ : AbsSub) : Prop :=
    ∀ i : Fin s, coordProj W₀ i = 0 ∨ Function.Bijective (coordProj W₀ i)
  let activeSet (W₀ : AbsSub) : Finset (Fin s) :=
    Finset.univ.filter (fun i : Fin s => coordProj W₀ i ≠ 0)
  have hterm_zero_singular : ∀ (W₀ : AbsSub), ¬ isAllInv W₀ →
      ∀ M : InjBlock, termAbs M W₀ = 0 := by
    intro W₀ hsing M
    unfold isAllInv at hsing
    push Not at hsing
    obtain ⟨i₀, hi₀_ne, hi₀_notbij⟩ := hsing
    -- By `fourier_inversion_inside`, `termAbs M W₀` is `(1/Q) * ∑_{P ≠ 0} ...`.
    have hinv := fourier_inversion_inside hC hk χ hχ (M.1.comp (paramOf W₀))
      (M.2.comp (hparam_inj W₀)) (fun i => (blockOf M.1 i).comp (coordProj W₀ i))
    have htermC : (termAbs M W₀ : ℂ) =
        (1 / ((q : ℂ) ^ m)) *
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
            starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
              ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
      have hcast : (termAbs M W₀ : ℂ) =
          (((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
            ∃ B' ∈ C, B'.comp (M.1.comp (paramOf W₀)) =
              ∑ i : Fin s, (B i).1.comp ((blockOf M.1 i).comp (coordProj W₀ i)))).card : ℝ) /
            ((C.card : ℝ) ^ s) : ℂ) - (1 / ((q : ℂ) ^ m)) := by
        dsimp only [termAbs]; push_cast; rfl
      rw [hcast, hinv]
      -- Split `∑ P` into `P = 0` (which gives `1`), `0 < rank P < t` (vanishes by Lemma 1a), and `rank P = t`.
      have hP0 : starRingEnd ℂ (bP χ C (0 : LinMap F m t) (M.1.comp (paramOf W₀))) *
          ∏ i : Fin s, bP χ C (0 : LinMap F m t) ((blockOf M.1 i).comp (coordProj W₀ i)) = 1 := by
        have hb0 : ∀ G : LinMap F t n, bP χ C (0 : LinMap F m t) G = 1 := fun G => by
          unfold bP
          simp only [LinearMap.zero_comp, linTrace_zero, AddChar.map_zero_eq_one, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          exact one_div_mul_cancel (by exact_mod_cast (ne_of_gt hCpos))
        simp [hb0]
      have hsum_split :
          ∑ P : LinMap F m t,
            starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
              ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) =
          1 + ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
            starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
              ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LinMap F m t)), hP0]
        congr 1
        refine (Finset.sum_subset (fun P hP => by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ P⟩
          intro h0
          have hr := (Finset.mem_filter.mp hP).2
          rw [h0] at hr
          have hr0 : mapRank (0 : LinMap F m t) = 0 := by
            unfold mapRank; rw [LinearMap.range_zero, finrank_bot]
          omega) (fun P hP hnot => ?_)).symm
        have hPne : P ≠ 0 := (Finset.mem_erase.mp hP).1
        have hPpos : 0 < mapRank P := by
          by_contra h0
          have hr0 : Module.finrank F (LinearMap.range P) = 0 := by unfold mapRank at h0; omega
          exact hPne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0))
        have hPle : mapRank P ≤ t := by
          unfold mapRank
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range P)
        have hPneq : mapRank P ≠ t := fun heq => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        have hPlt : mapRank P < t := by omega
        rw [lemma1_vanishing hC hk χ hχ (M.2.comp (hparam_inj W₀)) hPpos hPlt, map_zero, zero_mul]
      rw [hsum_split, mul_add, mul_one, add_sub_cancel_left]
    -- Now show every `rank P = t` term vanishes because `b_P(blockOf M i₀ ∘ coordProj W₀ i₀) = 0`!
    have hvanish : ∀ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
        bP χ C P ((blockOf M.1 i₀).comp (coordProj W₀ i₀)) = 0 := by
      intro P hP
      have hPrk : mapRank P = t := (Finset.mem_filter.mp hP).2
      unfold bP
      have hcyc : ∀ B ∈ C,
          linTrace ((P.comp B).comp ((blockOf M.1 i₀).comp (coordProj W₀ i₀))) =
            linTrace ((((blockOf M.1 i₀).comp (coordProj W₀ i₀)).comp P).comp B) := by
        intro B _
        rw [linTrace_comp_comm, ← LinearMap.comp_assoc]
      rw [Finset.sum_congr rfl (fun B hB => by rw [hcyc B hB])]
      -- Compute `mapRank (((blockOf M.1 i₀).comp (coordProj W₀ i₀)).comp P) = mapRank (coordProj W₀ i₀)`.
      have hPsurj : Function.Surjective P :=
        LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hPrk))
      have hbinj : Function.Injective (blockOf M.1 i₀) :=
        M.2.comp (Pi.single_injective (M := fun _ : Fin s => Fin t → F) i₀)
      have hrk_eq : mapRank (((blockOf M.1 i₀).comp (coordProj W₀ i₀)).comp P) =
          mapRank (coordProj W₀ i₀) := by
        have hrangeP : LinearMap.range (((blockOf M.1 i₀).comp (coordProj W₀ i₀)).comp P) =
            LinearMap.range ((blockOf M.1 i₀).comp (coordProj W₀ i₀)) := by
          ext v
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨P x, rfl⟩
          · rintro ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hPsurj y; exact ⟨x, rfl⟩
        unfold mapRank
        rw [hrangeP, LinearMap.range_comp]
        exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (blockOf M.1 i₀) hbinj _)).symm
      have hr1 : 1 ≤ mapRank (coordProj W₀ i₀) := by
        by_contra h0
        have hr0 : Module.finrank F (LinearMap.range (coordProj W₀ i₀)) = 0 := by
          unfold mapRank at h0; omega
        exact hi₀_ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0))
      have hrk : mapRank (coordProj W₀ i₀) ≤ k := by
        have hle : mapRank (coordProj W₀ i₀) ≤ t := by
          unfold mapRank
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (coordProj W₀ i₀))
        have hne : mapRank (coordProj W₀ i₀) ≠ t := by
          intro heq
          apply hi₀_notbij
          have hsurj : Function.Surjective (coordProj W₀ i₀) :=
            LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
          exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, rfl⟩
        omega
      rw [mrd_char_sum_eq_zero hC (le_of_lt hk) χ hχ (hrk_eq ▸ hr1) (hrk_eq ▸ hrk), mul_zero]
    have hzeroC : (termAbs M W₀ : ℂ) = 0 := by
      rw [htermC]
      have hsum0 : ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
          starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
            ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) = 0 := by
        refine Finset.sum_eq_zero fun P hP => ?_
        have hprod0 : ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (hvanish P hP)
        rw [hprod0, mul_zero]
      rw [hsum0, mul_zero]
    exact Complex.ofReal_eq_zero.mp hzeroC
  -- Now bound the average of `termAbs M W₀` for `isAllInv W₀`:
  -- `activeSet W₀` has size `h ≥ 2`, and `(1 / |InjBlock|) * ∑ M, termAbs M W₀ ≤ 2 * q^{-n*k*(h-1)/2}`.
  have hact_ge2 : ∀ W₀ : AbsSub, isAllInv W₀ → 2 ≤ (activeSet W₀).card := by
    intro W₀ hinv
    have hne0 : (activeSet W₀).card ≠ 0 := by
      intro h0
      have hemp : activeSet W₀ = ∅ := Finset.card_eq_zero.mp h0
      have hparam0 : paramOf W₀ = 0 := by
        apply LinearMap.ext; intro x; ext i r
        have hi : coordProj W₀ i = 0 := by
          by_contra hne
          have : i ∈ activeSet W₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        exact congrFun (LinearMap.congr_fun hi x) r
      have hzero_dim : Module.finrank F W₀.1 = 0 := by
        rw [← hparam_range W₀, hparam0, LinearMap.range_zero, finrank_bot]
      rw [W₀.2.1] at hzero_dim; omega
    have hne1 : (activeSet W₀).card ≠ 1 := by
      intro h1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      apply W₀.2.2 i₀
      have hle : W₀.1 ≤ coordBlock i₀ := by
        rw [← hparam_range W₀]
        rintro _ ⟨x, rfl⟩
        refine ⟨paramOf W₀ x i₀, ?_⟩
        ext j r
        by_cases hj : j = i₀
        · subst hj; simp
        · have hj0 : coordProj W₀ j = 0 := by
            by_contra hne
            have : j ∈ activeSet W₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hi₀, Finset.mem_singleton] at this
            exact hj this
          have h1 := congrFun (LinearMap.congr_fun hj0 x) r
          change (Pi.single i₀ (paramOf W₀ x i₀) : Fin s → Fin t → F) j r = paramOf W₀ x j r
          rw [Pi.single_eq_of_ne hj]
          exact h1.symm
      have hdim_cb : Module.finrank F (coordBlock i₀) = t := by
        have hinj : Function.Injective (LinearMap.single F (fun _ : Fin s => Fin t → F) i₀) :=
          Pi.single_injective (M := fun _ : Fin s => Fin t → F) i₀
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [W₀.2.1, hdim_cb])
    omega
  have hterm_allInv_bound : ∀ (W₀ : AbsSub), isAllInv W₀ →
      (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀ ≤
        2 * (q : ℝ) ^ (-((n * k : ℕ) : ℝ) * (((activeSet W₀).card - 1 : ℕ) : ℝ) / 2) := by
    intro W₀ hinv
    set H := activeSet W₀
    set h := H.card
    have hh2 : 2 ≤ h := hact_ge2 W₀ hinv
    -- For each `M : InjBlock`, bound `termAbs M W₀` by `(1/Q) * ∑_{rank P = t} g_P(∑_{i ∈ H} M_i A_i) * ∏_{i ∈ H} g_P(M_i A_i)`.
    have hM_bound : ∀ M : InjBlock,
        termAbs M W₀ ≤
          (1 / ((q : ℝ) ^ m)) *
            ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
              gP χ C P (∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i)) *
                ∏ i ∈ H, gP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
      intro M
      have hinvF := fourier_inversion_inside hC hk χ hχ (M.1.comp (paramOf W₀))
        (M.2.comp (hparam_inj W₀)) (fun i => (blockOf M.1 i).comp (coordProj W₀ i))
      -- Rewrite `M ∘ paramOf W₀ = ∑ i ∈ H, blockOf M i ∘ coordProj W₀ i`.
      have hG_eq : M.1.comp (paramOf W₀) = ∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i) := by
        apply LinearMap.ext
        intro x
        have hy : paramOf W₀ x = ∑ i : Fin s, Pi.single i (paramOf W₀ x i) := by
          ext j r
          rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro c _ hcj; simp [Pi.single_eq_of_ne (Ne.symm hcj)]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp only [LinearMap.comp_apply, LinearMap.sum_apply]
        conv_lhs => rw [hy, map_sum]
        rw [← Finset.sum_subset (Finset.subset_univ H)]
        · refine Finset.sum_congr rfl fun i _ => rfl
        · intro i _ hi
          have hi0 : coordProj W₀ i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          have hxi : paramOf W₀ x i = 0 := LinearMap.congr_fun hi0 x
          simp [hxi]
      -- Each inactive `i ∉ H` has `b_P(0) = 1`.
      have hb0_inactive : ∀ (P : LinMap F m t) (i : Fin s), i ∉ H →
          bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) = 1 := by
        intro P i hi
        have hi0 : coordProj W₀ i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        unfold bP
        simp only [hi0, LinearMap.comp_zero, linTrace_zero, AddChar.map_zero_eq_one,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel (by exact_mod_cast (ne_of_gt hCpos))
      -- Exact complex formula for `termAbs M W₀`:
      have htermC : (termAbs M W₀ : ℂ) =
          (1 / ((q : ℂ) ^ m)) *
            ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
              starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                ∏ i ∈ H, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
        have hcast : (termAbs M W₀ : ℂ) =
            (((Finset.univ.filter (fun B : Fin s → { B : LinMap F n m // B ∈ C } =>
              ∃ B' ∈ C, B'.comp (M.1.comp (paramOf W₀)) =
                ∑ i : Fin s, (B i).1.comp ((blockOf M.1 i).comp (coordProj W₀ i)))).card : ℝ) /
              ((C.card : ℝ) ^ s) : ℂ) - (1 / ((q : ℂ) ^ m)) := by
          dsimp only [termAbs]; push_cast; rfl
        rw [hcast, hinvF]
        have hP0 : starRingEnd ℂ (bP χ C (0 : LinMap F m t) (M.1.comp (paramOf W₀))) *
            ∏ i : Fin s, bP χ C (0 : LinMap F m t) ((blockOf M.1 i).comp (coordProj W₀ i)) = 1 := by
          have hb0 : ∀ G : LinMap F t n, bP χ C (0 : LinMap F m t) G = 1 := fun G => by
            unfold bP
            simp only [LinearMap.zero_comp, linTrace_zero, AddChar.map_zero_eq_one, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            exact one_div_mul_cancel (by exact_mod_cast (ne_of_gt hCpos))
          simp [hb0]
        have hsum_split :
            ∑ P : LinMap F m t,
              starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) =
            1 + ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
              starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                ∏ i ∈ H, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : LinMap F m t)), hP0]
          congr 1
          have hsub_eq :
              ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                  ∏ i : Fin s, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) =
              ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                  ∏ i ∈ H, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
            refine Finset.sum_congr rfl fun P _ => ?_
            congr 1
            exact (Finset.prod_subset (Finset.subset_univ H) (fun i _ hi => hb0_inactive P i hi)).symm
          rw [← hsub_eq]
          refine (Finset.sum_subset (fun P hP => by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ P⟩
            intro h0
            have hr := (Finset.mem_filter.mp hP).2
            rw [h0] at hr
            have hr0 : mapRank (0 : LinMap F m t) = 0 := by
              unfold mapRank; rw [LinearMap.range_zero, finrank_bot]
            omega) (fun P hP hnot => ?_)).symm
          have hPne : P ≠ 0 := (Finset.mem_erase.mp hP).1
          have hPpos : 0 < mapRank P := by
            by_contra h0
            have hr0 : Module.finrank F (LinearMap.range P) = 0 := by unfold mapRank at h0; omega
            exact hPne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0))
          have hPle : mapRank P ≤ t := by
            unfold mapRank
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range P)
          have hPneq : mapRank P ≠ t := fun heq => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          have hPlt : mapRank P < t := by omega
          rw [lemma1_vanishing hC hk χ hχ (M.2.comp (hparam_inj W₀)) hPpos hPlt, map_zero, zero_mul]
        rw [hsum_split, mul_add, mul_one, add_sub_cancel_left]
      -- Take norms (using `x ≤ |x| = ‖(x : ℂ)‖`).
      calc termAbs M W₀ ≤ ‖(termAbs M W₀ : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
        _ = ‖(1 / ((q : ℂ) ^ m)) *
              ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                starRingEnd ℂ (bP χ C P (M.1.comp (paramOf W₀))) *
                  ∏ i ∈ H, bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i))‖ := by rw [htermC]
        _ ≤ (1 / ((q : ℝ) ^ m)) *
              ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                ‖bP χ C P (M.1.comp (paramOf W₀))‖ *
                  ∏ i ∈ H, ‖bP χ C P ((blockOf M.1 i).comp (coordProj W₀ i))‖ := by
            rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun P _ => ?_)
            rw [norm_mul, Complex.norm_conj, norm_prod]
        _ = (1 / ((q : ℝ) ^ m)) *
              ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                gP χ C P (∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i)) *
                  ∏ i ∈ H, gP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) := by
            congr 1
            refine Finset.sum_congr rfl fun P _ => ?_
            have hGinj : Function.Injective (M.1.comp (paramOf W₀)) :=
              M.2.comp (hparam_inj W₀)
            rw [← hG_eq]
            simp only [gP, hGinj, ↓reduceIte]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hAi_ne : coordProj W₀ i ≠ 0 := (Finset.mem_filter.mp hi).2
            have hAi_bij : Function.Bijective (coordProj W₀ i) := (hinv i).resolve_left hAi_ne
            have hDi_inj : Function.Injective ((blockOf M.1 i).comp (coordProj W₀ i)) :=
              (M.2.comp (Pi.single_injective (M := fun _ : Fin s => Fin t → F) i)).comp hAi_bij.1
            simp only [hDi_inj, ↓reduceIte]
    -- Average `hM_bound` over `M : InjBlock`, drop the injection indicator (factor `≤ 2` by `card_injective_block_ge_half`),
    -- and apply `cauchy_schwarz_product_expectation` + Lemma 1!
    let AllBlock := (Fin s → Fin t → F) →ₗ[F] (Fin n → F)
    have hTot_pos : (0 : ℝ) < (Fintype.card AllBlock : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := AllBlock)
    have hhalf_ratio : (1 / (Fintype.card InjBlock : ℝ)) ≤ 2 / (Fintype.card AllBlock : ℝ) := by
      rw [div_le_div_iff₀ hInjBlock_posR hTot_pos, one_mul]
      exact_mod_cast card_injective_block_ge_half (F := F) hst_lt_n
    -- For each `P`, the unrestricted average over `M : AllBlock` equals the independent average over `D : Fin h → LinMap F t n`.
    have hunres_bound : ∀ P : LinMap F m t,
        (1 / (Fintype.card AllBlock : ℝ)) *
          ∑ M : AllBlock,
            gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
              ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)) ≤
          MP χ C P * (Real.sqrt (MP χ C P)) ^ (h - 1) := fun P =>
      unrestricted_block_expectation_le (gP χ C P)
        (fun f => by unfold gP; split_ifs <;> [exact norm_nonneg _; exact le_rfl])
        H hh2 (coordProj W₀) (fun i hi => (hinv i).resolve_left (Finset.mem_filter.mp hi).2)
    -- Combine `hM_bound`, `hhalf_ratio`, `hunres_bound`, and Lemma 1 (`lemma1_max_MP` + `lemma1_sum_MP`)!
    calc (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀
        ≤ (1 / (Fintype.card InjBlock : ℝ)) *
          ∑ M : InjBlock, (1 / ((q : ℝ) ^ m)) *
            ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
              gP χ C P (∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i)) *
                ∏ i ∈ H, gP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => hM_bound M) (by positivity)
      _ ≤ (2 / (Fintype.card AllBlock : ℝ)) *
          ∑ M : AllBlock, (1 / ((q : ℝ) ^ m)) *
            ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
              gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)) := by
          have hnn : ∀ M : AllBlock,
              0 ≤ (1 / ((q : ℝ) ^ m)) *
                ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                  gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                    ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)) := fun M =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ =>
              mul_nonneg (by unfold gP; split_ifs <;> [exact norm_nonneg _; exact le_rfl])
                (Finset.prod_nonneg fun i _ => by unfold gP; split_ifs <;> [exact norm_nonneg _; exact le_rfl]))
          have hsum_le :
              ∑ M : InjBlock, (1 / ((q : ℝ) ^ m)) *
                ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                  gP χ C P (∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i)) *
                    ∏ i ∈ H, gP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) ≤
              ∑ M : AllBlock, (1 / ((q : ℝ) ^ m)) *
                ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                  gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                    ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)) := by
            have hsub_eq :
                ∑ M : InjBlock, (1 / ((q : ℝ) ^ m)) *
                  ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                    gP χ C P (∑ i ∈ H, (blockOf M.1 i).comp (coordProj W₀ i)) *
                      ∏ i ∈ H, gP χ C P ((blockOf M.1 i).comp (coordProj W₀ i)) =
                ∑ M ∈ Finset.univ.filter (fun M : AllBlock => Function.Injective M),
                  (1 / ((q : ℝ) ^ m)) *
                    ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                      gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                        ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)) :=
              (Finset.sum_subtype (Finset.univ.filter (fun M : AllBlock => Function.Injective M))
                (fun M => by simp) (fun M => (1 / ((q : ℝ) ^ m)) *
                  ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
                    gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                      ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i)))).symm
            rw [hsub_eq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun M _ _ => hnn M)
          exact mul_le_mul hhalf_ratio hsum_le
            (Finset.sum_nonneg fun M _ => hnn M.1) (by positivity)
      _ = (2 / ((q : ℝ) ^ m)) *
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
            ((1 / (Fintype.card AllBlock : ℝ)) *
              ∑ M : AllBlock,
                gP χ C P (∑ i ∈ H, (blockOf M i).comp (coordProj W₀ i)) *
                  ∏ i ∈ H, gP χ C P ((blockOf M i).comp (coordProj W₀ i))) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => by ring
      _ ≤ (2 / ((q : ℝ) ^ m)) *
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
            MP χ C P * (Real.sqrt (MP χ C P)) ^ (h - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => hunres_bound P) (by positivity)
      _ ≤ (2 / ((q : ℝ) ^ m)) *
          ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t),
            MP χ C P * (Real.sqrt ((q : ℝ) ^ (-((n * k : ℕ) : ℤ)))) ^ (h - 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P hP => ?_) (by positivity)
          have hMP_nn : 0 ≤ MP χ C P :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hMP_le := lemma1_max_MP hC hk χ hχ (Finset.mem_filter.mp hP).2
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hMP_le) _) hMP_nn
      _ = (2 / ((q : ℝ) ^ m)) *
          (∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), MP χ C P) *
          (Real.sqrt ((q : ℝ) ^ (-((n * k : ℕ) : ℤ)))) ^ (h - 1) := by
          rw [← Finset.sum_mul, mul_assoc]
      _ ≤ (2 / ((q : ℝ) ^ m)) * ((q : ℝ) ^ m) *
          (Real.sqrt ((q : ℝ) ^ (-((n * k : ℕ) : ℤ)))) ^ (h - 1) := by
          have hsumMP : ∑ P ∈ Finset.univ.filter (fun P : LinMap F m t => mapRank P = t), MP χ C P ≤
              (q : ℝ) ^ m := le_trans (lemma1_sum_MP hC hk χ hχ) (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsumMP (by positivity)) (by positivity)
      _ = 2 * (q : ℝ) ^ (-((n * k : ℕ) : ℝ) * ((h - 1 : ℕ) : ℝ) / 2) := by
          have hQne : (q : ℝ) ^ m ≠ 0 := ne_of_gt hQ_pos
          rw [div_mul_cancel₀ _ hQne]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (le_of_lt hq_pos),
            ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
          congr 1
          push_cast
          ring
  -- Step 5: Count `W₀ : AbsSub` with `isAllInv W₀` and `activeSet W₀ = S₀` (size `h`): at most `q^{(h-1) t^2}`.
  have hcount_S₀ : ∀ (S₀ : Finset (Fin s)), 2 ≤ S₀.card →
      (Finset.univ.filter (fun W₀ : AbsSub => isAllInv W₀ ∧ activeSet W₀ = S₀)).card ≤
        (q ^ (t ^ 2)) ^ (S₀.card - 1) := by
    intro S₀ hS₀2
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ : Fin s := S₀.min' hS₀ne
    have hi₀S : i₀ ∈ S₀ := Finset.min'_mem S₀ hS₀ne
    let S' : Finset (Fin s) := S₀.erase i₀
    have hS'card : S'.card = S₀.card - 1 := Finset.card_erase_of_mem hi₀S
    -- Map each `W₀` in the filter to `(coordProj W₀ j ∘ (coordProj W₀ i₀)⁻¹)_{j ∈ S'}`!
    let encode : { W₀ : AbsSub // isAllInv W₀ ∧ activeSet W₀ = S₀ } →
        ({ j : Fin s // j ∈ S' } → LinMap F t t) := fun ⟨W₀, hinv, hact⟩ j =>
      let e₀ : (Fin t → F) ≃ₗ[F] (Fin t → F) :=
        LinearEquiv.ofBijective (coordProj W₀ i₀)
          ((hinv i₀).resolve_left (Finset.mem_filter.mp (show i₀ ∈ activeSet W₀ from hact ▸ hi₀S)).2)
      (coordProj W₀ j.1).comp e₀.symm.toLinearMap
    have hencode_inj : Function.Injective encode := by
      intro ⟨W₁, hinv₁, hact₁⟩ ⟨W₂, hinv₂, hact₂⟩ heq
      let e₁ : (Fin t → F) ≃ₗ[F] (Fin t → F) :=
        LinearEquiv.ofBijective (coordProj W₁ i₀)
          ((hinv₁ i₀).resolve_left (Finset.mem_filter.mp (show i₀ ∈ activeSet W₁ from hact₁ ▸ hi₀S)).2)
      let e₂ : (Fin t → F) ≃ₗ[F] (Fin t → F) :=
        LinearEquiv.ofBijective (coordProj W₂ i₀)
          ((hinv₂ i₀).resolve_left (Finset.mem_filter.mp (show i₀ ∈ activeSet W₂ from hact₂ ▸ hi₀S)).2)
      have hparam_eq : (paramOf W₁).comp e₁.symm.toLinearMap =
          (paramOf W₂).comp e₂.symm.toLinearMap := by
        apply LinearMap.ext; intro x; ext j r
        by_cases hj : j = i₀
        · subst hj
          have h1 : coordProj W₁ i₀ (e₁.symm x) = x := e₁.apply_symm_apply x
          have h2 : coordProj W₂ i₀ (e₂.symm x) = x := e₂.apply_symm_apply x
          exact congrFun (h1.trans h2.symm) r
        · by_cases hjS : j ∈ S₀
          · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hj, hjS⟩
            have h1 := congrFun heq ⟨j, hjS'⟩
            exact congrFun (LinearMap.congr_fun h1 x) r
          · have h1 : coordProj W₁ j = 0 := by
              by_contra hne
              exact hjS (hact₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            have h2 : coordProj W₂ j = 0 := by
              by_contra hne
              exact hjS (hact₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            change coordProj W₁ j (e₁.symm x) r = coordProj W₂ j (e₂.symm x) r
            rw [h1, h2]; rfl
      apply Subtype.ext; apply Subtype.ext
      rw [← hparam_range W₁, ← hparam_range W₂]
      have hr₁ : LinearMap.range ((paramOf W₁).comp e₁.symm.toLinearMap) = LinearMap.range (paramOf W₁) := by
        ext v; constructor
        · rintro ⟨x, rfl⟩; exact ⟨e₁.symm x, rfl⟩
        · rintro ⟨y, rfl⟩; exact ⟨e₁ y, by simp⟩
      have hr₂ : LinearMap.range ((paramOf W₂).comp e₂.symm.toLinearMap) = LinearMap.range (paramOf W₂) := by
        ext v; constructor
        · rintro ⟨x, rfl⟩; exact ⟨e₂.symm x, rfl⟩
        · rintro ⟨y, rfl⟩; exact ⟨e₂ y, by simp⟩
      rw [← hr₁, ← hr₂, hparam_eq]
    have hcard_le := Fintype.card_le_of_injective encode hencode_inj
    rw [Fintype.card_subtype] at hcard_le
    rw [Fintype.card_fun, Fintype.card_coe, hS'card, card_linMap] at hcard_le
    have hrhs : ((Fintype.card F ^ t) ^ t) ^ (S₀.card - 1) = (q ^ (t ^ 2)) ^ (S₀.card - 1) := by
      dsimp only [q]
      rw [← pow_mul, ← pow_mul, ← pow_mul, sq, mul_assoc]
    rw [hrhs] at hcard_le
    exact hcard_le
  -- Step 6: Sum over `W₀ : AbsSub`, group by `S₀ = activeSet W₀` and `h = S₀.card`, and apply `lemma2_arith_bound`!
  set z : ℝ := (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - (n : ℝ) * (k : ℝ) / 2)
  have hsum_abs :
      ∑ W₀ : AbsSub, (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀ ≤
        2 * ∑ h ∈ Finset.Icc 2 s, (Nat.choose s h : ℝ) * z ^ (h - 1) := by
    -- Drop singular `W₀` (each contributes `0`).
    have hdrop_sing :
        ∑ W₀ : AbsSub, (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀ =
        ∑ W₀ ∈ Finset.univ.filter isAllInv,
          (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun W₀ _ hnot => ?_).symm
      have hsing : ¬ isAllInv W₀ := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hterm_zero_singular W₀ hsing]
    rw [hdrop_sing]
    -- Group by `S₀ = activeSet W₀` in `{S₀ : Finset (Fin s) | 2 ≤ S₀.card}`.
    rw [← Finset.sum_fiberwise_of_maps_to (g := activeSet)
      (t := Finset.univ.filter (fun S₀ : Finset (Fin s) => 2 ≤ S₀.card))
      (fun W₀ hW₀ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hact_ge2 W₀ (Finset.mem_filter.mp hW₀).2⟩)]
    -- Bound each `S₀` fiber by `2 * z^{S₀.card - 1}`.
    have hfiber_S₀ : ∀ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin s) => 2 ≤ S₀.card),
        ∑ W₀ ∈ (Finset.univ.filter isAllInv).filter (fun W₀ => activeSet W₀ = S₀),
          (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀ ≤
          2 * z ^ (S₀.card - 1) := by
      intro S₀ hS₀
      have hS₀2 : 2 ≤ S₀.card := (Finset.mem_filter.mp hS₀).2
      have hfilt_eq : (Finset.univ.filter isAllInv).filter (fun W₀ => activeSet W₀ = S₀) =
          Finset.univ.filter (fun W₀ : AbsSub => isAllInv W₀ ∧ activeSet W₀ = S₀) := by
        ext W₀; simp
      rw [hfilt_eq]
      calc ∑ W₀ ∈ Finset.univ.filter (fun W₀ : AbsSub => isAllInv W₀ ∧ activeSet W₀ = S₀),
            (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀
          ≤ ∑ _W₀ ∈ Finset.univ.filter (fun W₀ : AbsSub => isAllInv W₀ ∧ activeSet W₀ = S₀),
              (2 * (q : ℝ) ^ (-((n * k : ℕ) : ℝ) * ((S₀.card - 1 : ℕ) : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun W₀ hW₀ => ?_
            have h1 := (Finset.mem_filter.mp hW₀).2
            rw [← h1.2]
            exact hterm_allInv_bound W₀ h1.1
        _ = ((Finset.univ.filter (fun W₀ : AbsSub => isAllInv W₀ ∧ activeSet W₀ = S₀)).card : ℝ) *
              (2 * (q : ℝ) ^ (-((n * k : ℕ) : ℝ) * ((S₀.card - 1 : ℕ) : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((q ^ (t ^ 2)) ^ (S₀.card - 1) : ℕ) : ℝ) *
              (2 * (q : ℝ) ^ (-((n * k : ℕ) : ℝ) * ((S₀.card - 1 : ℕ) : ℝ) / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hcount_S₀ S₀ hS₀2
        _ = 2 * z ^ (S₀.card - 1) := by
            push_cast
            rw [← Real.rpow_natCast ((q : ℝ) ^ (t ^ 2)), ← Real.rpow_natCast (q : ℝ) (t ^ 2),
              ← Real.rpow_mul (le_of_lt hq_pos)]
            have hzpow : z ^ (S₀.card - 1) =
                (q : ℝ) ^ ((((t ^ 2 : ℕ) : ℝ) - (n : ℝ) * (k : ℝ) / 2) * ((S₀.card - 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast z, ← Real.rpow_mul (le_of_lt hq_pos)]
            rw [hzpow]
            have hmul_comm :
                (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) * ((S₀.card - 1 : ℕ) : ℝ)) *
                (2 * (q : ℝ) ^ (-((n : ℝ) * (k : ℝ)) * ((S₀.card - 1 : ℕ) : ℝ) / 2)) =
                2 * ((q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) * ((S₀.card - 1 : ℕ) : ℝ)) *
                  (q : ℝ) ^ (-((n : ℝ) * (k : ℝ)) * ((S₀.card - 1 : ℕ) : ℝ) / 2)) := by ring
            rw [hmul_comm, ← Real.rpow_add hq_pos]
            congr 2
            ring
    calc ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin s) => 2 ≤ S₀.card),
          ∑ W₀ ∈ (Finset.univ.filter isAllInv).filter (fun W₀ => activeSet W₀ = S₀),
            (1 / (Fintype.card InjBlock : ℝ)) * ∑ M : InjBlock, termAbs M W₀
        ≤ ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin s) => 2 ≤ S₀.card),
            2 * z ^ (S₀.card - 1) := Finset.sum_le_sum hfiber_S₀
      _ = 2 * ∑ h ∈ Finset.Icc 2 s, (Nat.choose s h : ℝ) * z ^ (h - 1) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 2 s)
            (fun S₀ hS₀ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS₀).2,
              by simpa using Finset.card_le_univ S₀⟩), Finset.mul_sum]
          refine Finset.sum_congr rfl fun h hh => ?_
          have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
          have hfilt : (Finset.univ.filter (fun S₀ : Finset (Fin s) => 2 ≤ S₀.card)).filter
              (fun S₀ => S₀.card = h) = Finset.powersetCard h (Finset.univ : Finset (Fin s)) := by
            ext S₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
              Finset.subset_univ]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · intro hc; exact ⟨hc ▸ hh2, hc⟩
          rw [hfilt]
          have hcongr : ∑ S₀ ∈ Finset.powersetCard h (Finset.univ : Finset (Fin s)), 2 * z ^ (S₀.card - 1) =
              ∑ _S₀ ∈ Finset.powersetCard h (Finset.univ : Finset (Fin s)), 2 * z ^ (h - 1) :=
            Finset.sum_congr rfl fun S₀ hS₀ => by rw [(Finset.mem_powersetCard.mp hS₀).2]
          rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_trans hsum_abs (lemma2_arith_bound hq2 hk1 hR hs)

end Lemma2Main

end InfoTheory.PaperProofs.MrdAgreementProcess
