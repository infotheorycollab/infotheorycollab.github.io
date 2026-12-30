import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.Ag32EndToEnd

/-!
# Minor-Monotonicity of Branchwidth & Uniform Linear-View `BSC(α)` Bridge (Theorem 5)

Provides two clean, general building blocks closing P0-2 of Theorem 5 (`thm:ag32`):
1. **Minor-monotonicity of branchwidth (`minor_branchwidth_le`, `branchwidth_congr_rank`):**
   Deleting elements and contracting a subset `C` of columns never increases matroid branchwidth.
2. **Uniform linear-view `BSC(α)` channel & MAP decoding bridge:**
   - `linViewBMS g target α`: exact conditional output BMS channel for `X ~ Unif(V*)` observed
     through `Y_j = X(g_j) ⊕ E_j` (`E_j ~ Bern(α)`).
   - `linViewErr`, `linViewCorr`, `linViewMapDec`: exact bit-error probability, mean signed target
     correlation `1 - 2 * P_e`, and MAP optimality (`linViewErr_mapDec_le`, `linViewCorr_mapDec_ge`).
   - `series_linViewMapErr_le` & `series_linViewMapCorr_ge`: XOR-of-MAP union bound over `r`
     series copies (`P_e^MAP(series r) ≤ r * P_e^MAP(single) ≤ (1/2) r Z`, hence
     `corr^MAP ≥ 1 - r Z`).
   - `linViewBMS_fullSubst_eq` & `linViewBMS_fullSubst_bhatt_le`: exact identification of the
     `fullSubstCols` linear view under `BSC(α)` with the recursive coset-composition BMS channel
     (identifying `L7BscChannel` pointwise with `L7Cols k`, and giving `Z_out ≤ 2^{n₁} Z^{d₀}`
     for any base code with minimum blocker size `≥ d₀`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### 1. Minor-Monotonicity of Matroid Branchwidth -/

/-- Restrict a `BinTree E` to a subset `S : Finset E` meeting its leaves, pruning subtrees
disjoint from `S` and suppressing resulting degree-2 nodes. -/
noncomputable def BinTree.restrict {E : Type*} [DecidableEq E] :
    (T : BinTree E) → (S : Finset E) → (T.leaves ∩ S).Nonempty → BinTree ↥S
  | .leaf e, S, hne =>
    have he : e ∈ S := by
      rcases hne with ⟨x, hx⟩
      rw [BinTree.leaves, Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.1 ▸ hx.2
    .leaf ⟨e, he⟩
  | .node l r, S, hne =>
    if hl : (l.leaves ∩ S).Nonempty then
      if hr : (r.leaves ∩ S).Nonempty then
        .node (l.restrict S hl) (r.restrict S hr)
      else
        l.restrict S hl
    else
      have hr : (r.leaves ∩ S).Nonempty := by
        rcases hne with ⟨x, hx⟩
        rw [BinTree.leaves, Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with hxl | hxr
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxl, hx.2⟩⟩ hl
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxr, hx.2⟩⟩
      r.restrict S hr

lemma BinTree.restrict_leaves_image {E : Type*} [DecidableEq E]
    (T : BinTree E) (S : Finset E) (hne : (T.leaves ∩ S).Nonempty) :
    (T.restrict S hne).leaves.image Subtype.val = T.leaves ∩ S := by
  induction T with
  | leaf e =>
    have he : e ∈ S := by
      rcases hne with ⟨x, hx⟩
      rw [BinTree.leaves, Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.1 ▸ hx.2
    simp [BinTree.restrict, BinTree.leaves, he]
  | node l r ihl ihr =>
    unfold BinTree.restrict
    split_ifs with hl hr
    · simp only [BinTree.leaves, Finset.image_union, ihl hl, ihr hr, Finset.union_inter_distrib_right]
    · rw [ihl hl]
      have hr0 : r.leaves ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
      simp [BinTree.leaves, Finset.union_inter_distrib_right, hr0]
    · have hr' : (r.leaves ∩ S).Nonempty := by
        rcases hne with ⟨x, hx⟩
        rw [BinTree.leaves, Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with hxl | hxr
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxl, hx.2⟩⟩ hl
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxr, hx.2⟩⟩
      rw [ihr hr']
      have hl0 : l.leaves ∩ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hl
      simp [BinTree.leaves, Finset.union_inter_distrib_right, hl0]

lemma BinTree.restrict_disjointLeaves {E : Type*} [DecidableEq E]
    (T : BinTree E) (S : Finset E) (hne : (T.leaves ∩ S).Nonempty)
    (hd : T.DisjointLeaves) : (T.restrict S hne).DisjointLeaves := by
  induction T with
  | leaf e => trivial
  | node l r ihl ihr =>
    rcases hd with ⟨hlr, hdl, hdr⟩
    unfold BinTree.restrict
    split_ifs with hl hr
    · refine ⟨?_, ihl hl hdl, ihr hr hdr⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x.1 ∈ l.leaves ∩ S := by
        rw [← BinTree.restrict_leaves_image l S hl]
        exact Finset.mem_image.mpr ⟨x, hx1, rfl⟩
      have h2 : x.1 ∈ r.leaves ∩ S := by
        rw [← BinTree.restrict_leaves_image r S hr]
        exact Finset.mem_image.mpr ⟨x, hx2, rfl⟩
      exact Finset.disjoint_left.mp hlr (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    · exact ihl hl hdl
    · have hr' : (r.leaves ∩ S).Nonempty := by
        rcases hne with ⟨x, hx⟩
        rw [BinTree.leaves, Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with hxl | hxr
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxl, hx.2⟩⟩ hl
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxr, hx.2⟩⟩
      exact ihr hr' hdr

lemma BinTree.restrict_cuts {E : Type*} [DecidableEq E]
    (T : BinTree E) (S : Finset E) (hne : (T.leaves ∩ S).Nonempty) :
    ∀ B ∈ (T.restrict S hne).cuts, ∃ A ∈ T.cuts, B.image Subtype.val = A ∩ S := by
  induction T with
  | leaf e =>
    intro B hB
    simp only [BinTree.restrict, BinTree.cuts, Finset.mem_singleton] at hB
    subst hB
    have he : e ∈ S := by
      rcases hne with ⟨x, hx⟩
      rw [BinTree.leaves, Finset.mem_inter, Finset.mem_singleton] at hx
      exact hx.1 ▸ hx.2
    exact ⟨{e}, Finset.mem_singleton_self _, by simp [he]⟩
  | node l r ihl ihr =>
    intro B hB
    unfold BinTree.restrict at hB
    split_ifs at hB with hl hr
    · simp only [BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hB
      rcases hB with rfl | rfl | hBl | hBr
      · exact ⟨l.leaves, Finset.mem_insert_self _ _, BinTree.restrict_leaves_image l S hl⟩
      · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          BinTree.restrict_leaves_image r S hr⟩
      · obtain ⟨A, hA, hEq⟩ := ihl hl B hBl
        exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)), hEq⟩
      · obtain ⟨A, hA, hEq⟩ := ihr hr B hBr
        exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)), hEq⟩
    · obtain ⟨A, hA, hEq⟩ := ihl hl B hB
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)), hEq⟩
    · have hr' : (r.leaves ∩ S).Nonempty := by
        rcases hne with ⟨x, hx⟩
        rw [BinTree.leaves, Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.1 with hxl | hxr
        · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hxl, hx.2⟩⟩ hl
        · exact ⟨x, Finset.mem_inter.mpr ⟨hxr, hx.2⟩⟩
      obtain ⟨A, hA, hEq⟩ := ihr hr' B hB
      exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)), hEq⟩

/-- Rank-quotient identity: `finrank (U.map K.mkQ) + finrank K = finrank (U ⊔ K)`. -/
lemma finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (U K : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (U.map K.mkQ) + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) ↥(U ⊔ K) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.mkQ.domRestrict U)
  have hrange : LinearMap.range (K.mkQ.domRestrict U) = U.map K.mkQ := by
    ext v; simp [Submodule.mem_map]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker (K.mkQ.domRestrict U)) =
      Module.finrank (ZMod 2) ↥(U ⊓ K) := by
    let e : LinearMap.ker (K.mkQ.domRestrict U) ≃ₗ[ZMod 2] ↥(U ⊓ K) :=
      { toFun := fun ⟨⟨x, hxU⟩, hxK⟩ =>
          ⟨x, hxU, (Submodule.Quotient.mk_eq_zero K).mp hxK⟩
        invFun := fun ⟨x, hxU, hxK⟩ =>
          ⟨⟨x, hxU⟩, (Submodule.Quotient.mk_eq_zero K).mpr hxK⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq U K
  omega

/-- Submodule connectivity equals `finrank (span A ⊓ span (univ \ A))`. -/
lemma matroidConn_eq_finrank_inf {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (cols : E → V) (A : Finset E) :
    matroidConn cols A =
      Module.finrank (ZMod 2)
        ↥(Submodule.span (ZMod 2) (cols '' (A : Set E)) ⊓
          Submodule.span (ZMod 2) (cols '' ((Finset.univ \ A : Finset E) : Set E))) := by
  have hsup : Submodule.span (ZMod 2) (cols '' (A : Set E)) ⊔
      Submodule.span (ZMod 2) (cols '' ((Finset.univ \ A : Finset E) : Set E)) =
      Submodule.span (ZMod 2) (cols '' ((Finset.univ : Finset E) : Set E)) := by
    rw [← Submodule.span_union, ← Set.image_union]
    congr 2; ext x; simp [Classical.em]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span (ZMod 2) (cols '' (A : Set E)))
    (Submodule.span (ZMod 2) (cols '' ((Finset.univ \ A : Finset E) : Set E)))
  rw [hsup] at hgrass
  unfold matroidConn matroidRank
  omega

/-- **Minor-monotonicity of matroid connectivity:**
Deleting outside `S ∪ C` and contracting `C` (disjoint from `S`) never increases connectivity
across any cut `A ⊆ E` restricted to `S`. -/
theorem matroidConn_minor_le {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (cols : E → V) {S C : Finset E} (hdisj : Disjoint S C)
    (A : Finset E) (B : Finset ↥S) (hB : B.image Subtype.val = A ∩ S) :
    let K := Submodule.span (ZMod 2) (cols '' (C : Set E))
    matroidConn (fun x : ↥S => K.mkQ (cols x.1)) B ≤ matroidConn cols A := by
  intro K
  set B₁ : Finset E := B.image Subtype.val
  set B₂ : Finset E := (Finset.univ \ B).image Subtype.val
  set C₁ : Finset E := A ∩ C
  set C₂ : Finset E := (Finset.univ \ A) ∩ C
  have hB₂_eq : B₂ = (Finset.univ \ A) ∩ S := by
    ext x; simp only [B₂, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨⟨y, hyS⟩, hyB, rfl⟩
      refine ⟨fun hyA => hyB ?_, hyS⟩
      have : y ∈ B₁ := by rw [hB]; exact Finset.mem_inter.mpr ⟨hyA, hyS⟩
      rcases Finset.mem_image.mp this with ⟨⟨z, hzS⟩, hzB, hzy⟩
      cases hzy; exact hzB
    · rintro ⟨hxA, hxS⟩
      refine ⟨⟨x, hxS⟩, fun hxB => hxA ?_, rfl⟩
      have : x ∈ B₁ := Finset.mem_image.mpr ⟨⟨x, hxS⟩, hxB, rfl⟩
      rw [hB] at this; exact (Finset.mem_inter.mp this).1
  have hB₁₂ : B₁ ∪ B₂ = S := by
    ext x; simp only [B₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, hB, hB₂_eq]
    by_cases hxA : x ∈ A <;> simp [hxA]
  have hC₁₂ : C₁ ∪ C₂ = C := by
    ext x; simp only [C₁, C₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    by_cases hxA : x ∈ A <;> simp [hxA]
  set UB₁ := Submodule.span (ZMod 2) (cols '' (B₁ : Set E))
  set UB₂ := Submodule.span (ZMod 2) (cols '' (B₂ : Set E))
  set UC₁ := Submodule.span (ZMod 2) (cols '' (C₁ : Set E))
  set UC₂ := Submodule.span (ZMod 2) (cols '' (C₂ : Set E))
  have hK_eq : K = UC₁ ⊔ UC₂ := by
    dsimp [K, UC₁, UC₂]; rw [← Submodule.span_union, ← Set.image_union, ← Finset.coe_union, hC₁₂]
  have hUS_eq : Submodule.span (ZMod 2) (cols '' (S : Set E)) = UB₁ ⊔ UB₂ := by
    dsimp [UB₁, UB₂]; rw [← Submodule.span_union, ← Set.image_union, ← Finset.coe_union, hB₁₂]
  have hrank_map : ∀ (D : Finset ↥S),
      matroidRank (fun x : ↥S => K.mkQ (cols x.1)) D + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (cols '' ((D.image Subtype.val : Finset E) : Set E)) ⊔ K) := by
    intro D
    unfold matroidRank
    have himg : (fun x : ↥S => K.mkQ (cols x.1)) '' (D : Set ↥S) =
        K.mkQ '' (cols '' ((D.image Subtype.val : Finset E) : Set E)) := by
      ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨cols x.1, ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [himg, ← Submodule.map_span]
    exact finrank_map_mkQ_add _ K
  have h1 := hrank_map B
  have h2 := hrank_map (Finset.univ \ B)
  have h3 := hrank_map Finset.univ
  have huniv_img : ((Finset.univ : Finset ↥S).image Subtype.val : Finset E) = S := by
    ext x; simp
  rw [huniv_img, hUS_eq] at h3
  -- Submodularity inequalities for contraction:
  -- (a) r(UB₁ ⊔ K) + r(UC₁) ≤ r(UB₁ ⊔ UC₁) + r(K)
  have hsub1 : Module.finrank (ZMod 2) ↥(UB₁ ⊔ K) + Module.finrank (ZMod 2) UC₁ ≤
      Module.finrank (ZMod 2) ↥(UB₁ ⊔ UC₁) + Module.finrank (ZMod 2) K := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (UB₁ ⊔ UC₁) K
    have hsup1 : (UB₁ ⊔ UC₁) ⊔ K = UB₁ ⊔ K := by
      rw [hK_eq]; exact le_antisymm
        (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_left)) le_sup_right)
        (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
    have hinf1 : UC₁ ≤ (UB₁ ⊔ UC₁) ⊓ K := le_inf le_sup_right (hK_eq ▸ le_sup_left)
    have hle := Submodule.finrank_mono hinf1
    rw [hsup1] at hg; omega
  -- (b) r(UB₂ ⊔ K) + r(UC₂) ≤ r(UB₂ ⊔ UC₂) + r(K)
  have hsub2 : Module.finrank (ZMod 2) ↥(UB₂ ⊔ K) + Module.finrank (ZMod 2) UC₂ ≤
      Module.finrank (ZMod 2) ↥(UB₂ ⊔ UC₂) + Module.finrank (ZMod 2) K := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (UB₂ ⊔ UC₂) K
    have hsup2 : (UB₂ ⊔ UC₂) ⊔ K = UB₂ ⊔ K := by
      rw [hK_eq]; exact le_antisymm
        (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) le_sup_right)
        (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
    have hinf2 : UC₂ ≤ (UB₂ ⊔ UC₂) ⊓ K := le_inf le_sup_right (hK_eq ▸ le_sup_right)
    have hle := Submodule.finrank_mono hinf2
    rw [hsup2] at hg; omega
  -- (c) r(K) ≤ r(UC₁) + r(UC₂)
  have hsub3 : Module.finrank (ZMod 2) K ≤
      Module.finrank (ZMod 2) UC₁ + Module.finrank (ZMod 2) UC₂ := by
    rw [hK_eq]
    have hg := Submodule.finrank_sup_add_finrank_inf_eq UC₁ UC₂
    omega
  -- (d) Deletion step: finrank (UB₁ ⊔ UC₁) + finrank (UB₂ ⊔ UC₂) ≤ matroidConn cols A + finrank ((UB₁ ⊔ UB₂) ⊔ K)
  have hdel : Module.finrank (ZMod 2) ↥(UB₁ ⊔ UC₁) + Module.finrank (ZMod 2) ↥(UB₂ ⊔ UC₂) ≤
      matroidConn cols A + Module.finrank (ZMod 2) ↥((UB₁ ⊔ UB₂) ⊔ K) := by
    have hsup_all : (UB₁ ⊔ UC₁) ⊔ (UB₂ ⊔ UC₂) = (UB₁ ⊔ UB₂) ⊔ K := by
      rw [hK_eq]; ac_rfl
    have hg := Submodule.finrank_sup_add_finrank_inf_eq (UB₁ ⊔ UC₁) (UB₂ ⊔ UC₂)
    rw [hsup_all] at hg
    rw [matroidConn_eq_finrank_inf]
    have hle1 : UB₁ ⊔ UC₁ ≤ Submodule.span (ZMod 2) (cols '' (A : Set E)) := by
      refine sup_le (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr ?_)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      rw [hB]; exact Finset.inter_subset_left
    have hle2 : UB₂ ⊔ UC₂ ≤ Submodule.span (ZMod 2) (cols '' ((Finset.univ \ A : Finset E) : Set E)) := by
      refine sup_le (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr ?_)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      rw [hB₂_eq]; exact Finset.inter_subset_left
    have hinf_le := Submodule.finrank_mono (inf_le_inf hle1 hle2)
    omega
  -- Combine (a)-(d) with h1, h2, h3
  have _ := hdisj
  have h1' : matroidRank (fun x : ↥S => K.mkQ (cols x.1)) B + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) ↥(UB₁ ⊔ K) := h1
  have h2' : matroidRank (fun x : ↥S => K.mkQ (cols x.1)) (Finset.univ \ B) + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) ↥(UB₂ ⊔ K) := h2
  have h3' : matroidRank (fun x : ↥S => K.mkQ (cols x.1)) Finset.univ + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) ↥((UB₁ ⊔ UB₂) ⊔ K) := h3
  change matroidRank (fun x : ↥S => K.mkQ (cols x.1)) B +
      matroidRank (fun x : ↥S => K.mkQ (cols x.1)) (Finset.univ \ B) -
      matroidRank (fun x : ↥S => K.mkQ (cols x.1)) Finset.univ ≤ matroidConn cols A
  omega

/-- **Minor-monotonicity of branchwidth:**
If `S, C ⊆ E` are disjoint with `S` nonempty and `HasBranchwidthLe cols w`, then the minor
obtained by contracting `C` and restricting to `S` also has branchwidth at most `w`. -/
theorem minor_branchwidth_le {E V : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (cols : E → V) {S C : Finset E} (hdisj : Disjoint S C) (hS : S.Nonempty)
    {w : ℕ} (hbw : HasBranchwidthLe cols w) :
    let K := Submodule.span (ZMod 2) (cols '' (C : Set E))
    HasBranchwidthLe (fun x : ↥S => K.mkQ (cols x.1)) w := by
  intro K
  obtain ⟨T, ⟨hTl, hTd⟩, hTw⟩ := hbw
  have hne : (T.leaves ∩ S).Nonempty := by rw [hTl, Finset.univ_inter]; exact hS
  refine ⟨T.restrict S hne, ⟨?_, T.restrict_disjointLeaves S hne hTd⟩, ?_⟩
  · have himg := T.restrict_leaves_image S hne
    rw [hTl, Finset.univ_inter] at himg
    ext ⟨x, hx⟩
    have hx' : x ∈ (T.restrict S hne).leaves.image Subtype.val := by rw [himg]; exact hx
    rcases Finset.mem_image.mp hx' with ⟨⟨y, hy⟩, hy_mem, hyx⟩
    simp only [Finset.mem_univ, iff_true]
    cases hyx; exact hy_mem
  · intro B hB
    obtain ⟨A, hA, hEq⟩ := T.restrict_cuts S hne B hB
    exact le_trans (Nat.add_le_add_right (matroidConn_minor_le cols hdisj A B hEq) 1) (hTw A hA)

/-- Branchwidth is invariant under matroid isomorphisms (bijections preserving all subset ranks). -/
theorem branchwidth_congr_rank {E₁ E₂ V₁ V₂ : Type*}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (cols₁ : E₁ → V₁) (cols₂ : E₂ → V₂) (e : E₁ ≃ E₂)
    (hrank : ∀ A : Finset E₁, matroidRank cols₁ A = matroidRank cols₂ (A.image e))
    {w : ℕ} (hbw₂ : HasBranchwidthLe cols₂ w) :
    HasBranchwidthLe cols₁ w := by
  obtain ⟨T, ⟨hTl, hTd⟩, hTw⟩ := hbw₂
  let T' : BinTree E₁ := T.map e.symm
  have hmap_l : ∀ S : BinTree E₂, (S.map e.symm).leaves = S.leaves.image e.symm := by
    intro S; induction S with
    | leaf _ => simp [BinTree.map, BinTree.leaves]
    | node l r ihl ihr => simp [BinTree.map, BinTree.leaves, ihl, ihr, Finset.image_union]
  have hmap_d : ∀ S : BinTree E₂, S.DisjointLeaves → (S.map e.symm).DisjointLeaves := by
    intro S; induction S with
    | leaf _ => intro _; trivial
    | node l r ihl ihr =>
      rintro ⟨hd, hdl, hdr⟩
      refine ⟨?_, ihl hdl, ihr hdr⟩
      rw [hmap_l, hmap_l, Finset.disjoint_left]; intro y h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, hb, heq⟩
      exact Finset.disjoint_left.mp hd ha (e.symm.injective heq ▸ hb)
  have hmap_c : ∀ S : BinTree E₂, ∀ A ∈ (S.map e.symm).cuts, ∃ B ∈ S.cuts, A = B.image e.symm := by
    intro S; induction S with
    | leaf x => intro A hA; simp only [BinTree.map, BinTree.cuts, Finset.mem_singleton] at hA; subst hA
                exact ⟨{x}, Finset.mem_singleton_self _, by simp⟩
    | node l r ihl ihr =>
      intro A hA; simp only [BinTree.map, BinTree.cuts, Finset.mem_insert, Finset.mem_union] at hA
      rcases hA with rfl | rfl | hAl | hAr
      · exact ⟨l.leaves, Finset.mem_insert_self _ _, hmap_l l⟩
      · exact ⟨r.leaves, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hmap_l r⟩
      · obtain ⟨B, hB, rfl⟩ := ihl A hAl
        exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hB)), rfl⟩
      · obtain ⟨B, hB, rfl⟩ := ihr A hAr
        exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hB)), rfl⟩
  refine ⟨T', ⟨by rw [hmap_l, hTl]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e x, e.symm_apply_apply x⟩, hmap_d T hTd⟩, ?_⟩
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hmap_c T A hA
  have himg_eq : (B.image e.symm).image e = B := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; simpa using hb
    · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  have hcompl_img : (Finset.univ \ B.image e.symm).image e = Finset.univ \ B := by
    ext y; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩ hBmem; exact hx ⟨e x, hBmem, e.symm_apply_apply x⟩
    · intro hy; exact ⟨e.symm y, fun ⟨b, hb, hEq⟩ => hy (e.symm.injective hEq ▸ hb), e.apply_symm_apply y⟩
  have huniv_img : (Finset.univ : Finset E₁).image e = Finset.univ := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  have hconn : matroidConn cols₁ (B.image e.symm) = matroidConn cols₂ B := by
    unfold matroidConn
    rw [hrank (B.image e.symm), hrank (Finset.univ \ B.image e.symm), hrank (Finset.univ : Finset E₁),
        himg_eq, hcompl_img, huniv_img]
  rw [hconn]; exact hTw B hB

/-! ### 2. Uniform Linear-View `BSC(α)` Channel, MAP Decoding, & Exact Composition Bridge -/

/-- Canonical `Finset` of all `ZMod 2`-linear functionals `V →ₗ[ZMod 2] ZMod 2` on a finite `V`. -/
noncomputable def dualFinset (V : Type*) [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] :
    Finset (V →ₗ[ZMod 2] ZMod 2) :=
  haveI : Finite (V →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (DFunLike.coe : (V →ₗ[ZMod 2] ZMod 2) → (V → ZMod 2)) DFunLike.coe_injective
  (Set.finite_univ (α := V →ₗ[ZMod 2] ZMod 2)).toFinset

lemma mem_dualFinset {V : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (x : V →ₗ[ZMod 2] ZMod 2) : x ∈ dualFinset V := by
  simp [dualFinset]

lemma dualFinset_card_pos {V : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V] :
    0 < (dualFinset V).card :=
  Finset.card_pos.mpr ⟨0, mem_dualFinset 0⟩

/-- Every nonzero vector `t` in a `ZMod 2`-vector space admits a linear functional `φ` with `φ t = 1`. -/
lemma exists_dual_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {t : V} (ht : t ≠ 0) : ∃ φ : V →ₗ[ZMod 2] ZMod 2, φ t = 1 := by
  let f : ZMod 2 →ₗ[ZMod 2] V := LinearMap.toSpanSingleton (ZMod 2) V t
  have hker : LinearMap.ker f = ⊥ := by
    ext a; simp only [LinearMap.mem_ker, Submodule.mem_bot, f, LinearMap.toSpanSingleton_apply]
    rcases zmod2_zero_or_one a with rfl | rfl
    · simp
    · simp [ht]
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨φ, ?_⟩
  have := LinearMap.congr_fun hφ 1
  simpa [f] using this

/-- The two half-spaces `{x ∈ V* | x t = 0}` and `{x ∈ V* | x t = 1}` have equal cardinality
equal to half of `|V*|` whenever `t ≠ 0`. -/
lemma dualFinset_half_cards {V : Type*} [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    {t : V} (ht : t ≠ 0) :
    ((dualFinset V).filter (fun x => x t = 0)).card = ((dualFinset V).filter (fun x => x t = 1)).card ∧
    2 * ((dualFinset V).filter (fun x => x t = 0)).card = (dualFinset V).card := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one ht
  have heq : ((dualFinset V).filter (fun x => x t = 0)).card =
      ((dualFinset V).filter (fun x => x t = 1)).card := by
    refine Finset.card_bij (fun x _ => x + φ) ?_ ?_ ?_
    · intro x hx
      have hx0 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨mem_dualFinset _, by simp [hx0, hφ]⟩
    · intro a _ b _ h
      have := congrArg (· + φ) h
      simpa [add_assoc, zmod2_add_self_mod] using this
    · intro y hy
      have hy1 := (Finset.mem_filter.mp hy).2
      refine ⟨y + φ, Finset.mem_filter.mpr ⟨mem_dualFinset _, by simp [hy1, hφ, CharTwo.add_self_eq_zero]⟩, ?_⟩
      simp [add_assoc, zmod2_add_self_mod]
  have hpart := Finset.card_filter_add_card_filter_not (s := dualFinset V) (fun x => x t = 0)
  have hnot : (dualFinset V).filter (fun x => ¬ x t = 0) = (dualFinset V).filter (fun x => x t = 1) := by
    ext x; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rcases zmod2_zero_or_one (x t) with h | h <;> simp [h]
  rw [hnot, ← heq] at hpart
  exact ⟨heq, by omega⟩

/-- Bit-error probability of a decoder `dec : (E → ZMod 2) → ZMod 2` on the uniform binary linear
view `(g, target)` observed through `BSC(α)^{\otimes E}`. -/
noncomputable def linViewErr {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (dec : (E → ZMod 2) → ZMod 2) : ℝ :=
  ((dualFinset V).card : ℝ)⁻¹ *
    ∑ x ∈ dualFinset V, ∑ y : E → ZMod 2,
      (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j)

/-- Mean signed target correlation `E_{X, Y}[(-1)^{X(target) + dec(Y)}]` of a decoder `dec`
on the uniform binary linear view `(g, target)` observed through `BSC(α)^{\otimes E}`. -/
noncomputable def linViewCorr {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (dec : (E → ZMod 2) → ZMod 2) : ℝ :=
  ((dualFinset V).card : ℝ)⁻¹ *
    ∑ x ∈ dualFinset V, ∑ y : E → ZMod 2,
      zmod2Sign (x target + dec y) * ∏ j : E, bscKernel α (x (g j)) (y j)

private lemma bscKernel_sum_one (α : ℝ) (a : ZMod 2) : ∑ b : ZMod 2, bscKernel α a b = 1 := by
  rw [sum_zmod2]
  rcases zmod2_zero_or_one a with rfl | rfl <;> simp [bscKernel]

private lemma bscProd_sum_one {E : Type*} [Fintype E] [DecidableEq E] (α : ℝ) (w : E → ZMod 2) :
    ∑ y : E → ZMod 2, ∏ j : E, bscKernel α (w j) (y j) = 1 := by
  rw [← Fintype.prod_sum (fun (j : E) (b : ZMod 2) => bscKernel α (w j) b)]
  exact Finset.prod_eq_one fun j _ => bscKernel_sum_one α (w j)

private lemma bscKernel_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a b : ZMod 2) :
    0 ≤ bscKernel α a b := by
  unfold bscKernel; split_ifs <;> linarith

/-- Exact correlation-error identity: `linViewCorr g target α dec = 1 - 2 * linViewErr g target α dec`. -/
theorem linViewCorr_eq_one_sub_two_err {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (dec : (E → ZMod 2) → ZMod 2) :
    linViewCorr g target α dec = 1 - 2 * linViewErr g target α dec := by
  unfold linViewCorr linViewErr
  have hsign : ∀ a b : ZMod 2, zmod2Sign (a + b) = 1 - 2 * (if b ≠ a then (1 : ℝ) else 0) := by
    intro a b
    rcases zmod2_zero_or_one a with rfl | rfl <;>
      rcases zmod2_zero_or_one b with rfl | rfl <;>
      simp [zmod2Sign, CharTwo.add_self_eq_zero] <;> norm_num
  have hcard_ne : ((dualFinset V).card : ℝ) ≠ 0 := by
    exact_mod_cast (dualFinset_card_pos (V := V)).ne'
  have hsum : ∑ x ∈ dualFinset V, ∑ y : E → ZMod 2,
      zmod2Sign (x target + dec y) * ∏ j : E, bscKernel α (x (g j)) (y j) =
      ((dualFinset V).card : ℝ) - 2 * ∑ x ∈ dualFinset V, ∑ y : E → ZMod 2,
        (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j) := by
    have h1 : ∀ x ∈ dualFinset V,
        ∑ y : E → ZMod 2, zmod2Sign (x target + dec y) * ∏ j : E, bscKernel α (x (g j)) (y j) =
        1 - 2 * ∑ y : E → ZMod 2, (if dec y ≠ x target then (1 : ℝ) else 0) *
          ∏ j : E, bscKernel α (x (g j)) (y j) := by
      intro x _
      have hterm : ∀ y : E → ZMod 2,
          zmod2Sign (x target + dec y) * ∏ j : E, bscKernel α (x (g j)) (y j) =
          (∏ j : E, bscKernel α (x (g j)) (y j)) -
            2 * ((if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j)) := by
        intro y; rw [hsign (x target) (dec y)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, bscProd_sum_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
  rw [hsum]; field_simp [hcard_ne]

/-- Conditional output BMS channel of the uniform binary linear view `(g, target)` under `BSC(α)`
(`P0(y) = P(Y = y | X(target) = 0)` and `P1(y) = P(Y = y | X(target) = 1)`). -/
noncomputable def linViewBMS {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0) :
    BMSChannel (E → ZMod 2) :=
  let S0 := (dualFinset V).filter (fun x => x target = 0)
  let S1 := (dualFinset V).filter (fun x => x target = 1)
  let φ := Classical.choose (exists_dual_eq_one ht)
  have hφ : φ target = 1 := Classical.choose_spec (exists_dual_eq_one ht)
  have hcards := dualFinset_half_cards ht
  have hS0_pos : (S0.card : ℝ) ≠ 0 := by
    have hpos : 0 < S0.card := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨mem_dualFinset 0, by simp⟩⟩
    exact_mod_cast hpos.ne'
  { P0 := fun y => (S0.card : ℝ)⁻¹ * ∑ x ∈ S0, ∏ j : E, bscKernel α (x (g j)) (y j)
    P1 := fun y => (S0.card : ℝ)⁻¹ * ∑ x ∈ S1, ∏ j : E, bscKernel α (x (g j)) (y j)
    nonneg0 := fun y => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun j _ => bscKernel_nonneg hα0 hα1 _ _)
    nonneg1 := fun y => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun j _ => bscKernel_nonneg hα0 hα1 _ _)
    sum0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [bscProd_sum_one, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hS0_pos]
    sum1 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have heq : S1.card = S0.card := hcards.1.symm
      simp_rw [bscProd_sum_one, Finset.sum_const, heq, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hS0_pos]
    inv := fun y j => y j + φ (g j)
    inv_inv := fun y => funext fun j => by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    symm := fun y => by
      congr 1
      refine Finset.sum_bij (fun x _ => x + φ) ?_ ?_ ?_ ?_
      · intro x hx
        have hx1 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨mem_dualFinset _, by
          change x target + φ target = 0; rw [hx1, hφ, CharTwo.add_self_eq_zero]⟩
      · intro a _ b _ h
        have := congrArg (· + φ) h
        simpa [add_assoc, zmod2_add_self_mod] using this
      · intro x hx
        have hx0 := (Finset.mem_filter.mp hx).2
        refine ⟨x + φ, Finset.mem_filter.mpr ⟨mem_dualFinset _, by
          change x target + φ target = 1; rw [hx0, hφ, zero_add]⟩, ?_⟩
        simp [add_assoc, zmod2_add_self_mod]
      · intro x _
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [LinearMap.add_apply, bscKernel]
        have hiff : y j + φ (g j) = x (g j) ↔ y j = x (g j) + φ (g j) := by
          constructor <;> intro h
          · rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          · rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        by_cases hc : y j + φ (g j) = x (g j)
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))] }

/-- Exact MAP decoder on the uniform binary linear view `(g, target)` under `BSC(α)`. -/
noncomputable def linViewMapDec {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0) :
    (E → ZMod 2) → ZMod 2 :=
  fun y => if (linViewBMS g target α hα0 hα1 ht).P0 y <
    (linViewBMS g target α hα0 hα1 ht).P1 y then 1 else 0

/-- Exact formula for `linViewErr` in terms of `linViewBMS`:
`linViewErr g target α dec = (1/2) * ∑ y, if dec y = 0 then P1 y else P0 y`. -/
lemma linViewErr_eq_sum_bms {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0)
    (dec : (E → ZMod 2) → ZMod 2) :
    linViewErr g target α dec =
      (1 / 2 : ℝ) * ∑ y : E → ZMod 2,
        if dec y = 0 then (linViewBMS g target α hα0 hα1 ht).P1 y
        else (linViewBMS g target α hα0 hα1 ht).P0 y := by
  have hcards := dualFinset_half_cards ht
  set S0 := (dualFinset V).filter (fun x => x target = 0)
  set S1 := (dualFinset V).filter (fun x => x target = 1)
  have hS0_ne : (S0.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨mem_dualFinset 0, by simp⟩⟩).ne'
  have hcard_eq : ((dualFinset V).card : ℝ) = 2 * (S0.card : ℝ) := by exact_mod_cast hcards.2.symm
  unfold linViewErr
  rw [hcard_eq, mul_inv, mul_assoc, ← one_div, Finset.sum_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := dualFinset V) (fun x => x target = 0)
    (f := fun x => (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j))
  have hnot : (dualFinset V).filter (fun x => ¬ x target = 0) = S1 := by
    ext x; simp only [S1, Finset.mem_filter, and_congr_right_iff]; intro _
    rcases zmod2_zero_or_one (x target) with h | h <;> simp [h]
  rw [← hsplit, hnot]
  rcases zmod2_zero_or_one (dec y) with h0 | h1
  · have hA : ∑ x ∈ S0, (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [h0, (Finset.mem_filter.mp hx).2]
    have hB : ∑ x ∈ S1, (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j) =
        ∑ x ∈ S1, ∏ j : E, bscKernel α (x (g j)) (y j) :=
      Finset.sum_congr rfl fun x hx => by simp [h0, (Finset.mem_filter.mp hx).2]
    rw [hA, hB, zero_add, h0]; simp [linViewBMS, S0, S1]
  · have hA : ∑ x ∈ S0, (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j) =
        ∑ x ∈ S0, ∏ j : E, bscKernel α (x (g j)) (y j) :=
      Finset.sum_congr rfl fun x hx => by simp [h1, (Finset.mem_filter.mp hx).2]
    have hB : ∑ x ∈ S1, (if dec y ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (y j) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [h1, (Finset.mem_filter.mp hx).2]
    rw [hA, hB, add_zero, h1]; simp [linViewBMS, S0, S1]

/-- Exact MAP decoder attains `(linViewBMS g target α ...).mapErr`. -/
theorem linViewErr_mapDec_eq {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0) :
    linViewErr g target α (linViewMapDec g target α hα0 hα1 ht) =
      (linViewBMS g target α hα0 hα1 ht).mapErr := by
  rw [linViewErr_eq_sum_bms g target α hα0 hα1 ht]
  unfold BMSChannel.mapErr linViewMapDec
  congr 1; refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hlt : (linViewBMS g target α hα0 hα1 ht).P0 y < (linViewBMS g target α hα0 hα1 ht).P1 y
  · simp [hlt, min_eq_left hlt.le]
  · simp [hlt, min_eq_right (not_lt.mp hlt)]

/-- **MAP optimality:** exact MAP decoding minimizes bit-error probability over all decoders. -/
theorem linViewErr_mapDec_le {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0)
    (dec : (E → ZMod 2) → ZMod 2) :
    linViewErr g target α (linViewMapDec g target α hα0 hα1 ht) ≤ linViewErr g target α dec := by
  rw [linViewErr_mapDec_eq, linViewErr_eq_sum_bms g target α hα0 hα1 ht]
  unfold BMSChannel.mapErr
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- **MAP correlation optimality:** exact MAP decoding achieves mean signed target correlation
at least `1 - 2 * P_e(dec)` for every decoder `dec`. -/
theorem linViewCorr_mapDec_ge {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V]
    [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0)
    (dec : (E → ZMod 2) → ZMod 2) :
    1 - 2 * linViewErr g target α dec ≤
      linViewCorr g target α (linViewMapDec g target α hα0 hα1 ht) := by
  rw [linViewCorr_eq_one_sub_two_err]
  linarith [linViewErr_mapDec_le g target α hα0 hα1 ht dec]

/-- **XOR-of-MAP bit-error bound on `r`-fold series connection `seriesCols r g`:**
Decoding each of the `r` independent series copies with `linViewMapDec` and outputting their XOR
achieves bit-error probability at most `r * (linViewBMS g target α ...).mapErr`.
Consequently, exact MAP decoding on `seriesCols r g` achieves:
1. `P_e^MAP ≤ r * P_e^MAP(single) ≤ (1/2) * r * Z(single)`, and
2. `corr^MAP ≥ 1 - 2 * r * P_e^MAP(single) ≥ 1 - r * Z(single)`. -/
theorem series_linViewMapErr_le {r : ℕ} (hr : 1 ≤ r) {E V : Type*}
    [Fintype E] [DecidableEq E] [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0) :
    let ht_ser : (fun _ : Fin r => target) ≠ 0 := fun h =>
      ht (congrFun h ⟨0, by omega⟩)
    linViewErr (seriesCols r g) (fun _ => target) α
        (linViewMapDec (seriesCols r g) (fun _ => target) α hα0 hα1 ht_ser) ≤
      (r : ℝ) * (linViewBMS g target α hα0 hα1 ht).mapErr := by
  intro ht_ser
  let dec₁ := linViewMapDec g target α hα0 hα1 ht
  let decXOR : (Fin r × E → ZMod 2) → ZMod 2 := fun y => ∑ i : Fin r, dec₁ (fun j => y (i, j))
  refine le_trans (linViewErr_mapDec_le (seriesCols r g) (fun _ => target) α hα0 hα1 ht_ser decXOR) ?_
  -- Bijection between (Fin r → V) →ₗ[ZMod 2] ZMod 2 and Fin r → (V →ₗ[ZMod 2] ZMod 2)
  let eDual : ((Fin r → V) →ₗ[ZMod 2] ZMod 2) ≃ (Fin r → (V →ₗ[ZMod 2] ZMod 2)) :=
    { toFun := fun ψ i =>
        { toFun := fun v => ψ (Pi.single i v)
          map_add' := fun u v => by rw [Pi.single_add, map_add]
          map_smul' := fun c v => by rw [Pi.single_smul, map_smul]; try rfl }
      invFun := fun f =>
        { toFun := fun v => ∑ i : Fin r, f i (v i)
          map_add' := fun u v => by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by simp [map_smul, Finset.mul_sum] }
      left_inv := fun ψ => by
        apply LinearMap.ext; intro v; change ∑ i : Fin r, ψ (Pi.single i (v i)) = ψ v
        rw [← map_sum]
        congr 1; funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact absurd (Finset.mem_univ j) h
      right_inv := fun f => by
        funext i; ext v; change ∑ k : Fin r, f k ((Pi.single (M := fun _ => V) i v) k) = f i v
        rw [Finset.sum_eq_single i]
        · simp [Pi.single_eq_same]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro h; exact absurd (Finset.mem_univ i) h }
  let eOut : (Fin r → (E → ZMod 2)) ≃ (Fin r × E → ZMod 2) :=
    { toFun := fun y p => y p.1 p.2
      invFun := fun y i j => y (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let D := dualFinset V
  let Dr : Finset (Fin r → (V →ₗ[ZMod 2] ZMod 2)) := Fintype.piFinset (fun _ : Fin r => D)
  have hDr_card : Dr.card = D.card ^ r := by simp [Dr]
  have heDual_card : (dualFinset (Fin r → V)).card = D.card ^ r := by
    rw [← hDr_card]
    refine Finset.card_bij (fun ψ _ => eDual ψ)
      (fun ψ _ => Fintype.mem_piFinset.mpr fun _ => mem_dualFinset _)
      (fun _ _ _ _ h => eDual.injective h)
      (fun f _ => ⟨eDual.symm f, mem_dualFinset _, eDual.apply_symm_apply f⟩)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast dualFinset_card_pos (V := V)
  -- Rewrite linViewErr in coordinates (f : Fin r → V*, y : Fin r → (E → ZMod 2))
  unfold linViewErr
  rw [heDual_card, Nat.cast_pow]
  have hsum_eq : ∑ ψ ∈ dualFinset (Fin r → V), ∑ y : Fin r × E → ZMod 2,
      (if decXOR y ≠ ψ (fun _ => target) then (1 : ℝ) else 0) *
        ∏ p : Fin r × E, bscKernel α (ψ (seriesCols r g p)) (y p) =
      ∑ f ∈ Dr, ∑ y : Fin r → (E → ZMod 2),
        (if (∑ i : Fin r, dec₁ (y i)) ≠ ∑ i : Fin r, f i target then (1 : ℝ) else 0) *
          ∏ i : Fin r, ∏ j : E, bscKernel α (f i (g j)) (y i j) := by
    refine Finset.sum_bij (fun ψ _ => eDual ψ)
      (fun ψ _ => Fintype.mem_piFinset.mpr fun _ => mem_dualFinset _)
      (fun _ _ _ _ h => eDual.injective h)
      (fun f _ => ⟨eDual.symm f, mem_dualFinset _, eDual.apply_symm_apply f⟩) ?_
    intro ψ _
    rw [← Equiv.sum_comp eOut]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hψt : ψ (fun _ : Fin r => target) = ∑ i : Fin r, eDual ψ i target := by
      have := congrArg (fun h : (Fin r → V) →ₗ[ZMod 2] ZMod 2 => h (fun _ => target)) (eDual.left_inv ψ)
      exact this.symm
    have hprod : ∏ p : Fin r × E, bscKernel α (ψ (seriesCols r g p)) (eOut y p) =
        ∏ i : Fin r, ∏ j : E, bscKernel α (eDual ψ i (g j)) (y i j) := by
      rw [Fintype.prod_prod_type]
      try rfl
    rw [hψt, hprod]; try rfl
  rw [hsum_eq]
  -- Union bound: if ∑_i dec₁(y i) ≠ ∑_i f i target then ∃ i, dec₁(y i) ≠ f i target
  have hunion : ∀ (f : Fin r → (V →ₗ[ZMod 2] ZMod 2)) (y : Fin r → (E → ZMod 2)),
      (if (∑ i : Fin r, dec₁ (y i)) ≠ ∑ i : Fin r, f i target then (1 : ℝ) else 0) ≤
        ∑ i : Fin r, if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0 := by
    intro f y
    split_ifs with hne
    · have hex : ∃ i : Fin r, dec₁ (y i) ≠ f i target := by
        by_contra hall; push Not at hall
        exact hne (Finset.sum_congr rfl fun i _ => hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      calc (1 : ℝ) = if dec₁ (y i₀) ≠ f i₀ target then 1 else 0 := by simp [hi₀]
        _ ≤ ∑ i : Fin r, if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun i : Fin r => if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hbound : ∑ f ∈ Dr, ∑ y : Fin r → (E → ZMod 2),
      (if (∑ i : Fin r, dec₁ (y i)) ≠ ∑ i : Fin r, f i target then (1 : ℝ) else 0) *
        ∏ i : Fin r, ∏ j : E, bscKernel α (f i (g j)) (y i j) ≤
      ∑ i : Fin r, ∑ f ∈ Dr, ∑ y : Fin r → (E → ZMod 2),
        (if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
          ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) := by
    calc _ ≤ ∑ f ∈ Dr, ∑ y : Fin r → (E → ZMod 2),
            (∑ i : Fin r, if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
              ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hunion f y)
              (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => bscKernel_nonneg hα0 hα1 _ _)
      _ = ∑ f ∈ Dr, ∑ i : Fin r, ∑ y : Fin r → (E → ZMod 2),
            (if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
              ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) :=
          Finset.sum_congr rfl fun f _ => by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  -- Factor each coordinate i : Fin r
  have hcoord : ∀ i : Fin r,
      ∑ f ∈ Dr, ∑ y : Fin r → (E → ZMod 2),
        (if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
          ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) =
      (D.card : ℝ) ^ r * (linViewBMS g target α hα0 hα1 ht).mapErr := by
    intro i
    have hinner : ∀ f ∈ Dr,
        ∑ y : Fin r → (E → ZMod 2),
          (if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
            ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) =
        ∑ yi : E → ZMod 2,
          (if dec₁ yi ≠ f i target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (f i (g j)) (yi j) := by
      intro f _
      have h1 : ∀ y : Fin r → (E → ZMod 2),
          (if dec₁ (y i) ≠ f i target then (1 : ℝ) else 0) *
            ∏ k : Fin r, ∏ j : E, bscKernel α (f k (g j)) (y k j) =
          ∏ k : Fin r, (if k = i then (if dec₁ (y k) ≠ f k target then (1 : ℝ) else 0) else 1) *
            ∏ j : E, bscKernel α (f k (g j)) (y k j) := fun y => by
        symm
        rw [Finset.prod_mul_distrib, Finset.prod_eq_single i (fun k _ hki => by simp [hki])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (k : Fin r) (yk : E → ZMod 2) =>
        (if k = i then (if dec₁ yk ≠ f k target then (1 : ℝ) else 0) else 1) *
          ∏ j : E, bscKernel α (f k (g j)) (yk j))]
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [hki, bscProd_sum_one]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl hinner]
    have houter : ∑ f ∈ Dr, ∑ yi : E → ZMod 2,
        (if dec₁ yi ≠ f i target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (f i (g j)) (yi j) =
        ∏ k : Fin r, ∑ x ∈ D,
          if k = i then ∑ yi : E → ZMod 2,
            (if dec₁ yi ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (yi j)
          else 1 := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [houter, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∏ k ∈ Finset.univ.erase i, ∑ _x ∈ D, (if k = i then
        ∑ yi : E → ZMod 2, (if dec₁ yi ≠ _x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (_x (g j)) (yi j)
        else 1) = (D.card : ℝ) ^ (r - 1) := by
      have hterm : ∀ k ∈ Finset.univ.erase i,
          ∑ _x ∈ D, (if k = i then
            ∑ yi : E → ZMod 2, (if dec₁ yi ≠ _x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (_x (g j)) (yi j)
            else 1) = (D.card : ℝ) := fun k hk => by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      have hcard_erase : (Finset.univ.erase i : Finset (Fin r)).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [hcard_erase]
    rw [hrest]
    simp only [↓reduceIte]
    have hmap := linViewErr_mapDec_eq g target α hα0 hα1 ht
    unfold linViewErr at hmap
    have hsum1 : ∑ x ∈ D, ∑ yi : E → ZMod 2,
        (if dec₁ yi ≠ x target then (1 : ℝ) else 0) * ∏ j : E, bscKernel α (x (g j)) (yi j) =
        (D.card : ℝ) * (linViewBMS g target α hα0 hα1 ht).mapErr := by
      have := congrArg ((D.card : ℝ) * ·) hmap
      simpa [D, dec₁, ← mul_assoc, mul_inv_cancel₀ hD_pos.ne'] using this
    rw [hsum1]
    calc ((D.card : ℝ) * (linViewBMS g target α hα0 hα1 ht).mapErr) * (D.card : ℝ) ^ (r - 1)
        = ((D.card : ℝ) * (D.card : ℝ) ^ (r - 1)) * (linViewBMS g target α hα0 hα1 ht).mapErr := by ring
      _ = (D.card : ℝ) ^ r * (linViewBMS g target α hα0 hα1 ht).mapErr := by
          rw [← pow_succ', Nat.sub_add_cancel hr]
  calc ((D.card : ℝ) ^ r)⁻¹ * _
      ≤ ((D.card : ℝ) ^ r)⁻¹ * ∑ i : Fin r, ((D.card : ℝ) ^ r * (linViewBMS g target α hα0 hα1 ht).mapErr) := by
        refine mul_le_mul_of_nonneg_left (le_trans hbound (le_of_eq (Finset.sum_congr rfl fun i _ => hcoord i))) (by positivity)
    _ = (r : ℝ) * (linViewBMS g target α hα0 hα1 ht).mapErr := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [(pow_pos hD_pos r).ne']

/-- **Exact MAP mean signed target correlation lower bound on `r`-fold series connection:**
`1 - r * (linViewBMS g target α ...).bhatt ≤ linViewCorr (seriesCols r g) (fun _ => target) α (linViewMapDec ...)`. -/
theorem series_linViewMapCorr_ge {r : ℕ} (hr : 1 ≤ r) {E V : Type*}
    [Fintype E] [DecidableEq E] [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (g : E → V) (target : V) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht : target ≠ 0) :
    let ht_ser : (fun _ : Fin r => target) ≠ 0 := fun h =>
      ht (congrFun h ⟨0, by omega⟩)
    1 - (r : ℝ) * (linViewBMS g target α hα0 hα1 ht).bhatt ≤
      linViewCorr (seriesCols r g) (fun _ => target) α
        (linViewMapDec (seriesCols r g) (fun _ => target) α hα0 hα1 ht_ser) := by
  intro ht_ser
  rw [linViewCorr_eq_one_sub_two_err]
  have h1 := series_linViewMapErr_le hr g target α hα0 hα1 ht
  have h2 := (linViewBMS g target α hα0 hα1 ht).mapErr_le_half_bhatt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- **Exact `fullSubstCols` BMS identification:**
For any `(g₁ : E₁ → V₁, t₁ : V₁)` (`t₁ ≠ 0`) and `(g₂ : E₂ → V₂, t₂ : V₂)` (`t₂ ≠ 0`, `φ t₂ = 1`),
the conditional output laws `(P0, P1)` of `linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α`
equal the exact coset-averaged product of `linViewBMS g₂ t₂ α` over the linear dual half-spaces
`{ψ₁ ∈ V₁* | ψ₁ t₁ = b}`! -/
theorem linViewBMS_fullSubst_eq {E₁ E₂ V₁ V₂ : Type*}
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype V₁] [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [Fintype V₂] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : E₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (y : E₁ × E₂ → ZMod 2) :
    let ht₁₂ : ((t₁, (0 : E₁ → V₂)) : V₁ × (E₁ → V₂)) ≠ 0 := fun h => ht₁ (Prod.mk.inj h).1
    let W₂ := linViewBMS g₂ t₂ α hα0 hα1 ht₂
    let S₁0 := (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = 0)
    let S₁1 := (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = 1)
    (linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α hα0 hα1 ht₁₂).P0 y =
      (S₁0.card : ℝ)⁻¹ * ∑ ψ₁ ∈ S₁0, ∏ a : E₁,
        (if ψ₁ (g₁ a) = 0 then W₂.P0 (fun j => y (a, j)) else W₂.P1 (fun j => y (a, j))) ∧
    (linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α hα0 hα1 ht₁₂).P1 y =
      (S₁0.card : ℝ)⁻¹ * ∑ ψ₁ ∈ S₁1, ∏ a : E₁,
        (if ψ₁ (g₁ a) = 0 then W₂.P0 (fun j => y (a, j)) else W₂.P1 (fun j => y (a, j))) := by
  intro ht₁₂ W₂ S₁0 S₁1
  -- Decompose (V₁ × (E₁ → V₂))* ≃ V₁* × (E₁ → V₂*)
  let eDual : ((V₁ × (E₁ → V₂)) →ₗ[ZMod 2] ZMod 2) ≃
      ((V₁ →ₗ[ZMod 2] ZMod 2) × (E₁ → (V₂ →ₗ[ZMod 2] ZMod 2))) :=
    { toFun := fun ψ =>
        ({ toFun := fun v₁ => ψ (v₁, 0)
           map_add' := fun u v => by
             have h : (u + v, (0 : E₁ → V₂)) = (u, 0) + (v, 0) := by simp
             rw [h, map_add]
           map_smul' := fun c v => by
             have h : (c • v, (0 : E₁ → V₂)) = c • (v, (0 : E₁ → V₂)) := by simp
             rw [h, map_smul]; rfl },
         fun a =>
          { toFun := fun v₂ => ψ (0, Pi.single a v₂)
            map_add' := fun u v => by
              have h : ((0 : V₁), Pi.single (M := fun _ => V₂) a (u + v)) =
                  (0, Pi.single (M := fun _ => V₂) a u) + (0, Pi.single (M := fun _ => V₂) a v) := by
                simp [Pi.single_add]
              rw [h, map_add]
            map_smul' := fun c v => by
              have h : ((0 : V₁), Pi.single (M := fun _ => V₂) a (c • v)) =
                  c • ((0 : V₁), Pi.single (M := fun _ => V₂) a v) := by
                simp [Pi.single_smul]
              rw [h, map_smul]; rfl })
      invFun := fun ⟨ψ₁, ψ₂⟩ =>
        { toFun := fun ⟨v₁, f⟩ => ψ₁ v₁ + ∑ a : E₁, ψ₂ a (f a)
          map_add' := fun ⟨u₁, f⟩ ⟨v₁, h⟩ => by simp [map_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c ⟨v₁, f⟩ => by simp [map_smul, mul_add, Finset.mul_sum] }
      left_inv := fun ψ => by
        apply LinearMap.ext; rintro ⟨v₁, f⟩
        change ψ (v₁, 0) + ∑ a : E₁, ψ (0, Pi.single a (f a)) = ψ (v₁, f)
        rw [← map_sum, ← map_add]
        congr 1; apply Prod.ext
        · simp [Prod.fst_sum]
        · simp only [Prod.snd_add, zero_add, Prod.snd_sum]
          funext b; rw [Finset.sum_apply, Finset.sum_eq_single b]
          · simp [Pi.single_eq_same]
          · intro a _ hab; simp [Pi.single_eq_of_ne (Ne.symm hab)]
          · intro h; exact absurd (Finset.mem_univ b) h
      right_inv := fun ⟨ψ₁, ψ₂⟩ => by
        apply Prod.ext
        · ext v₁; simp
        · funext a; ext v₂
          change ψ₁ 0 + ∑ b : E₁, ψ₂ b ((Pi.single (M := fun _ => V₂) a v₂) b) = ψ₂ a v₂
          rw [map_zero, zero_add, Finset.sum_eq_single a]
          · simp [Pi.single_eq_same]
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro h; exact absurd (Finset.mem_univ a) h }
  -- Key 2-to-1 fiber identity on V₂*: for fixed b : ZMod 2,
  -- (|V₂*|)⁻¹ * ∑ ψ₂ ∈ V₂*, F(ψ₂ + (b + ψ₂ t₂) • φ) = (|S₂0|)⁻¹ * ∑ θ ∈ S₂b, F(θ)
  set D₂ := dualFinset V₂
  set S₂0 := D₂.filter (fun θ => θ t₂ = 0)
  set S₂1 := D₂.filter (fun θ => θ t₂ = 1)
  have hcards₂ := dualFinset_half_cards ht₂
  have hS₂0_pos : (0 : ℝ) < (S₂0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨mem_dualFinset 0, by simp⟩⟩
  have hfiber : ∀ (b : ZMod 2) (F : (V₂ →ₗ[ZMod 2] ZMod 2) → ℝ),
      ∑ ψ₂ ∈ D₂, F (ψ₂ + (b + ψ₂ t₂) • φ) =
        2 * ∑ θ ∈ D₂.filter (fun θ => θ t₂ = b), F θ := by
    intro b F
    -- Partition D₂ by ψ₂ t₂ = b vs ψ₂ t₂ = b + 1; on the first, shift = 0; on the second, shift = φ (bijection onto S₂b)!
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := D₂) (fun ψ₂ => ψ₂ t₂ = b)
      (f := fun ψ₂ => F (ψ₂ + (b + ψ₂ t₂) • φ))
    rw [← hsplit]
    have hpart1 : ∑ ψ₂ ∈ D₂.filter (fun ψ₂ => ψ₂ t₂ = b), F (ψ₂ + (b + ψ₂ t₂) • φ) =
        ∑ θ ∈ D₂.filter (fun θ => θ t₂ = b), F θ := by
      refine Finset.sum_congr rfl fun ψ₂ hψ₂ => ?_
      have hb := (Finset.mem_filter.mp hψ₂).2
      rw [hb, CharTwo.add_self_eq_zero, zero_smul, add_zero]
    have hpart2 : ∑ ψ₂ ∈ D₂.filter (fun ψ₂ => ¬ ψ₂ t₂ = b), F (ψ₂ + (b + ψ₂ t₂) • φ) =
        ∑ θ ∈ D₂.filter (fun θ => θ t₂ = b), F θ := by
      refine Finset.sum_bij (fun ψ₂ _ => ψ₂ + φ) ?_ ?_ ?_ ?_
      · intro ψ₂ hψ₂
        have hne := (Finset.mem_filter.mp hψ₂).2
        refine Finset.mem_filter.mpr ⟨mem_dualFinset _, ?_⟩
        simp only [LinearMap.add_apply, hφ]
        rcases zmod2_zero_or_one b with rfl | rfl <;>
          rcases zmod2_zero_or_one (ψ₂ t₂) with h | h <;> simp [h, CharTwo.add_self_eq_zero] at hne ⊢
      · intro u _ v _ h
        have := congrArg (· + φ) h
        simpa [add_assoc, zmod2_add_self_mod] using this
      · intro θ hθ
        have hθb := (Finset.mem_filter.mp hθ).2
        refine ⟨θ + φ, Finset.mem_filter.mpr ⟨mem_dualFinset _, ?_⟩, ?_⟩
        · simp only [LinearMap.add_apply, hφ, hθb]
          rcases zmod2_zero_or_one b with rfl | rfl <;> decide
        · simp [add_assoc, zmod2_add_self_mod]
      · intro ψ₂ hψ₂
        have hne := (Finset.mem_filter.mp hψ₂).2
        have h1 : b + ψ₂ t₂ = 1 := by
          rcases zmod2_zero_or_one b with rfl | rfl <;>
            rcases zmod2_zero_or_one (ψ₂ t₂) with h | h <;> simp [h, CharTwo.add_self_eq_zero] at hne ⊢
        rw [h1, one_smul]
    rw [hpart1, hpart2]; ring
  -- Evaluate the target functional and column values under eDual
  have heval_target : ∀ ψ : (V₁ × (E₁ → V₂)) →ₗ[ZMod 2] ZMod 2,
      ψ (t₁, 0) = (eDual ψ).1 t₁ := fun _ => rfl
  have heval_col : ∀ (ψ : (V₁ × (E₁ → V₂)) →ₗ[ZMod 2] ZMod 2) (a : E₁) (j : E₂),
      ψ (fullSubstCols g₁ g₂ t₂ φ (a, j)) =
        ((eDual ψ).2 a + ((eDual ψ).1 (g₁ a) + (eDual ψ).2 a t₂) • φ) (g₂ j) := by
    intro ψ a j
    have hψ := congrArg (fun h : (V₁ × (E₁ → V₂)) →ₗ[ZMod 2] ZMod 2 => h (fullSubstCols g₁ g₂ t₂ φ (a, j)))
      (eDual.left_inv ψ)
    rw [← hψ]
    change (eDual ψ).1 (φ (g₂ j) • g₁ a) +
        ∑ b : E₁, (eDual ψ).2 b ((Pi.single (M := fun _ => V₂) a (g₂ j + φ (g₂ j) • t₂)) b) =
      (eDual ψ).2 a (g₂ j) + ((eDual ψ).1 (g₁ a) + (eDual ψ).2 a t₂) * φ (g₂ j)
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, map_add, map_smul, smul_eq_mul]; ring
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  -- Common proof for both b = 0 and b = 1
  have hmain : ∀ b : ZMod 2,
      (((dualFinset (V₁ × (E₁ → V₂))).filter (fun ψ => ψ (t₁, 0) = 0)).card : ℝ)⁻¹ *
        ∑ ψ ∈ (dualFinset (V₁ × (E₁ → V₂))).filter (fun ψ => ψ (t₁, 0) = b),
          ∏ p : E₁ × E₂, bscKernel α (ψ (fullSubstCols g₁ g₂ t₂ φ p)) (y p) =
      (S₁0.card : ℝ)⁻¹ * ∑ ψ₁ ∈ (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = b), ∏ a : E₁,
        (if ψ₁ (g₁ a) = 0 then W₂.P0 (fun j => y (a, j)) else W₂.P1 (fun j => y (a, j))) := by
    intro b
    let D₂E : Finset (E₁ → (V₂ →ₗ[ZMod 2] ZMod 2)) := Fintype.piFinset (fun _ : E₁ => D₂)
    have hD₂E_card : D₂E.card = D₂.card ^ Fintype.card E₁ := by simp [D₂E]
    have hcard_S0 : ((dualFinset (V₁ × (E₁ → V₂))).filter (fun ψ => ψ (t₁, 0) = 0)).card =
        S₁0.card * D₂.card ^ Fintype.card E₁ := by
      rw [← hD₂E_card, ← Finset.card_product]
      refine Finset.card_bij (fun ψ _ => eDual ψ)
        (fun ψ hψ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_dualFinset _, (Finset.mem_filter.mp hψ).2⟩,
          Fintype.mem_piFinset.mpr fun _ => mem_dualFinset _⟩)
        (fun _ _ _ _ h => eDual.injective h)
        (fun ⟨ψ₁, ψ₂⟩ hp => ⟨eDual.symm (ψ₁, ψ₂),
          Finset.mem_filter.mpr ⟨mem_dualFinset _, by
            have := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simpa [heval_target] using this⟩,
          eDual.apply_symm_apply _⟩)
    rw [hcard_S0, Nat.cast_mul, Nat.cast_pow, mul_inv, mul_assoc]
    congr 1
    -- Re-index the sum via eDual onto S₁b ×ˢ D₂E
    have hsum_bij : ∑ ψ ∈ (dualFinset (V₁ × (E₁ → V₂))).filter (fun ψ => ψ (t₁, 0) = b),
        ∏ p : E₁ × E₂, bscKernel α (ψ (fullSubstCols g₁ g₂ t₂ φ p)) (y p) =
        ∑ ψ₁ ∈ (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = b), ∑ ψ₂ ∈ D₂E,
          ∏ a : E₁, ∏ j : E₂,
            bscKernel α ((ψ₂ a + (ψ₁ (g₁ a) + ψ₂ a t₂) • φ) (g₂ j)) (y (a, j)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun ψ _ => eDual ψ)
        (fun ψ hψ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨mem_dualFinset _, (Finset.mem_filter.mp hψ).2⟩,
          Fintype.mem_piFinset.mpr fun _ => mem_dualFinset _⟩)
        (fun _ _ _ _ h => eDual.injective h)
        (fun ⟨ψ₁, ψ₂⟩ hp => ⟨eDual.symm (ψ₁, ψ₂),
          Finset.mem_filter.mpr ⟨mem_dualFinset _, by
            have := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            simpa [heval_target] using this⟩,
          eDual.apply_symm_apply _⟩) ?_
      intro ψ _
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun j _ => ?_
      rw [heval_col]
    rw [hsum_bij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    -- Factor inner sum over D₂E as a product over a : E₁, then apply hfiber!
    have hprod_sum : ∑ ψ₂ ∈ D₂E, ∏ a : E₁, ∏ j : E₂,
        bscKernel α ((ψ₂ a + (ψ₁ (g₁ a) + ψ₂ a t₂) • φ) (g₂ j)) (y (a, j)) =
        ∏ a : E₁, ∑ ψ₂a ∈ D₂, ∏ j : E₂,
          bscKernel α ((ψ₂a + (ψ₁ (g₁ a) + ψ₂a t₂) • φ) (g₂ j)) (y (a, j)) := by
      rw [Finset.prod_univ_sum]
    rw [hprod_sum]
    have hD₂_eq : (D₂.card : ℝ) = 2 * (S₂0.card : ℝ) := by exact_mod_cast hcards₂.2.symm
    have hD₂_pos : (0 : ℝ) < (D₂.card : ℝ) := by exact_mod_cast dualFinset_card_pos (V := V₂)
    have hinv_prod : ((D₂.card : ℝ) ^ Fintype.card E₁)⁻¹ = ∏ _a : E₁, (D₂.card : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, inv_pow]
    rw [hinv_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hfiber (ψ₁ (g₁ a)) (fun θ => ∏ j : E₂, bscKernel α (θ (g₂ j)) (y (a, j)))]
    rw [hD₂_eq]
    rcases zmod2_zero_or_one (ψ₁ (g₁ a)) with h0 | h1
    · rw [h0, if_pos rfl]
      change (2 * (S₂0.card : ℝ))⁻¹ * (2 * ∑ θ ∈ S₂0, ∏ j : E₂, bscKernel α (θ (g₂ j)) (y (a, j))) =
        (S₂0.card : ℝ)⁻¹ * ∑ θ ∈ S₂0, ∏ j : E₂, bscKernel α (θ (g₂ j)) (y (a, j))
      field_simp [hS₂0_pos.ne']
    · rw [h1, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
      change (2 * (S₂0.card : ℝ))⁻¹ * (2 * ∑ θ ∈ S₂1, ∏ j : E₂, bscKernel α (θ (g₂ j)) (y (a, j))) =
        (S₂0.card : ℝ)⁻¹ * ∑ θ ∈ S₂1, ∏ j : E₂, bscKernel α (θ (g₂ j)) (y (a, j))
      field_simp [hS₂0_pos.ne']
  exact ⟨hmain 0, hmain 1⟩

set_option maxHeartbeats 600000 in
/-- **General Bhattacharyya step for `fullSubstCols`:**
For any base code `(g₁ : Fin n₁ → V₁, t₁ : V₁)` whose every blocker has size `≥ d₀` (`t₁ ≠ 0`),
and any inner system `(g₂ : E₂ → V₂, t₂ : V₂)` (`t₂ ≠ 0`, `φ t₂ = 1`):
`(linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α ...).bhatt ≤ 2^{n₁} * (linViewBMS g₂ t₂ α ...).bhatt ^ d₀`. -/
theorem linViewBMS_fullSubst_bhatt_le {n₁ d₀ M : ℕ} {E₂ V₁ V₂ : Type*}
    [Fintype E₂] [DecidableEq E₂]
    [Fintype V₁] [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [Fintype V₂] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (g₁ : Fin n₁ → V₁) (t₁ : V₁) (g₂ : E₂ → V₂) (t₂ : V₂)
    (φ : V₂ →ₗ[ZMod 2] ZMod 2) (hφ : φ t₂ = 1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (hblk : ∀ B : Finset (Fin n₁),
      (¬ ∃ R ⊆ Finset.univ \ B, ∑ a ∈ R, g₁ a = t₁) → d₀ ≤ B.card)
    (hM : 2 ^ n₁ ≤ M ∨ (dualFinset V₁).card ≤ 2 * M) :
    let ht₁₂ : ((t₁, (0 : Fin n₁ → V₂)) : V₁ × (Fin n₁ → V₂)) ≠ 0 := fun h => ht₁ (Prod.mk.inj h).1
    (linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α hα0 hα1 ht₁₂).bhatt ≤
      (M : ℝ) * (linViewBMS g₂ t₂ α hα0 hα1 ht₂).bhatt ^ d₀ := by
  intro ht₁₂
  set W₂ := linViewBMS g₂ t₂ α hα0 hα1 ht₂
  set S₁0 := (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = 0)
  set S₁1 := (dualFinset V₁).filter (fun ψ₁ => ψ₁ t₁ = 1)
  -- Linear evaluation map eval : V₁* →ₗ (Fin n₁ → ZMod 2)
  let eval : (V₁ →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (Fin n₁ → ZMod 2) :=
    { toFun := fun ψ a => ψ (g₁ a)
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  -- Subspace K0 = {ψ | ψ t₁ = 0} ≤ V₁*, image W₀ = K0.map eval ≤ (Fin n₁ → ZMod 2)
  let K0 : Submodule (ZMod 2) (V₁ →ₗ[ZMod 2] ZMod 2) :=
    { carrier := {ψ | ψ t₁ = 0}
      zero_mem' := rfl
      add_mem' := fun hx hy => by simp only [Set.mem_setOf_eq, LinearMap.add_apply]; rw [hx, hy, add_zero]
      smul_mem' := fun c _ hx => by simp only [Set.mem_setOf_eq, LinearMap.smul_apply, smul_eq_mul]; rw [hx, mul_zero] }
  let W₀ : Submodule (ZMod 2) (Fin n₁ → ZMod 2) := K0.map eval
  obtain ⟨ψ₀, hψ₀⟩ := exists_dual_eq_one ht₁
  let v₀ : Fin n₁ → ZMod 2 := eval ψ₀
  let W0s : Finset (Fin n₁ → ZMod 2) := Finset.univ.filter (fun u => u ∈ W₀)
  let W1s : Finset (Fin n₁ → ZMod 2) := W0s.image (· + v₀)
  -- Every u ∈ W0s has the SAME fiber size in S₁0, namely |ker(eval|_K0)|!
  let Ker0 : Finset (V₁ →ₗ[ZMod 2] ZMod 2) := S₁0.filter (fun ψ => eval ψ = 0)
  have hKer0_pos : 0 < Ker0.card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_dualFinset 0, rfl⟩, rfl⟩⟩
  have hfiber_card : ∀ u ∈ W0s, (S₁0.filter (fun ψ => eval ψ = u)).card = Ker0.card := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨ψu, hψu, rfl⟩
    refine Finset.card_bij (fun ψ _ => ψ + ψu) ?_ ?_ ?_
    · intro ψ hψ
      rcases Finset.mem_filter.mp hψ with ⟨hψS, hψeval⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_dualFinset _, ?_⟩, ?_⟩
      · have h1 := (Finset.mem_filter.mp hψS).2
        have h2 : ψu t₁ = 0 := hψu
        change ψ t₁ + ψu t₁ = 0; rw [h1, h2, add_zero]
      · rw [map_add, hψeval, zmod2_add_self_mod]
    · intro a _ b _ h
      have := congrArg (· + ψu) h
      simpa [add_assoc, zmod2_add_self_mod] using this
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkS, hkeval⟩
      refine ⟨k + ψu, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_dualFinset _, ?_⟩, ?_⟩, ?_⟩
      · have h1 := (Finset.mem_filter.mp hkS).2
        have h2 : ψu t₁ = 0 := hψu
        change k t₁ + ψu t₁ = 0; rw [h1, h2, add_zero]
      · rw [map_add, hkeval, zero_add]
      · simp [add_assoc, zmod2_add_self_mod]
  have hS₁0_card : S₁0.card = W0s.card * Ker0.card := by
    have hpart : S₁0 = W0s.biUnion (fun u => S₁0.filter (fun ψ => eval ψ = u)) := by
      ext ψ; simp only [Finset.mem_biUnion, Finset.mem_filter, W0s, Finset.mem_univ, true_and]
      constructor
      · intro hψ; exact ⟨eval ψ, ⟨ψ, (Finset.mem_filter.mp hψ).2, rfl⟩, hψ, rfl⟩
      · rintro ⟨_, _, hψ, _⟩; exact hψ
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
    · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]; intro ψ h1 h2
      exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have havg0 : ∀ F : (Fin n₁ → ZMod 2) → ℝ,
      (S₁0.card : ℝ)⁻¹ * ∑ ψ ∈ S₁0, F (eval ψ) = (W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, F u := by
    intro F
    have hpart : ∑ ψ ∈ S₁0, F (eval ψ) = ∑ u ∈ W0s, ∑ ψ ∈ S₁0.filter (fun ψ => eval ψ = u), F (eval ψ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext ψ; simp only [Finset.mem_biUnion, Finset.mem_filter, W0s, Finset.mem_univ, true_and]
        constructor
        · intro hψ; exact ⟨eval ψ, ⟨ψ, (Finset.mem_filter.mp hψ).2, rfl⟩, hψ, rfl⟩
        · rintro ⟨_, _, hψ, _⟩; exact hψ
      · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]; intro ψ h1 h2
        exact huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    have hinner : ∀ u ∈ W0s, ∑ ψ ∈ S₁0.filter (fun ψ => eval ψ = u), F (eval ψ) = (Ker0.card : ℝ) * F u := by
      intro u hu
      rw [Finset.sum_congr rfl fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2],
          Finset.sum_const, nsmul_eq_mul, hfiber_card u hu]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hS₁0_card, Nat.cast_mul]
    have hK_ne : (Ker0.card : ℝ) ≠ 0 := by exact_mod_cast hKer0_pos.ne'
    have hW0_ne : (W0s.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W₀.zero_mem⟩⟩).ne'
    field_simp [hK_ne, hW0_ne]
  have havg1 : ∀ F : (Fin n₁ → ZMod 2) → ℝ,
      (S₁0.card : ℝ)⁻¹ * ∑ ψ ∈ S₁1, F (eval ψ) = (W0s.card : ℝ)⁻¹ * ∑ v ∈ W1s, F v := by
    intro F
    have hshift : ∑ ψ ∈ S₁1, F (eval ψ) = ∑ ψ ∈ S₁0, F (eval ψ + v₀) := by
      refine Finset.sum_bij (fun ψ _ => ψ + ψ₀) ?_ ?_ ?_ ?_
      · intro ψ hψ
        have h1 := (Finset.mem_filter.mp hψ).2
        exact Finset.mem_filter.mpr ⟨mem_dualFinset _, by change ψ t₁ + ψ₀ t₁ = 0; rw [h1, hψ₀, CharTwo.add_self_eq_zero]⟩
      · intro a _ b _ h; have := congrArg (· + ψ₀) h; simpa [add_assoc, zmod2_add_self_mod] using this
      · intro ψ hψ
        have h0 := (Finset.mem_filter.mp hψ).2
        refine ⟨ψ + ψ₀, Finset.mem_filter.mpr ⟨mem_dualFinset _, by change ψ t₁ + ψ₀ t₁ = 1; rw [h0, hψ₀, zero_add]⟩, ?_⟩
        simp [add_assoc, zmod2_add_self_mod]
      · intro ψ _; rw [map_add, add_assoc, zmod2_add_self_mod, add_zero]
    rw [hshift, havg0 (fun u => F (u + v₀))]
    congr 1
    rw [Finset.sum_image]
    intro a _ b _ h; have := congrArg (· + v₀) h; simpa [add_assoc, zmod2_add_self_mod] using this
  -- Apply bms_bhatt_step!
  let eOut : (Fin n₁ → (E₂ → ZMod 2)) ≃ (Fin n₁ × E₂ → ZMod 2) :=
    { toFun := fun y p => y p.1 p.2
      invFun := fun y a j => y (a, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold BMSChannel.bhatt
  rw [← Equiv.sum_comp eOut]
  have hrew : ∀ y : Fin n₁ → (E₂ → ZMod 2),
      Real.sqrt ((linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α hα0 hα1 ht₁₂).P0 (eOut y) *
                 (linViewBMS (fullSubstCols g₁ g₂ t₂ φ) (t₁, 0) α hα0 hα1 ht₁₂).P1 (eOut y)) =
      Real.sqrt (((W0s.card : ℝ)⁻¹ * ∑ u ∈ W0s, ∏ a : Fin n₁, if u a = 0 then W₂.P0 (y a) else W₂.P1 (y a)) *
                 ((W0s.card : ℝ)⁻¹ * ∑ v ∈ W1s, ∏ a : Fin n₁, if v a = 0 then W₂.P0 (y a) else W₂.P1 (y a))) := by
    intro y
    have hEq := linViewBMS_fullSubst_eq g₁ t₁ g₂ t₂ φ hφ α hα0 hα1 ht₁ ht₂ (eOut y)
    rw [hEq.1, hEq.2]
    have h0 := havg0 (fun u => ∏ a : Fin n₁, if u a = 0 then W₂.P0 (y a) else W₂.P1 (y a))
    have h1 := havg1 (fun v => ∏ a : Fin n₁, if v a = 0 then W₂.P0 (y a) else W₂.P1 (y a))
    exact congrArg Real.sqrt (congrArg₂ (· * ·) h0 h1)
  simp_rw [hrew]
  have hstep := bms_bhatt_step (Y := fun _ : Fin n₁ => (E₂ → ZMod 2)) (fun _ => W₂) W₀ v₀
  -- Every v ∈ W1s has support that is a blocker of (g₁, t₁), hence weight ≥ d₀!
  have hZ_nn : 0 ≤ W₂.bhatt := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hZ_le1 : W₂.bhatt ≤ 1 := by
    unfold BMSChannel.bhatt
    calc ∑ y : E₂ → ZMod 2, Real.sqrt (W₂.P0 y * W₂.P1 y)
        ≤ ∑ y : E₂ → ZMod 2, (W₂.P0 y + W₂.P1 y) / 2 := Finset.sum_le_sum fun y _ => by
          have h0 := W₂.nonneg0 y; have h1 := W₂.nonneg1 y
          have hsq : 0 ≤ (Real.sqrt (W₂.P0 y) - Real.sqrt (W₂.P1 y)) ^ 2 := sq_nonneg _
          have hmul : Real.sqrt (W₂.P0 y * W₂.P1 y) = Real.sqrt (W₂.P0 y) * Real.sqrt (W₂.P1 y) :=
            Real.sqrt_mul h0 _
          rw [sub_sq, Real.sq_sqrt h0, Real.sq_sqrt h1] at hsq; linarith
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, W₂.sum0, W₂.sum1]; norm_num
  have hwt_ge : ∀ v ∈ W1s, d₀ ≤ (Finset.univ.filter (fun a : Fin n₁ => v a ≠ 0)).card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases (Finset.mem_filter.mp hu).2 with ⟨ψu, hψu, rfl⟩
    apply hblk (Finset.univ.filter (fun a : Fin n₁ => (eval ψu + v₀) a ≠ 0))
    rintro ⟨R, hRsub, hRsum⟩
    have hψ_t : (ψu + ψ₀) t₁ = 1 := by
      have h0 : ψu t₁ = 0 := hψu
      change ψu t₁ + ψ₀ t₁ = 1; rw [h0, hψ₀, zero_add]
    have hψ_R : (ψu + ψ₀) (∑ a ∈ R, g₁ a) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnot := (Finset.mem_sdiff.mp (hRsub ha)).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    rw [hRsum, hψ_t] at hψ_R
    exact absurd hψ_R (by decide)
  have hW1_card₀ : W1s.card ≤ 2 ^ n₁ := by
    calc W1s.card ≤ (Finset.univ : Finset (Fin n₁ → ZMod 2)).card := Finset.card_le_univ _
      _ = 2 ^ n₁ := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hW1_card : W1s.card ≤ M := by
    rcases hM with h | h
    · exact hW1_card₀.trans h
    have hle : W1s.card ≤ W0s.card := Finset.card_image_le
    have hle' : W0s.card ≤ S₁0.card := by
      rw [hS₁0_card]
      exact Nat.le_mul_of_pos_right _ hKer0_pos
    have hhalf : 2 * S₁0.card = (dualFinset V₁).card := (dualFinset_half_cards ht₁).2
    omega
  calc _ ≤ ∑ v ∈ W1s, ∏ _a ∈ Finset.univ.filter (fun a : Fin n₁ => v a ≠ 0), W₂.bhatt := hstep
    _ = ∑ v ∈ W1s, W₂.bhatt ^ (Finset.univ.filter (fun a : Fin n₁ => v a ≠ 0)).card :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_const]
    _ ≤ ∑ _v ∈ W1s, W₂.bhatt ^ d₀ := Finset.sum_le_sum fun v hv =>
        pow_le_pow_of_le_one hZ_nn hZ_le1 (hwt_ge v hv)
    _ = (W1s.card : ℝ) * W₂.bhatt ^ d₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * W₂.bhatt ^ d₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hW1_card) (by positivity)

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
