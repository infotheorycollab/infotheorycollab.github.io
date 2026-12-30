import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop1MdsEquiv
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.ProjAvoidance
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Theorem 1: Exact Subspace-Multiplicity Lemma and Projective Incidence System

Formalizes Theorem 1(a)–(b) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) For an `(gr, r, h, a)` MR-LRC with `g ≥ 2, h ≥ 3, a ≥ 1, r ≥ a + h`,
      `dim W(S) = k` for `|S| = a + k` (`1 ≤ k ≤ h - 1`), and distinct `S₁, S₂`
      with `W(S₁) = W(S₂)` satisfy `|S₁ ∩ S₂| + (h - k) ≤ a`.
- (b) The projective point sets `A'_i ⊂ PG(h - 1, q)` and hyperplane sets
      `B'_i ⊂ PG(h - 1, q)*` satisfy:
      (i)   `|A'_i| = C(r - a + a', a' + 1)` and pairwise disjointness;
      (ii)  `B'_i` pairwise disjoint and nonempty, and cross-group avoidance;
      (iii) `S_i = ∑_{π ∈ B'_i} |π ∩ A'_i| ≥ C(r - a - 1, h - 2) * C(r - a + a', a' + 1)`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section SubspaceMultiplicity

variable {F : Type*} [Field F]

/-- Local kernel `K(S) = ker(L_i|_S)` embedded in `F^r` by zero-padding outside `S`. -/
def localKer {g r a : ℕ} (L : Fin g → Matrix (Fin a) (Fin r) F)
    (i : Fin g) (S : Finset (Fin r)) : Submodule F (Fin r → F) where
  carrier := {x | (∀ c, c ∉ S → x c = 0) ∧ (L i).mulVec x = 0}
  add_mem' hx hy := ⟨fun c hc => by simp [hx.1 c hc, hy.1 c hc],
    by rw [Matrix.mulVec_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, Matrix.mulVec_zero _⟩
  smul_mem' s x hx := ⟨fun c hc => by simp [hx.1 c hc],
    by rw [Matrix.mulVec_smul, hx.2, smul_zero]⟩

/-- Global image `W(S) = G_i(K(S)) ≤ F^h`. -/
def globalImg {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F)
    (i : Fin g) (S : Finset (Fin r)) : Submodule F (Fin h → F) :=
  (localKer L i S).map (G i).mulVecLin

lemma localKer_mono {g r a : ℕ} (L : Fin g → Matrix (Fin a) (Fin r) F)
    (i : Fin g) {S₁ S₂ : Finset (Fin r)} (hsub : S₁ ⊆ S₂) :
    localKer L i S₁ ≤ localKer L i S₂ :=
  fun _ hx => ⟨fun c hc => hx.1 c (fun h => hc (hsub h)), hx.2⟩

lemma globalImg_mono {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F)
    (i : Fin g) {S₁ S₂ : Finset (Fin r)} (hsub : S₁ ⊆ S₂) :
    globalImg L G i S₁ ≤ globalImg L G i S₂ :=
  Submodule.map_mono (localKer_mono L i hsub)

/-- Coordinate subspace `V_S = {x : Fin r → F | ∀ c ∉ S, x c = 0}`. -/
def coordSubspace {r : ℕ} (S : Finset (Fin r)) : Submodule F (Fin r → F) where
  carrier := {x | ∀ c, c ∉ S → x c = 0}
  add_mem' hx hy c hc := by simp [hx c hc, hy c hc]
  zero_mem' _ _ := rfl
  smul_mem' s x hx c hc := by simp [hx c hc]

lemma finrank_coordSubspace {r : ℕ} (S : Finset (Fin r)) :
    Module.finrank F (coordSubspace (F := F) S) = S.card := by
  -- Explicit linear equivalence `(S → F) ≃ₗ[F] coordSubspace S`
  let e : (S → F) ≃ₗ[F] coordSubspace (F := F) S :=
    { toFun := fun v => ⟨fun c => if hc : c ∈ S then v ⟨c, hc⟩ else 0,
        fun c hc => dite_eq_right_iff.mpr (fun h => absurd h hc)⟩
      map_add' := fun u v => by ext c; dsimp; split_ifs <;> simp
      map_smul' := fun s v => by ext c; dsimp; split_ifs <;> simp
      invFun := fun x c => x.1 c.1
      left_inv := fun v => by ext ⟨c, hc⟩; simp [hc]
      right_inv := fun x => by
        ext c; dsimp
        split_ifs with hc
        · rfl
        · exact (x.2 c hc).symm }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- For an MDS matrix `L_i ∈ F^{a × r}` and `S` with `a ≤ |S|`, `finrank (localKer L i S) = |S| - a`. -/
lemma finrank_localKer_eq {g r a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F) (i : Fin g)
    (hMDS : IsMDSMatrix (L i)) {S : Finset (Fin r)} (hcard : a ≤ S.card) :
    Module.finrank F (localKer L i S) = S.card - a := by
  let f : coordSubspace (F := F) S →ₗ[F] (Fin a → F) :=
    (L i).mulVecLin.comp (coordSubspace (F := F) S).subtype
  -- `f` is surjective because any `T ⊆ S` of size `a` makes `f|_{V_T}` injective, hence surjective
  have hsurj : Function.Surjective f := by
    rcases Finset.exists_subset_card_eq hcard with ⟨T, hTS, hTcard⟩
    let fT : coordSubspace (F := F) T →ₗ[F] (Fin a → F) :=
      (L i).mulVecLin.comp (coordSubspace (F := F) T).subtype
    have hinj : Function.Injective fT := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx0 : x.1 = 0 := hMDS T hTcard x.1 x.2 hx
      exact Subtype.ext hx0
    have hsurjT : Function.Surjective fT := by
      have hrn := LinearMap.finrank_range_add_finrank_ker fT
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
        finrank_coordSubspace, hTcard] at hrn
      have htop : LinearMap.range fT = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hrn, Module.finrank_fin_fun]
      exact LinearMap.range_eq_top.mp htop
    intro y
    rcases hsurjT y with ⟨x, hx⟩
    exact ⟨⟨x.1, fun c hc => x.2 c (fun h => hc (hTS h))⟩, hx⟩
  -- `ker f` is linearly equivalent to `localKer L i S`
  have hker_eq : Module.finrank F (LinearMap.ker f) = Module.finrank F (localKer L i S) := by
    let e : LinearMap.ker f ≃ₗ[F] localKer L i S :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    finrank_coordSubspace, hker_eq] at hrn
  omega

/-- If `[L_i; G_i]` is MDS and `|S| ≤ a + h ≤ r`, then `(G i).mulVecLin` is injective on `localKer L i S`. -/
lemma globalImg_injOn_localKer {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F)
    (i : Fin g) (hr : a + h ≤ r)
    (hJoint : IsMDSMatrix (stackLocalGlobal (L i) (G i)))
    {S : Finset (Fin r)} (hS : S.card ≤ a + h) :
    ∀ x ∈ localKer L i S, (G i).mulVec x = 0 → x = 0 := by
  intro x hx hGx
  -- Extend `S` to `Q ⊇ S` of size `a + h`
  have hcompl : a + h - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hcompl with ⟨R, hRsub, hRcard⟩
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro c hcS hcR
    exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcS
  let Q := S ∪ R
  have hQcard : Q.card = a + h := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]
    omega
  apply hJoint Q hQcard x
  · intro c hcQ
    exact hx.1 c (fun hcS => hcQ (Finset.mem_union_left R hcS))
  · ext row
    simp only [Matrix.mulVec, dotProduct, stackLocalGlobal, Matrix.of_apply, Pi.zero_apply]
    split_ifs with hrow
    · exact congrFun hx.2 ⟨row.1, hrow⟩
    · exact congrFun hGx ⟨row.1 - a, by omega⟩

/-- Dimension of `W(S)` is `k` whenever `|S| = a + k` and `k ≤ h`. -/
lemma finrank_globalImg_eq {g r h a k : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F)
    (i : Fin g) (hr : a + h ≤ r) (hk : k ≤ h)
    (hMDS : IsMDSMatrix (L i))
    (hJoint : IsMDSMatrix (stackLocalGlobal (L i) (G i)))
    {S : Finset (Fin r)} (hS : S.card = a + k) :
    Module.finrank F (globalImg L G i S) = k := by
  let f : localKer L i S →ₗ[F] (Fin h → F) := (G i).mulVecLin.comp (localKer L i S).subtype
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    exact Subtype.ext (globalImg_injOn_localKer L G i hr hJoint (by omega) x.1 x.2 hx)
  have hrange : LinearMap.range f = globalImg L G i S := by
    ext y
    simp only [LinearMap.mem_range, globalImg, Submodule.mem_map, f, LinearMap.comp_apply,
      Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩
  rw [← hrange]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hrn
  rw [hrn, finrank_localKer_eq L i hMDS (by omega), hS]
  omega

/-- Every coordinate `c ∈ S` is in the support of some vector in `localKer L i S` when `|S| ≥ a + 1`. -/
lemma exists_mem_localKer_apply_ne_zero {g r a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F) (i : Fin g)
    (hMDS : IsMDSMatrix (L i)) {S : Finset (Fin r)} (hcard : a + 1 ≤ S.card)
    {c : Fin r} (hc : c ∈ S) :
    ∃ x ∈ localKer L i S, x c ≠ 0 := by
  have hsub : a ≤ (S.erase c).card := by
    rw [Finset.card_erase_of_mem hc]; omega
  rcases Finset.exists_subset_card_eq hsub with ⟨R', hR'sub, hR'card⟩
  have hc_not : c ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
  let R := insert c R'
  have hRcard : R.card = a + 1 := by rw [Finset.card_insert_of_notMem hc_not, hR'card]
  have hRS : R ⊆ S := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hc
    · exact (Finset.mem_erase.mp (hR'sub hd')).2
  have hdim : Module.finrank F (localKer L i R) = 1 := by
    rw [finrank_localKer_eq L i hMDS (by omega), hRcard]; omega
  have hne : localKer L i R ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨x, hxR, hxne⟩
  refine ⟨x, localKer_mono L i hRS hxR, ?_⟩
  intro hxc
  apply hxne
  apply hMDS R' hR'card x
  · intro d hd
    by_cases hdc : d = c
    · subst hdc; exact hxc
    · exact hxR.1 d (by simp [R, hdc, hd])
  · exact hxR.2

/-- If `localKer L i S₁ = localKer L i S₂` with `|S₁|, |S₂| ≥ a + 1`, then `S₁ = S₂`. -/
lemma eq_of_localKer_eq {g r a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F) (i : Fin g)
    (hMDS : IsMDSMatrix (L i)) {S₁ S₂ : Finset (Fin r)}
    (h1 : a + 1 ≤ S₁.card) (h2 : a + 1 ≤ S₂.card)
    (heq : localKer L i S₁ = localKer L i S₂) : S₁ = S₂ := by
  ext c
  constructor
  · intro hc
    rcases exists_mem_localKer_apply_ne_zero L i hMDS h1 hc with ⟨x, hx1, hxc⟩
    rw [heq] at hx1
    by_contra hnot
    exact hxc (hx1.1 c hnot)
  · intro hc
    rcases exists_mem_localKer_apply_ne_zero L i hMDS h2 hc with ⟨x, hx2, hxc⟩
    rw [← heq] at hx2
    by_contra hnot
    exact hxc (hx2.1 c hnot)

/-- **Theorem 1(a)** (Exact Subspace-Multiplicity Lemma, Eq. (8)):
For an `(gr, r, h, a)` MR-LRC with `g ≥ 2, h ≥ 3, a ≥ 1, r ≥ a + h`,
for any `1 ≤ k ≤ h - 1` and `S, S₁, S₂` of size `a + k` in group `i`:
1. `dim W(S) = k`.
2. If `S₁ ≠ S₂` and `W(S₁) = W(S₂)`, then `|S₁ ∩ S₂| + (h - k) ≤ a`. -/
theorem thm1a_subspace_multiplicity {g r h a k : ℕ}
    (hg : 2 ≤ g) (hh : 3 ≤ h) (ha : 1 ≤ a) (hr : a + h ≤ r)
    (hk1 : 1 ≤ k) (hkh : k ≤ h - 1)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) (i : Fin g) :
    (∀ S : Finset (Fin r), S.card = a + k → Module.finrank F (globalImg L G i S) = k) ∧
    (∀ S₁ S₂ : Finset (Fin r), S₁.card = a + k → S₂.card = a + k → S₁ ≠ S₂ →
      globalImg L G i S₁ = globalImg L G i S₂ → (S₁ ∩ S₂).card + (h - k) ≤ a) := by
  have ⟨hMDS_all, hJoint_all⟩ := prop1b_joint_mds hg ha (by omega) hr hMR
  have hMDS := hMDS_all i
  have hJoint := hJoint_all i
  refine ⟨fun S hS => finrank_globalImg_eq L G i hr (by omega) hMDS hJoint hS, ?_⟩
  intro S₁ S₂ hS₁ hS₂ hne hWeq
  -- Step 1: `|S₁ ∪ S₂| ≥ a + h + 1`
  have hunion : a + h + 1 ≤ (S₁ ∪ S₂).card := by
    by_contra hle
    push Not at hle
    have hle' : (S₁ ∪ S₂).card ≤ a + h := by omega
    let Ksum : Submodule F (Fin r → F) := localKer L i S₁ ⊔ localKer L i S₂
    have hKsum_le : Ksum ≤ localKer L i (S₁ ∪ S₂) :=
      sup_le (localKer_mono L i Finset.subset_union_left)
             (localKer_mono L i Finset.subset_union_right)
    -- `(G i).mulVecLin` is injective on `Ksum`
    let f : Ksum →ₗ[F] (Fin h → F) := (G i).mulVecLin.comp Ksum.subtype
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      exact Subtype.ext (globalImg_injOn_localKer L G i hr hJoint hle' x.1 (hKsum_le x.2) hx)
    have hrange : LinearMap.range f = globalImg L G i S₁ := by
      ext y
      simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Submodule.mem_sup] at hx
        rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rw [map_add]
        have h1 : (G i).mulVecLin x₁ ∈ globalImg L G i S₁ := Submodule.mem_map_of_mem hx₁
        have h2 : (G i).mulVecLin x₂ ∈ globalImg L G i S₁ := by
          rw [hWeq]; exact Submodule.mem_map_of_mem hx₂
        exact Submodule.add_mem _ h1 h2
      · intro hy
        rcases Submodule.mem_map.mp hy with ⟨x₁, hx₁, rfl⟩
        exact ⟨x₁, Submodule.mem_sup_left hx₁, rfl⟩
    have hdim_sum : Module.finrank F Ksum = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hrange,
        finrank_globalImg_eq L G i hr (by omega) hMDS hJoint hS₁] at hrn
      exact hrn.symm
    have hdim1 : Module.finrank F (localKer L i S₁) = k := by
      rw [finrank_localKer_eq L i hMDS (by omega), hS₁]; omega
    have hdim2 : Module.finrank F (localKer L i S₂) = k := by
      rw [finrank_localKer_eq L i hMDS (by omega), hS₂]; omega
    have h1eq : localKer L i S₁ = Ksum :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hdim1, hdim_sum])
    have h2eq : localKer L i S₂ = Ksum :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hdim2, hdim_sum])
    exact hne (eq_of_localKer_eq L i hMDS (by omega) (by omega) (h1eq.trans h2eq.symm))
  -- Step 2: Construct `Δ : U⊥ →ₗ[F] (Fin a → F)` via row-span lifting on `S₁` and `S₂`
  let U := globalImg L G i S₁
  let Uperp := dotOrth U
  have hUdim : Module.finrank F U = k :=
    finrank_globalImg_eq L G i hr (by omega) hMDS hJoint hS₁
  have hUperp_dim : Module.finrank F Uperp = h - k := by
    rw [finrank_dotOrth_eq_sub, hUdim]
  -- Helper: for any `S` with `|S| = a + k` and `W(S) = U`, there is a unique linear lift
  -- `u_S : U⊥ →ₗ[F] (Fin a → F)` such that `∀ φ ∈ U⊥, ∀ c ∈ S, (φ ᵥ* G i) c = (u_S φ ᵥ* L i) c`.
  have hlift : ∀ (S : Finset (Fin r)), S.card = a + k → globalImg L G i S = U →
      ∃ uS : Uperp →ₗ[F] (Fin a → F),
        ∀ (φ : Uperp) (c : Fin r), c ∈ S → (φ.1 ᵥ* G i) c = (uS φ ᵥ* L i) c := by
    intro S hS hWS
    -- Map `R_S : (Fin a → F) →ₗ[F] (S → F)` sending `v ↦ (c ↦ (v ᵥ* L i) c)`
    let RS : (Fin a → F) →ₗ[F] (S → F) :=
      { toFun := fun v c => (v ᵥ* L i) c.1
        map_add' := fun u v => by ext c; simp [Matrix.add_vecMul]
        map_smul' := fun s v => by ext c; simp [Matrix.smul_vecMul] }
    -- `RS` is injective because `L i` is MDS and `|S| ≥ a`
    have hRS_inj : Function.Injective RS := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rcases Finset.exists_subset_card_eq (show a ≤ S.card by omega) with ⟨T, hTS, hTcard⟩
      apply vecMul_eq_zero_of_colsNonsingular (L i) T (by simp [hTcard]) (hMDS T hTcard) v
      intro c hcT
      exact congrFun hv ⟨c, hTS hcT⟩
    -- Define `Ann_S : Submodule F (S → F)` = annihilator of `localKer L i S` restricted to `S`
    let AnnS : Submodule F (S → F) :=
      { carrier := {w | ∀ x ∈ localKer L i S, ∑ c : S, w c * x c.1 = 0}
        add_mem' := fun hu hv x hx => by
          simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx, hv x hx, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun s w hw x hx => by
          simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw x hx, mul_zero] }
    have hRS_le : LinearMap.range RS ≤ AnnS := by
      rintro w ⟨v, rfl⟩ x hx
      change ∑ c : S, (v ᵥ* L i) c.1 * x c.1 = 0
      have h1 : ∑ c : S, (v ᵥ* L i) c.1 * x c.1 = (v ᵥ* L i) ⬝ᵥ x := by
        simp only [dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S]
        intro c _ hc
        simp [hx.1 c hc]
      rw [h1, ← Matrix.dotProduct_mulVec, hx.2, dotProduct_zero]
    -- `finrank AnnS = |S| - k = a = finrank (range RS)`, so `range RS = AnnS`!
    have hAnnS_dim : Module.finrank F AnnS = a := by
      -- Map `(S → F) →ₗ[F] (localKer L i S →ₗ[F] F)` by `w ↦ (x ↦ ∑ c : S, w c * x c.1)`
      let Ψ : (S → F) →ₗ[F] (localKer L i S →ₗ[F] F) :=
        { toFun := fun w =>
            { toFun := fun x => ∑ c : S, w c * x.1 c.1
              map_add' := fun x y => by simp_rw [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun s x => by
                simp_rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
                  ← Finset.mul_sum, RingHom.id_apply] }
          map_add' := fun u v => by
            ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
              add_mul, Finset.sum_add_distrib]
          map_smul' := fun s w => by
            ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
              smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
      have hkerΨ : LinearMap.ker Ψ = AnnS := by
        ext w
        simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall,
          Ψ, LinearMap.coe_mk, AddHom.coe_mk, AnnS, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      -- `Ψ` is surjective because `x ↦ (c : S ↦ x c.1)` embeds `localKer L i S` into `S → F`
      have hΨ_surj : Function.Surjective Ψ := by
        let ι : localKer L i S →ₗ[F] (S → F) :=
          { toFun := fun x c => x.1 c.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hι_inj : Function.Injective ι := by
          intro x y hxy
          apply Subtype.ext
          ext c
          by_cases hc : c ∈ S
          · exact congrFun hxy ⟨c, hc⟩
          · rw [x.2.1 c hc, y.2.1 c hc]
        intro ψ
        let eι : localKer L i S ≃ₗ[F] LinearMap.range ι := LinearEquiv.ofInjective ι hι_inj
        rcases Submodule.exists_isCompl (LinearMap.range ι) with ⟨W', hcompl⟩
        let ψ' : (S → F) →ₗ[F] F :=
          (ψ.comp eι.symm.toLinearMap).comp (Submodule.projectionOnto _ W' hcompl)
        refine ⟨fun c => ψ' (Pi.single c 1), ?_⟩
        ext x
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
        have hx_eq : ι x = ∑ c : S, (x.1 c.1) • Pi.single c (1 : F) := by
          ext d; simp [ι, Finset.sum_apply, Pi.single_apply]
        have hψ' : ψ' (ι x) = ψ x := by
          dsimp [ψ']
          have hmem : ι x ∈ LinearMap.range ι := ⟨x, rfl⟩
          rw [Submodule.projectionOnto_apply_left hcompl ⟨ι x, hmem⟩]
          have : eι.symm ⟨ι x, hmem⟩ = x := eι.symm_apply_apply x
          rw [this]
        rw [← hψ', hx_eq, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
      rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, hkerΨ, Subspace.dual_finrank_eq,
        finrank_localKer_eq L i hMDS (by omega), hS, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hS] at hrn
      omega
    have hRS_range : LinearMap.range RS = AnnS := by
      apply Submodule.eq_of_le_of_finrank_eq hRS_le
      have hrn := LinearMap.finrank_range_add_finrank_ker RS
      rw [LinearMap.ker_eq_bot.mpr hRS_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      rw [hrn, hAnnS_dim]
    -- Map `φ ∈ U⊥` to `(c : S ↦ (φ ᵥ* G i) c)` in `AnnS = range RS`, then invert `RS`!
    let eRS : (Fin a → F) ≃ₗ[F] LinearMap.range RS := LinearEquiv.ofInjective RS hRS_inj
    let gS : Uperp →ₗ[F] LinearMap.range RS :=
      { toFun := fun φ => ⟨fun c => (φ.1 ᵥ* G i) c.1, by
          rw [hRS_range]
          intro x hx
          have h1 : ∑ c : S, (φ.1 ᵥ* G i) c.1 * x c.1 = (φ.1 ᵥ* G i) ⬝ᵥ x := by
            simp only [dotProduct]
            rw [← Finset.sum_subset (Finset.subset_univ S), ← Finset.sum_coe_sort S]
            intro c _ hc
            simp [hx.1 c hc]
          rw [h1, ← Matrix.dotProduct_mulVec]
          have hmem : (G i).mulVec x ∈ U := by
            rw [← hWS]; exact Submodule.mem_map_of_mem hx
          exact φ.2 _ hmem⟩
        map_add' := fun φ₁ φ₂ => by ext c; simp [Matrix.add_vecMul]
        map_smul' := fun s φ => by ext c; simp [Matrix.smul_vecMul] }
    refine ⟨eRS.symm.toLinearMap.comp gS, fun φ c hc => ?_⟩
    have happly : RS (eRS.symm (gS φ)) = (gS φ).1 := congrArg Subtype.val (eRS.apply_symm_apply (gS φ))
    have hc' := congrFun happly ⟨c, hc⟩
    exact hc'.symm
  rcases hlift S₁ hS₁ rfl with ⟨u₁, hu₁⟩
  rcases hlift S₂ hS₂ hWeq.symm with ⟨u₂, hu₂⟩
  let Δ : Uperp →ₗ[F] (Fin a → F) := u₂ - u₁
  -- Step 3: `Δ` is injective
  have hΔ_inj : Function.Injective Δ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hφ
    -- `u₂ φ = u₁ φ`; form combined row vector `(-u₁ φ, φ)` annihilating `stackLocalGlobal|_Q`
    rcases Finset.exists_subset_card_eq (show a + h ≤ (S₁ ∪ S₂).card by omega) with ⟨Q, hQsub, hQcard⟩
    let w : Fin (a + h) → F := fun row =>
      if hrow : row.1 < a then -(u₁ φ ⟨row.1, hrow⟩) else φ.1 ⟨row.1 - a, by omega⟩
    have hw_ann : ∀ c ∈ Q, (w ᵥ* stackLocalGlobal (L i) (G i)) c = 0 := by
      intro c hcQ
      have hcU : c ∈ S₁ ∪ S₂ := hQsub hcQ
      have hdot : (w ᵥ* stackLocalGlobal (L i) (G i)) c =
          -(u₁ φ ᵥ* L i) c + (φ.1 ᵥ* G i) c := by
        simp only [Matrix.vecMul, dotProduct, stackLocalGlobal, Matrix.of_apply, w]
        rw [Fin.sum_univ_add]
        congr 1
        · simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, neg_mul, Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hnot : ¬ (a + t.1 < a) := by omega
          simp [hnot]
      rw [hdot]
      rcases Finset.mem_union.mp hcU with hc1 | hc2
      · rw [hu₁ φ c hc1, neg_add_cancel]
      · rw [hu₂ φ c hc2, hφ, neg_add_cancel]
    have hw0 : w = 0 := vecMul_eq_zero_of_colsNonsingular
      (stackLocalGlobal (L i) (G i)) Q (by simp [hQcard]) (hJoint Q hQcard) w hw_ann
    apply Subtype.ext
    ext t
    have ht := congrFun hw0 ⟨a + t.1, by omega⟩
    have hnot : ¬ (a + t.1 < a) := by omega
    simpa [w, hnot] using ht
  -- Step 4: `range Δ` lies in `K_I = {v : Fin a → F | ∀ c ∈ S₁ ∩ S₂, (v ᵥ* L i) c = 0}`
  let I := S₁ ∩ S₂
  let restrI : (Fin a → F) →ₗ[F] (I → F) :=
    { toFun := fun v c => (v ᵥ* L i) c.1
      map_add' := fun u v => by ext c; simp [Matrix.add_vecMul]
      map_smul' := fun s v => by ext c; simp [Matrix.smul_vecMul] }
  have hΔ_le : LinearMap.range Δ ≤ LinearMap.ker restrI := by
    rintro v ⟨φ, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨c, hcI⟩
    rcases Finset.mem_inter.mp hcI with ⟨hc1, hc2⟩
    simp only [restrI, LinearMap.coe_mk, AddHom.coe_mk, Δ, LinearMap.sub_apply, Matrix.sub_vecMul,
      Pi.sub_apply, Pi.zero_apply]
    rw [← hu₁ φ c hc1, ← hu₂ φ c hc2, sub_self]
  -- Bound `finrank (ker restrI)` using `L i` MDS
  have hkerI_dim : Module.finrank F (LinearMap.ker restrI) ≤ a - I.card := by
    by_cases hIa : I.card ≤ a
    · -- `restrI` is surjective because `I` extends to `T` of size `a` where `L i|_T` is invertible
      have hcompl : a - I.card ≤ (Finset.univ \ I).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.exists_subset_card_eq hcompl with ⟨R, hRsub, hRcard⟩
      have hdisj : Disjoint I R := by
        rw [Finset.disjoint_left]
        intro c hcI hcR
        exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcI
      let T := I ∪ R
      have hTcard : T.card = a := by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
      let restrT : (Fin a → F) →ₗ[F] (T → F) :=
        { toFun := fun v c => (v ᵥ* L i) c.1
          map_add' := fun u v => by ext c; simp [Matrix.add_vecMul]
          map_smul' := fun s v => by ext c; simp [Matrix.smul_vecMul] }
      have hTinj : Function.Injective restrT := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        exact vecMul_eq_zero_of_colsNonsingular (L i) T (by simp [hTcard]) (hMDS T hTcard) v
          (fun c hcT => congrFun hv ⟨c, hcT⟩)
      have hTsurj : Function.Surjective restrT := by
        have hrn := LinearMap.finrank_range_add_finrank_ker restrT
        rw [LinearMap.ker_eq_bot.mpr hTinj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
        have htop : LinearMap.range restrT = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hrn, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard]
        exact LinearMap.range_eq_top.mp htop
      have hIsurj : Function.Surjective restrI := by
        intro y
        let yT : T → F := fun c => if hc : c.1 ∈ I then y ⟨c.1, hc⟩ else 0
        rcases hTsurj yT with ⟨v, hv⟩
        refine ⟨v, ?_⟩
        ext ⟨c, hcI⟩
        have := congrFun hv ⟨c, Finset.mem_union_left R hcI⟩
        simpa [restrT, restrI, yT, hcI] using this
      have hrn := LinearMap.finrank_range_add_finrank_ker restrI
      rw [LinearMap.range_eq_top.mpr hIsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Module.finrank_fin_fun] at hrn
      omega
    · -- `I.card > a`: `restrI` is injective so `ker restrI = ⊥`
      have hIinj : Function.Injective restrI := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        rcases Finset.exists_subset_card_eq (show a ≤ I.card by omega) with ⟨T, hTI, hTcard⟩
        exact vecMul_eq_zero_of_colsNonsingular (L i) T (by simp [hTcard]) (hMDS T hTcard) v
          (fun c hcT => congrFun hv ⟨c, hTI hcT⟩)
      rw [LinearMap.ker_eq_bot.mpr hIinj, finrank_bot]
      exact Nat.zero_le _
  have hrange_dim : Module.finrank F (LinearMap.range Δ) = h - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Δ
    rw [LinearMap.ker_eq_bot.mpr hΔ_inj, finrank_bot, add_zero, hUperp_dim] at hrn
    exact hrn
  have hle_dim : h - k ≤ a - I.card := by
    calc h - k = Module.finrank F (LinearMap.range Δ) := hrange_dim.symm
      _ ≤ Module.finrank F (LinearMap.ker restrI) := Submodule.finrank_mono hΔ_le
      _ ≤ a - I.card := hkerI_dim
  dsimp only [I] at hle_dim
  omega

/-- Cross-group subspace disjointness: if `i ≠ j`, `|T| = a + k₁`, `|S| = a + k₂`, `k₁ + k₂ ≤ h`,
then `W(T) ⊓ W(S) = ⊥`. -/
lemma globalImg_disjoint_cross_group {g r h a k₁ k₂ : ℕ}
    (hr : a + h ≤ r) (hk : k₁ + k₂ ≤ h)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) {i j : Fin g} (hij : i ≠ j)
    {T S : Finset (Fin r)} (hT : T.card = a + k₁) (hS : S.card = a + k₂) :
    globalImg L G i T ⊓ globalImg L G j S = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro y ⟨hyT, hyS⟩
  rcases Submodule.mem_map.mp hyT with ⟨x₁, hx₁, rfl⟩
  rcases Submodule.mem_map.mp hyS with ⟨x₂, hx₂, hxeq⟩
  -- Extend `T` by `h - (k₁ + k₂)` elements inside `Fin r` so `T'` has size `a + (h - k₂)`
  have hcompl : h - (k₁ + k₂) ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]
    omega
  rcases Finset.exists_subset_card_eq hcompl with ⟨R, hRsub, hRcard⟩
  have hdisj : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro c hcT hcR
    exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcT
  let T' := T ∪ R
  have hT'card : T'.card = a + (h - k₂) := by
    rw [Finset.card_union_of_disjoint hdisj, hT, hRcard]; omega
  rcases exists_finset_card (r := r) (k := a) (by omega) with ⟨S₀, hS₀⟩
  let sl : Fin g → Finset (Fin r) := fun m =>
    if m = i then T' else if m = j then S else S₀
  let E := ofSlices sl
  have hEadm : IsAdmissible g r h a E := by
    refine ⟨fun m => if m = i then h - k₂ else if m = j then k₂ else 0, ?_, ?_, ?_⟩
    · intro m; dsimp; split_ifs <;> omega
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      simp only [Ne.symm hij, ↓reduceIte]
      have hrest : ∑ m ∈ (Finset.univ.erase i).erase j,
          (if m = i then h - k₂ else if m = j then k₂ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
        have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [hm1, hm2]
      rw [hrest, add_zero]
      omega
    · intro m
      rw [groupSlice_ofSlices]
      dsimp [sl]
      split_ifs <;> simp [hT'card, hS, hS₀]
  let X : Fin g × Fin r → F := fun p =>
    if p.1 = i then x₁ p.2 else if p.1 = j then -x₂ p.2 else 0
  have hX_supp : ∀ p, p ∉ E → X p = 0 := by
    rintro ⟨m, c⟩ hnot
    dsimp [X]
    split_ifs with hmi hmj
    · subst hmi
      apply hx₁.1 c
      intro hcT
      apply hnot
      have : c ∈ groupSlice E m := by
        rw [groupSlice_ofSlices]; simp [sl, T', hcT]
      exact mem_groupSlice.mp this
    · subst hmj
      have : x₂ c = 0 := by
        apply hx₂.1 c
        intro hcS
        apply hnot
        have : c ∈ groupSlice E m := by
          rw [groupSlice_ofSlices]; simp [sl, hmi, hcS]
        exact mem_groupSlice.mp this
      simp [this]
    · rfl
  have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
    rw [parityCheckMatrix_mulVec_eq_zero_iff]
    constructor
    · intro m
      by_cases hmi : m = i
      · subst hmi; simpa [X] using hx₁.2
      · by_cases hmj : m = j
        · subst hmj
          have : (fun c => X (m, c)) = -x₂ := by ext c; simp [X, hmi]
          rw [this, Matrix.mulVec_neg, hx₂.2, neg_zero]
        · have : (fun c => X (m, c)) = 0 := by ext c; simp [X, hmi, hmj]
          rw [this, Matrix.mulVec_zero]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, (G m).mulVec (fun c => X (m, c)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
        have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        have : (fun c => X (m, c)) = 0 := by ext c; simp [X, hm1, hm2]
        rw [this, Matrix.mulVec_zero]
      rw [hrest, add_zero]
      have hi_eq : (fun c => X (i, c)) = x₁ := by ext c; simp [X]
      have hj_eq : (fun c => X (j, c)) = -x₂ := by ext c; simp [X, Ne.symm hij]
      rw [hi_eq, hj_eq, Matrix.mulVec_neg]
      change (G i).mulVecLin x₁ + -((G j).mulVecLin x₂) = 0
      rw [hxeq, add_neg_cancel]
  have hX0 : X = 0 := hMR E hEadm X hX_supp hX_mul
  have hx1_0 : x₁ = 0 := by
    ext c
    have := congrFun hX0 (i, c)
    simpa [X] using this
  rw [hx1_0, map_zero]

/-- **Theorem 1(b)** (Projective incidence system `A'_i, B'_i` in `PG(h - 1, q)`):
With `a' = min a (h - 2)`, `f = a - a'`, and fixed `F_i ⊆ Fin r` of size `f`:
(i)   `|A'_i| = C(r - a + a', a' + 1)` and `A'_i` are pairwise disjoint;
(ii)  `B'_i` are pairwise disjoint and nonempty, and no point of `A'_j` lies on any hyperplane of `B'_i` (`i ≠ j`);
(iii) `S_i := ∑_{π ∈ B'_i} |π ∩ A'_i| ≥ C(r - a - 1, h - 2) * C(r - a + a', a' + 1)`. -/
theorem thm1b_incidence_system {g r h a : ℕ}
    (hg : 2 ≤ g) (hh : 3 ≤ h) (ha : 1 ≤ a) (hr : a + h ≤ r)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G)
    (Fset : Fin g → Finset (Fin r))
    (hFcard : ∀ i, (Fset i).card = a - min a (h - 2)) :
    let a' := min a (h - 2)
    let d := h - 1
    let mkPt : ∀ (i : Fin g) (S : Finset (Fin r)), S.card = a + 1 → PGPoint d F :=
      fun i S hS =>
        ⟨(globalImg L G i S).map (LinearEquiv.funCongrLeft F F (finCongr (show d + 1 = h by omega))).toLinearMap,
          by
            rw [LinearEquiv.finrank_map_eq]
            exact (thm1a_subspace_multiplicity hg hh ha hr (k := 1) le_rfl (by omega) hMR i).1 S hS⟩
    let mkHyp : ∀ (i : Fin g) (T : Finset (Fin r)), T.card = a + d → PGHyperplane d F :=
      fun i T hT =>
        ⟨(globalImg L G i T).map (LinearEquiv.funCongrLeft F F (finCongr (show d + 1 = h by omega))).toLinearMap,
          by
            rw [LinearEquiv.finrank_map_eq]
            exact (thm1a_subspace_multiplicity hg hh ha hr (k := d) (by omega) le_rfl hMR i).1 T hT⟩
    let Sfam : Fin g → Finset (Finset (Fin r)) := fun i =>
      (Finset.univ.powersetCard (a + 1)).filter (fun S => Fset i ⊆ S)
    let Tfam : Fin g → Finset (Finset (Fin r)) := fun i =>
      (Finset.univ.powersetCard (a + d)).filter (fun T => Fset i ⊆ T)
    let A' : Fin g → Finset (PGPoint d F) := fun i =>
      (Sfam i).attach.image fun S => mkPt i S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
    let B' : Fin g → Finset (PGHyperplane d F) := fun i =>
      (Tfam i).attach.image fun T => mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2
    (∀ i, (A' i).card = Nat.choose (r - a + a') (a' + 1)) ∧
    (∀ i j, i ≠ j → Disjoint (A' i) (A' j)) ∧
    (∀ i, (B' i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B' i) (B' j)) ∧
    (∀ i j, i ≠ j → ∀ p ∈ A' j, ∀ π ∈ B' i, ¬ (p.1 ≤ π.1)) ∧
    (∀ i, ∑ π ∈ B' i, ((A' i).filter (fun p => p.1 ≤ π.1)).card ≥
      Nat.choose (r - a - 1) (h - 2) * Nat.choose (r - a + a') (a' + 1)) := by
  intro a' d mkPt mkHyp Sfam Tfam A' B'
  let eH : (Fin h → F) ≃ₗ[F] (Fin (d + 1) → F) :=
    LinearEquiv.funCongrLeft F F (finCongr (show d + 1 = h by omega))
  -- Helper: `mkPt` is injective on `Sfam i`
  have hmkPt_inj : ∀ i (S₁ S₂ : Finset (Fin r)) (h1 : S₁ ∈ Sfam i) (h2 : S₂ ∈ Sfam i),
      mkPt i S₁ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2 =
      mkPt i S₂ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2 → S₁ = S₂ := by
    intro i S₁ S₂ h1 h2 heq
    by_contra hne
    have hcard1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
    have hcard2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
    have hF1 := (Finset.mem_filter.mp h1).2
    have hF2 := (Finset.mem_filter.mp h2).2
    have hWeq : globalImg L G i S₁ = globalImg L G i S₂ := by
      have hsub := congrArg Subtype.val heq
      dsimp [mkPt] at hsub
      exact Submodule.map_injective_of_injective eH.injective hsub
    have hmult := (thm1a_subspace_multiplicity hg hh ha hr (k := 1) le_rfl (by omega) hMR i).2
      S₁ S₂ hcard1 hcard2 hne hWeq
    have hFsub : Fset i ⊆ S₁ ∩ S₂ := Finset.subset_inter hF1 hF2
    have hFle := Finset.card_le_card hFsub
    rw [hFcard i] at hFle
    have ha'_le : a' ≤ h - 2 := min_le_right a (h - 2)
    have ha'_le_a : a' ≤ a := min_le_left a (h - 2)
    omega
  -- Cardinality of `Sfam i` = `C(r - f, a + 1 - f) = C(r - a + a', a' + 1)`
  have hSfam_card : ∀ i, (Sfam i).card = Nat.choose (r - a + a') (a' + 1) := by
    intro i
    let f := a - a'
    have hf : (Fset i).card = f := hFcard i
    -- Bijection with `(Finset.univ \ Fset i).powersetCard (a' + 1)` via `R ↦ R ∪ Fset i`
    have heq : Sfam i = ((Finset.univ \ Fset i).powersetCard (a' + 1)).image (fun R => R ∪ Fset i) := by
      ext S
      simp only [Sfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hScard, hFS⟩
        refine ⟨S \ Fset i, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hFS⟩
        · intro c hc; simp [(Finset.mem_sdiff.mp hc).2]
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFS, hScard, hf]
          have : a' ≤ a := min_le_left a (h - 2)
          omega
      · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
        have hdisj : Disjoint R (Fset i) := by
          rw [Finset.disjoint_left]
          intro c hcR hcF
          exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard, hf]
        have : a' ≤ a := min_le_left a (h - 2)
        omega
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hf]
      have : a' ≤ a := min_le_left a (h - 2)
      congr 1; omega
    · intro R₁ hR₁ R₂ hR₂ hU
      have hdisj1 : Disjoint R₁ (Fset i) := by
        rw [Finset.disjoint_left]; intro c hc1 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hc1)).2 hcF
      have hdisj2 : Disjoint R₂ (Fset i) := by
        rw [Finset.disjoint_left]; intro c hc2 hcF
        exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hc2)).2 hcF
      have : (R₁ ∪ Fset i) \ Fset i = (R₂ ∪ Fset i) \ Fset i := congrArg (· \ Fset i) hU
      rwa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] at this
  -- Part (i)(a): `|A' i| = C(r - a + a', a' + 1)`
  have hAcard : ∀ i, (A' i).card = Nat.choose (r - a + a') (a' + 1) := by
    intro i
    dsimp [A']
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hSfam_card i]
    · intro S₁ S₂ heq
      exact Subtype.ext (hmkPt_inj i S₁.1 S₂.1 S₁.2 S₂.2 heq)
  -- Part (i)(b): `A' i` and `A' j` are disjoint for `i ≠ j`
  have hAdisj : ∀ i j, i ≠ j → Disjoint (A' i) (A' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨⟨S₁, hS₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨⟨S₂, hS₂⟩, _, heq⟩
    have hcard1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).2
    have hcard2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).2
    have hWeq : globalImg L G i S₁ = globalImg L G j S₂ := by
      have hsub := congrArg Subtype.val heq.symm
      dsimp [mkPt] at hsub
      exact Submodule.map_injective_of_injective eH.injective hsub
    have hdisjW := globalImg_disjoint_cross_group (k₁ := 1) (k₂ := 1) hr (by omega) hMR hij hcard1 hcard2
    rw [hWeq, inf_idem] at hdisjW
    have hdim := (thm1a_subspace_multiplicity hg hh ha hr (k := 1) le_rfl (by omega) hMR j).1 S₂ hcard2
    rw [hdisjW, finrank_bot] at hdim
    omega
  -- Part (ii)(a): `B' i` is nonempty
  have hBne : ∀ i, (B' i).Nonempty := by
    intro i
    have hle : a + d - (Fset i).card ≤ (Finset.univ \ Fset i).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hFcard i]
      have : a' ≤ a := min_le_left a (h - 2)
      omega
    rcases Finset.exists_subset_card_eq hle with ⟨R, hRsub, hRcard⟩
    have hdisj : Disjoint R (Fset i) := by
      rw [Finset.disjoint_left]; intro c hcR hcF
      exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
    let T := R ∪ Fset i
    have hTmem : T ∈ Tfam i := by
      simp only [Tfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard, hFcard i]
      have : a' ≤ a := min_le_left a (h - 2)
      omega
    exact ⟨mkHyp i T (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTmem).1).2,
      Finset.mem_image.mpr ⟨⟨T, hTmem⟩, Finset.mem_attach _ _, rfl⟩⟩
  -- Part (ii)(c): Cross-group avoidance: `i ≠ j → p ∈ A' j → π ∈ B' i → ¬ (p.1 ≤ π.1)`
  have havoid : ∀ i j, i ≠ j → ∀ p ∈ A' j, ∀ π ∈ B' i, ¬ (p.1 ≤ π.1) := by
    intro i j hij p hp π hπ hle
    rcases Finset.mem_image.mp hp with ⟨⟨S, hS⟩, _, rfl⟩
    rcases Finset.mem_image.mp hπ with ⟨⟨T, hT⟩, _, rfl⟩
    have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    have hWle : globalImg L G j S ≤ globalImg L G i T := by
      intro y hy
      have hy' : eH y ∈ (globalImg L G i T).map eH.toLinearMap := hle (Submodule.mem_map_of_mem hy)
      rcases Submodule.mem_map.mp hy' with ⟨z, hz, hzy⟩
      rw [eH.injective hzy] at hz
      exact hz
    have hdisjW := globalImg_disjoint_cross_group (k₁ := d) (k₂ := 1) hr (by omega) hMR hij hTcard hScard
    have hbot : globalImg L G j S = ⊥ := by
      rw [← inf_eq_right.mpr hWle, hdisjW]
    have hdim := (thm1a_subspace_multiplicity hg hh ha hr (k := 1) le_rfl (by omega) hMR j).1 S hScard
    rw [hbot, finrank_bot] at hdim
    omega
  -- Part (ii)(b): `B' i` and `B' j` are disjoint for `i ≠ j` (every `π ∈ B' i` meets `A' i` and avoids `A' j`)
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B' i) (B' j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro π hπi hπj
    rcases Finset.mem_image.mp hπi with ⟨⟨T, hT⟩, _, rfl⟩
    have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    have hFT := (Finset.mem_filter.mp hT).2
    -- Pick `S` with `Fset i ⊆ S ⊆ T` and `|S| = a + 1`
    have hle : a + 1 - (Fset i).card ≤ (T \ Fset i).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFT, hTcard, hFcard i]
      have : a' ≤ a := min_le_left a (h - 2)
      omega
    rcases Finset.exists_subset_card_eq hle with ⟨R, hRsub, hRcard⟩
    have hdisj : Disjoint R (Fset i) := by
      rw [Finset.disjoint_left]; intro c hcR hcF
      exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
    let S := R ∪ Fset i
    have hST : S ⊆ T := Finset.union_subset (fun c hc => (Finset.mem_sdiff.mp (hRsub hc)).1) hFT
    have hSmem : S ∈ Sfam i := by
      simp only [Sfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard, hFcard i]
      have : a' ≤ a := min_le_left a (h - 2)
      omega
    let p := mkPt i S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSmem).1).2
    have hp_mem : p ∈ A' i := Finset.mem_image.mpr ⟨⟨S, hSmem⟩, Finset.mem_attach _ _, rfl⟩
    have hp_le : p.1 ≤ (mkHyp i T hTcard).1 :=
      Submodule.map_mono (globalImg_mono L G i hST)
    exact havoid j i (Ne.symm hij) p hp_mem (mkHyp i T hTcard) hπj hp_le
  -- Part (iii): Intra-group incidence lower bound `S_i ≥ C(r - a - 1, h - 2) * C(r - a + a', a' + 1)`
  have hSi : ∀ i, ∑ π ∈ B' i, ((A' i).filter (fun p => p.1 ≤ π.1)).card ≥
      Nat.choose (r - a - 1) (h - 2) * Nat.choose (r - a + a') (a' + 1) := by
    intro i
    -- For each `π ∈ B' i`, let `pre(π) = {T ∈ Tfam i | mkHyp i T = π}`.
    -- Each `T ∈ pre(π)` contains `C(a' + h - 1, a' + 1)` subsets `S ∈ Sfam i` with `S ⊆ T`,
    -- and distinct `T₁, T₂ ∈ pre(π)` satisfy `|T₁ ∩ T₂| ≤ a - 1 < a + 1 = |S|`, so these subsets are disjoint!
    have hd_ge : ∀ π ∈ B' i,
        ((A' i).filter (fun p => p.1 ≤ π.1)).card ≥
        Nat.choose (a' + h - 1) (a' + 1) *
          ((Tfam i).attach.filter (fun T =>
            mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2 = π)).card := by
      intro π _
      let pre := (Tfam i).attach.filter (fun T =>
        mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2 = π)
      let subS : {T // T ∈ Tfam i} → Finset {S // S ∈ Sfam i} := fun T =>
        (Sfam i).attach.filter (fun S => S.1 ⊆ T.1)
      -- Each `subS T` has size `C(a' + h - 1, a' + 1)`
      have hsubS_card : ∀ T ∈ pre, (subS T).card = Nat.choose (a' + h - 1) (a' + 1) := by
        intro T _
        have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2
        have hFT := (Finset.mem_filter.mp T.2).2
        -- Bijection between `subS T` and `(T.1 \ Fset i).powersetCard (a' + 1)`
        have hcard_eq : (subS T).card = ((T.1 \ Fset i).powersetCard (a' + 1)).card := by
          have h1 : (subS T).card = ((Sfam i).filter (fun S => S ⊆ T.1)).card := by
            dsimp [subS]
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            congr 1
            ext S
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            tauto
          rw [h1]
          have himg : (Sfam i).filter (fun S => S ⊆ T.1) =
              ((T.1 \ Fset i).powersetCard (a' + 1)).image (fun R => R ∪ Fset i) := by
            ext S
            simp only [Sfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, Finset.mem_image]
            constructor
            · rintro ⟨⟨hScard, hFS⟩, hST⟩
              refine ⟨S \ Fset i, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hFS⟩
              · intro c hc
                exact Finset.mem_sdiff.mpr ⟨hST (Finset.mem_sdiff.mp hc).1, (Finset.mem_sdiff.mp hc).2⟩
              · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFS, hScard, hFcard i]
                have : a' ≤ a := min_le_left a (h - 2)
                omega
            · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
              have hdisj : Disjoint R (Fset i) := by
                rw [Finset.disjoint_left]; intro c hcR hcF
                exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
              refine ⟨⟨?_, Finset.subset_union_right⟩,
                Finset.union_subset (fun c hc => (Finset.mem_sdiff.mp (hRsub hc)).1) hFT⟩
              rw [Finset.card_union_of_disjoint hdisj, hRcard, hFcard i]
              have : a' ≤ a := min_le_left a (h - 2)
              omega
          rw [himg, Finset.card_image_of_injOn]
          intro R₁ hR₁ R₂ hR₂ hU
          have hdisj1 : Disjoint R₁ (Fset i) := by
            rw [Finset.disjoint_left]; intro c hc1 hcF
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hc1)).2 hcF
          have hdisj2 : Disjoint R₂ (Fset i) := by
            rw [Finset.disjoint_left]; intro c hc2 hcF
            exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hc2)).2 hcF
          have : (R₁ ∪ Fset i) \ Fset i = (R₂ ∪ Fset i) \ Fset i := congrArg (· \ Fset i) hU
          rwa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] at this
        rw [hcard_eq, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hFT,
          hTcard, hFcard i]
        have : a' ≤ a := min_le_left a (h - 2)
        congr 1; omega
      -- Distinct `T₁, T₂ ∈ pre` have disjoint `subS T₁`, `subS T₂`
      have hsubS_disj : Set.PairwiseDisjoint (pre : Set {T // T ∈ Tfam i}) subS := by
        intro T₁ hT₁ T₂ hT₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        have hS1' : S.1 ⊆ T₁.1 := (Finset.mem_filter.mp hS1).2
        have hS2' : S.1 ⊆ T₂.1 := (Finset.mem_filter.mp hS2).2
        have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
        have hT1card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T₁.2).1).2
        have hT2card := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T₂.2).1).2
        have hπ1 := (Finset.mem_filter.mp hT₁).2
        have hπ2 := (Finset.mem_filter.mp hT₂).2
        have hWeq : globalImg L G i T₁.1 = globalImg L G i T₂.1 := by
          have hsub := congrArg Subtype.val (hπ1.trans hπ2.symm)
          dsimp [mkHyp] at hsub
          exact Submodule.map_injective_of_injective eH.injective hsub
        have hmult := (thm1a_subspace_multiplicity hg hh ha hr (k := d) (by omega) le_rfl hMR i).2
          T₁.1 T₂.1 hT1card hT2card (fun h => hne (Subtype.ext h)) hWeq
        have hSle := Finset.card_le_card (Finset.subset_inter hS1' hS2')
        omega
      -- Map `pre.biUnion subS` injectively into `(A' i).filter (fun p => p.1 ≤ π.1)`
      let U := pre.biUnion subS
      have hUcard : U.card = Nat.choose (a' + h - 1) (a' + 1) * pre.card := by
        rw [Finset.card_biUnion hsubS_disj, Finset.sum_congr rfl hsubS_card, Finset.sum_const,
          smul_eq_mul, mul_comm]
      rw [← hUcard]
      let fPt : {S // S ∈ Sfam i} → PGPoint d F :=
        fun S => mkPt i S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      have hfPt_inj : Function.Injective fPt := fun S₁ S₂ heq =>
        Subtype.ext (hmkPt_inj i S₁.1 S₂.1 S₁.2 S₂.2 heq)
      rw [← Finset.card_image_of_injective U hfPt_inj]
      apply Finset.card_le_card
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨S, hSU, rfl⟩
      rcases Finset.mem_biUnion.mp hSU with ⟨T, hTpre, hST⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨S, Finset.mem_attach _ _, rfl⟩, ?_⟩
      have hπT := (Finset.mem_filter.mp hTpre).2
      rw [← hπT]
      exact Submodule.map_mono (globalImg_mono L G i (Finset.mem_filter.mp hST).2)
    -- Sum `hd_ge` over `π ∈ B' i`
    have hsum_pre : ∑ π ∈ B' i, ((Tfam i).attach.filter (fun T =>
        mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2 = π)).card =
        (Tfam i).card := by
      rw [← Finset.card_biUnion]
      · rw [← Finset.card_attach (s := Tfam i)]
        congr 1
        ext T
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and, and_true]
        constructor
        · intro _; exact trivial
        · intro _
          exact ⟨mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2,
            Finset.mem_image.mpr ⟨T, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · intro π₁ _ π₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    -- Cardinality of `Tfam i` = `C(r - a + a', a' + h - 1)`
    have hTfam_card : (Tfam i).card = Nat.choose (r - a + a') (a' + h - 1) := by
      have heq : Tfam i = ((Finset.univ \ Fset i).powersetCard (a' + h - 1)).image (fun R => R ∪ Fset i) := by
        ext T
        simp only [Tfam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hTcard, hFT⟩
          refine ⟨T \ Fset i, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hFT⟩
          · intro c hc; simp [(Finset.mem_sdiff.mp hc).2]
          · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFT, hTcard, hFcard i]
            have : a' ≤ a := min_le_left a (h - 2)
            omega
        · rintro ⟨R, ⟨hRsub, hRcard⟩, rfl⟩
          have hdisj : Disjoint R (Fset i) := by
            rw [Finset.disjoint_left]; intro c hcR hcF
            exact (Finset.mem_sdiff.mp (hRsub hcR)).2 hcF
          refine ⟨?_, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hRcard, hFcard i]
          have : a' ≤ a := min_le_left a (h - 2)
          omega
      rw [heq, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin, hFcard i]
        have : a' ≤ a := min_le_left a (h - 2)
        congr 1; omega
      · intro R₁ hR₁ R₂ hR₂ hU
        have hdisj1 : Disjoint R₁ (Fset i) := by
          rw [Finset.disjoint_left]; intro c hc1 hcF
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₁).1 hc1)).2 hcF
        have hdisj2 : Disjoint R₂ (Fset i) := by
          rw [Finset.disjoint_left]; intro c hc2 hcF
          exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hR₂).1 hc2)).2 hcF
        have : (R₁ ∪ Fset i) \ Fset i = (R₂ ∪ Fset i) \ Fset i := congrArg (· \ Fset i) hU
        rwa [Finset.union_sdiff_cancel_right hdisj1, Finset.union_sdiff_cancel_right hdisj2] at this
    -- Binomial identity: `C(a' + h - 1, a' + 1) * C(r', a' + h - 1) = C(r' - a' - 1, h - 2) * C(r', a' + 1)`
    have hbinom : Nat.choose (a' + h - 1) (a' + 1) * Nat.choose (r - a + a') (a' + h - 1) =
        Nat.choose (r - a - 1) (h - 2) * Nat.choose (r - a + a') (a' + 1) := by
      have hle1 : a' + 1 ≤ a' + h - 1 := by omega
      have hle2 : a' + h - 1 ≤ r - a + a' := by omega
      have hsub1 : (r - a + a') - (a' + 1) = r - a - 1 := by omega
      have hsub2 : (a' + h - 1) - (a' + 1) = h - 2 := by omega
      have h1 := Nat.choose_mul (n := r - a + a') (k := a' + h - 1) (s := a' + 1) hle1
      rw [hsub1, hsub2, mul_comm (Nat.choose (r - a + a') (a' + h - 1)), mul_comm (Nat.choose (r - a + a') (a' + 1))] at h1
      exact h1
    calc ∑ π ∈ B' i, ((A' i).filter (fun p => p.1 ≤ π.1)).card
        ≥ ∑ π ∈ B' i, Nat.choose (a' + h - 1) (a' + 1) *
            ((Tfam i).attach.filter (fun T =>
              mkHyp i T.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp T.2).1).2 = π)).card :=
          Finset.sum_le_sum hd_ge
      _ = Nat.choose (a' + h - 1) (a' + 1) * (Tfam i).card := by
          rw [← Finset.mul_sum, hsum_pre]
      _ = Nat.choose (r - a - 1) (h - 2) * Nat.choose (r - a + a') (a' + 1) := by
          rw [hTfam_card, hbinom]
  exact ⟨hAcard, hAdisj, hBne, hBdisj, havoid, hSi⟩

end SubspaceMultiplicity

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
