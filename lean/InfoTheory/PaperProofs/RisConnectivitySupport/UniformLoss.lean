import InfoTheory.PaperProofs.RisConnectivitySupport.DerivativeBound

/-!
# Theorem 1: Uniform Capacity-Loss Bounds from Vertex Cuts

Proves Theorem 1 (`thm:loss`):
1. Uniform upper bound `L(P) ≤ K + δ * log(1 + P * ‖F‖² * ‖G‖²)` for both binary and continuous
   tuning (`theorem1_upper_bound_bin`, `theorem1_upper_bound_cont`).
2. Matching lower bound `L(P) ≥ δ * log(1 + P) - K` for a single fixed link triple `(H0, F, G)`
   with `‖F‖ * ‖G‖ ≤ 1`, valid uniformly for all `P > 0` (`theorem1_lower_bound_cont`,
   `theorem1_lower_bound_bin`).
3. Unbounded-link dichotomy: at any fixed `P > 0`, the supremum of loss over all `(H0, F, G)` is
   finite if and only if `G` is `d`-vertex-connected (`theorem1_unbounded_iff_d_connected_cont`,
   `theorem1_unbounded_iff_d_connected_bin`).
-/

namespace InfoTheory.PaperProofs.RisConnectivity

open Matrix Complex SimpleGraph MvPolynomial
open scoped BigOperators ComplexOrder

attribute [local instance] Complex.partialOrder

/-! ### Part 1: Cauchy–Binet for `det(I_M + Jᴴ J)` -/

/-- Expansion of `det (1 + A)` as the sum of all principal minors of `A`. -/
lemma det_one_add {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (1 + A).det =
      ∑ T : Finset (Fin M),
        (A.submatrix (fun k : Fin T.card => (T.orderIsoOfFin rfl k).1)
          (fun k : Fin T.card => (T.orderIsoOfFin rfl k).1)).det := by
  classical
  -- Prove by induction on a finset `U` of columns where columns in `U` are `1 + A` and
  -- columns outside `U` are `A`: wait — even cleaner, expand `Matrix.det_apply`!
  -- Actually, `det (1 + A) = ∑ σ, sign σ • ∏ j, ((if σ j = j then 1 else 0) + A (σ j) j)`.
  -- Expand the product over `j` using `Finset.prod_add`: choose subset `S` of `j` where we pick
  -- `(if σ j = j then 1 else 0)` and on `T = Sᶜ` we pick `A (σ j) j`!
  -- The `S`-product is `1` iff `∀ j ∈ S, σ j = j`, and `0` otherwise!
  rw [Matrix.det_apply]
  have hprod_expand : ∀ σ : Equiv.Perm (Fin M),
      ∏ j : Fin M, (1 + A) (σ j) j =
        ∑ T : Finset (Fin M),
          (if ∀ j ∉ T, σ j = j then ∏ j ∈ T, A (σ j) j else 0) := by
    intro σ
    have hadd : ∀ j : Fin M, (1 + A) (σ j) j = A (σ j) j + (1 : Matrix (Fin M) (Fin M) ℂ) (σ j) j := by
      intro j; simp [add_comm]
    simp_rw [hadd]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hfix : ∀ j ∉ T, σ j = j
    · rw [if_pos hfix]
      have h1 : ∏ j ∈ Finset.univ \ T, (1 : Matrix (Fin M) (Fin M) ℂ) (σ j) j = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hnt : j ∉ T := (Finset.mem_sdiff.mp hj).2
        simp [Matrix.one_apply, hfix j hnt]
      rw [h1, mul_one]
    · rw [if_neg hfix]
      push Not at hfix
      obtain ⟨j₀, hj₀_nt, hj₀_ne⟩ := hfix
      have h0 : ∏ j ∈ Finset.univ \ T, (1 : Matrix (Fin M) (Fin M) ℂ) (σ j) j = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀_nt⟩) ?_
        simp [Matrix.one_apply, hj₀_ne]
      rw [h0, mul_zero]
  simp_rw [hprod_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  -- Biject `{σ : Perm (Fin M) | ∀ j ∉ T, σ j = j}` with `Perm (Fin T.card)` via `T.orderIsoOfFin rfl`!
  let eT : Fin T.card ≃o T := T.orderIsoOfFin rfl
  have heT_symm : ∀ (k : Fin T.card) (h : (eT k).1 ∈ T), eT.symm ⟨(eT k).1, h⟩ = k := fun k h => by
    have : (⟨(eT k).1, h⟩ : T) = eT k := Subtype.ext rfl
    rw [this, OrderIso.symm_apply_apply]
  have heT_apply : ∀ j (hj : j ∈ T), (eT (eT.symm ⟨j, hj⟩)).1 = j := fun j hj =>
    congrArg Subtype.val (OrderIso.apply_symm_apply eT ⟨j, hj⟩)
  let extPerm : Equiv.Perm (Fin T.card) → Equiv.Perm (Fin M) := fun τ =>
    { toFun := fun j => if hj : j ∈ T then (eT (τ (eT.symm ⟨j, hj⟩))).1 else j
      invFun := fun j => if hj : j ∈ T then (eT (τ.symm (eT.symm ⟨j, hj⟩))).1 else j
      left_inv := fun j => by
        dsimp only
        by_cases hj : j ∈ T
        · rw [dif_pos hj, dif_pos (eT _).2, heT_symm _ _, Equiv.symm_apply_apply, heT_apply]
        · rw [dif_neg hj, dif_neg hj]
      right_inv := fun j => by
        dsimp only
        by_cases hj : j ∈ T
        · rw [dif_pos hj, dif_pos (eT _).2, heT_symm _ _, Equiv.apply_symm_apply, heT_apply]
        · rw [dif_neg hj, dif_neg hj] }
  have hext_hom : ∀ τ₁ τ₂ : Equiv.Perm (Fin T.card), extPerm (τ₁ * τ₂) = extPerm τ₁ * extPerm τ₂ := by
    intro τ₁ τ₂
    refine Equiv.ext fun j => ?_
    change (if hj : j ∈ T then (eT ((τ₁ * τ₂) (eT.symm ⟨j, hj⟩))).1 else j) =
      if hj : (if hj' : j ∈ T then (eT (τ₂ (eT.symm ⟨j, hj'⟩))).1 else j) ∈ T then
        (eT (τ₁ (eT.symm ⟨_, hj⟩))).1 else _
    by_cases hj : j ∈ T
    · simp only [dif_pos hj, (eT _).2, heT_symm _ _]; rfl
    · simp only [dif_neg hj, extPerm, Equiv.coe_fn_mk]
  let extHom : Equiv.Perm (Fin T.card) →* Equiv.Perm (Fin M) :=
    { toFun := extPerm
      map_one' := Equiv.ext fun j => by
        change (if hj : j ∈ T then (eT ((1 : Equiv.Perm (Fin T.card)) (eT.symm ⟨j, hj⟩))).1 else j) = j
        by_cases hj : j ∈ T
        · rw [dif_pos hj, Equiv.Perm.one_apply, heT_apply]
        · rw [dif_neg hj]
      map_mul' := hext_hom }
  have hsign : ∀ τ : Equiv.Perm (Fin T.card), Equiv.Perm.sign (extHom τ) = Equiv.Perm.sign τ := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on with
    | one => rw [map_one, map_one, map_one]
    | swap_mul τ a b hab ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      have hsw : extHom (Equiv.swap a b) = Equiv.swap (eT a).1 (eT b).1 := by
        refine Equiv.ext fun j => ?_
        change (if hj : j ∈ T then (eT (Equiv.swap a b (eT.symm ⟨j, hj⟩))).1 else j) =
          Equiv.swap (eT a).1 (eT b).1 j
        by_cases hj : j ∈ T
        · rw [dif_pos hj]
          by_cases ha : j = (eT a).1
          · subst ha
            have h1 : eT.symm ⟨(eT a).1, hj⟩ = a := heT_symm a hj
            rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hb : j = (eT b).1
            · subst hb
              have h1 : eT.symm ⟨(eT b).1, hj⟩ = b := heT_symm b hj
              rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have hna : eT.symm ⟨j, hj⟩ ≠ a := fun h => ha (by
                have := congrArg (fun x => (eT x).1) h; simpa [heT_apply] using this)
              have hnb : eT.symm ⟨j, hj⟩ ≠ b := fun h => hb (by
                have := congrArg (fun x => (eT x).1) h; simpa [heT_apply] using this)
              rw [Equiv.swap_apply_of_ne_of_ne hna hnb, Equiv.swap_apply_of_ne_of_ne ha hb, heT_apply]
        · rw [dif_neg hj]
          have ha : j ≠ (eT a).1 := fun h => hj (h ▸ (eT a).2)
          have hb : j ≠ (eT b).1 := fun h => hj (h ▸ (eT b).2)
          rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap]
      intro h
      exact hab (eT.injective (Subtype.ext h))
  rw [Matrix.det_apply]
  have hterm0 : ∀ σ : Equiv.Perm (Fin M),
      (Equiv.Perm.sign σ : ℤˣ) • (if ∀ j ∉ T, σ j = j then ∏ j ∈ T, A (σ j) j else 0) =
      if ∀ j ∉ T, σ j = j then (Equiv.Perm.sign σ : ℤˣ) • ∏ j ∈ T, A (σ j) j else 0 := by
    intro σ; split_ifs <;> simp
  simp_rw [hterm0]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun σ hσ =>
    let hfix := (Finset.mem_filter.mp hσ).2
    { toFun := fun k => eT.symm ⟨σ (eT k).1, by
        by_contra hnt
        have h1 := hfix (σ (eT k).1) hnt
        have h2 := σ.injective h1
        exact hnt (h2.symm ▸ (eT k).2)⟩
      invFun := fun k => eT.symm ⟨σ.symm (eT k).1, by
        by_contra hnt
        have h1 := hfix (σ.symm (eT k).1) hnt
        have h2 : (eT k).1 = σ.symm (eT k).1 := by simpa using h1
        exact hnt (h2 ▸ (eT k).2)⟩
      left_inv := fun k => by simp [heT_apply, heT_symm]
      right_inv := fun k => by simp [heT_apply, heT_symm] }) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hfix1 := (Finset.mem_filter.mp hσ₁).2
    have hfix2 := (Finset.mem_filter.mp hσ₂).2
    refine Equiv.ext fun j => ?_
    by_cases hj : j ∈ T
    · have hk := congrArg (fun τ => (eT (τ (eT.symm ⟨j, hj⟩))).1) heq
      simpa [heT_apply] using hk
    · rw [hfix1 j hj, hfix2 j hj]
  · intro τ _
    refine ⟨extPerm τ, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      simp [extPerm, hj]
    · refine Equiv.ext fun k => ?_
      change eT.symm ⟨if hj : (eT k).1 ∈ T then (eT (τ (eT.symm ⟨(eT k).1, hj⟩))).1 else (eT k).1, _⟩ = τ k
      simp only [dif_pos (eT k).2, heT_symm _ _]
  · intro σ hσ
    have hfix := (Finset.mem_filter.mp hσ).2
    set τ : Equiv.Perm (Fin T.card) :=
      { toFun := fun k => eT.symm ⟨σ (eT k).1, by
          by_contra hnt
          have h1 := hfix (σ (eT k).1) hnt
          exact hnt ((σ.injective h1).symm ▸ (eT k).2)⟩
        invFun := fun k => eT.symm ⟨σ.symm (eT k).1, by
          by_contra hnt
          have h1 := hfix (σ.symm (eT k).1) hnt
          exact hnt ((by simpa using h1 : (eT k).1 = σ.symm (eT k).1) ▸ (eT k).2)⟩
        left_inv := fun k => by simp [heT_apply, heT_symm]
        right_inv := fun k => by simp [heT_apply, heT_symm] }
    have hσ_eq : σ = extPerm τ := by
      refine Equiv.ext fun j => ?_
      by_cases hj : j ∈ T
      · simp [extPerm, τ, hj, heT_apply]
      · simp [extPerm, hj, hfix j hj]
    rw [hσ_eq]
    have hs : Equiv.Perm.sign (extPerm τ) = Equiv.Perm.sign τ := hsign τ
    rw [hs]
    congr 1
    rw [← Finset.prod_coe_sort T]
    refine (Equiv.prod_comp eT.toEquiv _).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ => ?_
    change A (extPerm τ (eT k).1) (eT k).1 = A (eT (τ k)).1 (eT k).1
    simp only [extPerm, Equiv.coe_fn_mk, dif_pos (eT k).2, heT_symm _ _]

/-- Cauchy–Binet formula for `(X * Y).det` where `X` is `l × N_R` and `Y` is `N_R × l`. -/
lemma det_mul_cauchy_binet {l N_R : ℕ}
    (X : Matrix (Fin l) (Fin N_R) ℂ) (Y : Matrix (Fin N_R) (Fin l) ℂ) :
    (X * Y).det =
      ∑ S ∈ (Finset.univ : Finset (Fin N_R)).powersetCard l,
        (if h : S.card = l then
          (X.submatrix id (fun k : Fin l => (S.orderIsoOfFin h k).1)).det *
          (Y.submatrix (fun k : Fin l => (S.orderIsoOfFin h k).1) id).det
        else 0) := by
  classical
  -- Step 1: Expand `(X * Y).det = ∑ f : Fin l → Fin N_R, (∏ j, Y (f j) j) * (X.submatrix id f).det`.
  have h1 : (X * Y).det = ∑ f : Fin l → Fin N_R,
      (∏ j : Fin l, Y (f j) j) * (X.submatrix id f).det := by
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin l),
        ∏ j : Fin l, (X * Y) (σ j) j =
          ∑ f : Fin l → Fin N_R, ∏ j : Fin l, X (σ j) (f j) * Y (f j) j := by
      intro σ
      simp only [Matrix.mul_apply]
      rw [Fintype.prod_sum]
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, mul_comm (∏ j : Fin l, X (σ j) (f j)), mul_smul_comm]
    simp [Matrix.submatrix_apply]
  rw [h1]
  -- Step 2: Terms with non-injective `f` vanish because `X.submatrix id f` has duplicate columns!
  have hnoninj : ∀ f : Fin l → Fin N_R, ¬ Function.Injective f →
      (∏ j : Fin l, Y (f j) j) * (X.submatrix id f).det = 0 := by
    intro f hni
    rw [Function.Injective] at hni
    push Not at hni
    obtain ⟨j₁, j₂, hfeq, hjne⟩ := hni
    have hdet0 : (X.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hjne (fun i => by simp [hfeq])
    rw [hdet0, mul_zero]
  -- Group injective `f` by their image `S = Finset.univ.image f` (which has card `l`)!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin l → Fin N_R => Finset.univ.image f)
    (t := (Finset.univ : Finset (Fin N_R)).powerset) (fun f _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  -- Only `S` with `S.card = l` can have injective `f` with `image f = S`!
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin N_R)).powersetCard l)
    (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = l := (Finset.mem_powersetCard.mp hS).2
    rw [dif_pos hcard]
    let eS : Fin l ≃o S := S.orderIsoOfFin hcard
    -- Biject `{f | image f = S}` with `Equiv.Perm (Fin l)` via `τ ↦ fun j => (eS (τ j)).1`!
    rw [Matrix.det_apply (Y.submatrix (fun k : Fin l => (eS k).1) id), Finset.mul_sum]
    refine Finset.sum_bij (fun (f : Fin l → Fin N_R) hf =>
      let himg : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      have hinj : Function.Injective f := by
        have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset (Fin l)).card := by
          rw [himg, hcard, Finset.card_univ, Fintype.card_fin]
        intro a b hab
        exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hmem : ∀ j, f j ∈ S := fun j => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
      let g : Fin l → Fin l := fun j => eS.symm ⟨f j, hmem j⟩
      have hg_inj : Function.Injective g := fun a b hab =>
        hinj (congrArg Subtype.val (eS.symm.injective hab))
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      funext j
      have hk := congrArg (fun τ => (eS (τ j)).1) heq
      simpa using hk
    · intro τ _
      refine ⟨fun j => (eS (τ j)).1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact (eS (τ j)).2
        · intro hx
          refine ⟨τ.symm (eS.symm ⟨x, hx⟩), ?_⟩
          simp
      · refine Equiv.ext fun j => ?_; simp
    · intro f hf
      have himg : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      have hinj : Function.Injective f := by
        have hcard_img : (Finset.univ.image f).card = (Finset.univ : Finset (Fin l)).card := by
          rw [himg, hcard, Finset.card_univ, Fintype.card_fin]
        intro a b hab
        exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hmem : ∀ j, f j ∈ S := fun j => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
      let g : Fin l → Fin l := fun j => eS.symm ⟨f j, hmem j⟩
      have hg_inj : Function.Injective g := fun a b hab =>
        hinj (congrArg Subtype.val (eS.symm.injective hab))
      set τ : Equiv.Perm (Fin l) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hf_eq : f = (fun k : Fin l => (eS k).1) ∘ τ := by
        funext j; simp [τ, g]
      have hdet_X : (X.submatrix id f).det =
          (Equiv.Perm.sign τ : ℤˣ) • (X.submatrix id (fun k : Fin l => (eS k).1)).det := by
        rw [hf_eq]
        change ((X.submatrix id (fun k : Fin l => (eS k).1)).submatrix id τ).det = _
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
          Matrix.det_transpose, Units.smul_def, zsmul_eq_mul]
      rw [hdet_X, mul_smul_comm, mul_comm (∏ j : Fin l, Y (f j) j), ← mul_smul_comm]
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [hf_eq]
  · intro S _ hSnot
    refine Finset.sum_eq_zero fun f hf => ?_
    have himg : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
    have hcard_ne : S.card ≠ l := fun h =>
      hSnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
    apply hnoninj f
    intro hinj
    apply hcard_ne
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Squared modulus of the `(S, T)` minor of `J` (zero if `S.card ≠ T.card`). -/
noncomputable def minorDetSq {N_R M : ℕ} (J : Matrix (Fin N_R) (Fin M) ℂ)
    (S : Finset (Fin N_R)) (T : Finset (Fin M)) : ℝ :=
  if h : S.card = T.card then
    ‖(J.submatrix (fun k : Fin T.card => (S.orderIsoOfFin h k).1)
      (fun k : Fin T.card => (T.orderIsoOfFin rfl k).1)).det‖ ^ 2
  else 0

/-- Cauchy–Binet for `Re det(I_M + Jᴴ J)`: equals the sum of squared moduli of all minors. -/
lemma det_one_add_conjTranspose_mul_re {N_R M : ℕ} (J : Matrix (Fin N_R) (Fin M) ℂ) :
    ((1 + Jᴴ * J).det).re =
      ∑ T : Finset (Fin M), ∑ S : Finset (Fin N_R), minorDetSq J S T := by
  classical
  rw [det_one_add (Jᴴ * J), Complex.re_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  let eT : Fin T.card → Fin M := fun k => (T.orderIsoOfFin rfl k).1
  have hsub : (Jᴴ * J).submatrix eT eT = (J.submatrix id eT)ᴴ * (J.submatrix id eT) := by
    ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsub, det_mul_cauchy_binet, Complex.re_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Fin N_R)).powersetCard T.card,
        (if h : S.card = T.card then
          ((J.submatrix id eT)ᴴ.submatrix id fun k => (S.orderIsoOfFin h k).1).det *
          ((J.submatrix id eT).submatrix (fun k => (S.orderIsoOfFin h k).1) id).det
        else 0).re
      = ∑ S ∈ (Finset.univ : Finset (Fin N_R)).powersetCard T.card, minorDetSq J S T := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcard : S.card = T.card := (Finset.mem_powersetCard.mp hS).2
        rw [dif_pos hcard]
        unfold minorDetSq
        rw [dif_pos hcard]
        let eS : Fin T.card → Fin N_R := fun k => (S.orderIsoOfFin hcard k).1
        have hconj : ((J.submatrix id eT)ᴴ.submatrix id eS) = (J.submatrix eS eT)ᴴ := by
          ext i j; simp [Matrix.conjTranspose_apply]
        have hsub2 : (J.submatrix id eT).submatrix eS id = J.submatrix eS eT := by
          ext i j; rfl
        rw [hconj, hsub2, Matrix.det_conjTranspose, star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ∑ S : Finset (Fin N_R), minorDetSq J S T := by
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
        unfold minorDetSq
        have hne : S.card ≠ T.card := fun h =>
          hSnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
        rw [dif_neg hne]

lemma one_le_det_one_add_conjTranspose_mul_re {N_R M : ℕ} (J : Matrix (Fin N_R) (Fin M) ℂ) :
    1 ≤ ((1 + Jᴴ * J).det).re := by
  rw [det_one_add_conjTranspose_mul_re]
  have hterm : minorDetSq J ∅ ∅ = 1 := by
    unfold minorDetSq
    have h0 : (∅ : Finset (Fin N_R)).card = (∅ : Finset (Fin M)).card := rfl
    rw [dif_pos h0]
    simp
  have h1 : minorDetSq J ∅ ∅ ≤ ∑ S : Finset (Fin N_R), minorDetSq J S ∅ :=
    Finset.single_le_sum (f := fun S => minorDetSq J S ∅)
      (fun S _ => by unfold minorDetSq; split_ifs <;> positivity) (Finset.mem_univ ∅)
  have h2 : ∑ S : Finset (Fin N_R), minorDetSq J S ∅ ≤
      ∑ T : Finset (Fin M), ∑ S : Finset (Fin N_R), minorDetSq J S T :=
    Finset.single_le_sum (f := fun T => ∑ S : Finset (Fin N_R), minorDetSq J S T)
      (fun T _ => Finset.sum_nonneg fun S _ => by unfold minorDetSq; split_ifs <;> positivity)
      (Finset.mem_univ ∅)
  linarith

lemma minorDetSq_le_det_one_add {N_R M : ℕ} (J : Matrix (Fin N_R) (Fin M) ℂ)
    (S : Finset (Fin N_R)) (T : Finset (Fin M)) :
    minorDetSq J S T ≤ ((1 + Jᴴ * J).det).re := by
  rw [det_one_add_conjTranspose_mul_re]
  have h1 : minorDetSq J S T ≤ ∑ S' : Finset (Fin N_R), minorDetSq J S' T :=
    Finset.single_le_sum (f := fun S' => minorDetSq J S' T)
      (fun S' _ => by unfold minorDetSq; split_ifs <;> positivity) (Finset.mem_univ S)
  have h2 : ∑ S' : Finset (Fin N_R), minorDetSq J S' T ≤
      ∑ T' : Finset (Fin M), ∑ S' : Finset (Fin N_R), minorDetSq J S' T' :=
    Finset.single_le_sum (f := fun T' => ∑ S' : Finset (Fin N_R), minorDetSq J S' T')
      (fun T' _ => Finset.sum_nonneg fun S' _ => by unfold minorDetSq; split_ifs <;> positivity)
      (Finset.mem_univ T)
  exact le_trans h1 h2

/-! ### Part 2: PSD square root `Q^{1/2}` and norm/determinant identities -/

/-- Spectral square root of a PSD matrix `Q` with `Re tr(Q) ≤ P`:
`Q_sqrtᴴ = Q_sqrt`, `Q_sqrt * Q_sqrt = Q`, and `opNorm Q_sqrt ≤ √P`. -/
lemma exists_psd_sqrt {N_R : ℕ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ} {P : ℝ}
    (hQ : Q.PosSemidef) (hP : (Q.trace).re ≤ P) (hP0 : 0 ≤ P) :
    ∃ Q_sqrt : Matrix (Fin N_R) (Fin N_R) ℂ,
      Q_sqrtᴴ = Q_sqrt ∧ Q_sqrt * Q_sqrt = Q ∧ opNorm Q_sqrt ≤ Real.sqrt P := by
  have hH : Q.IsHermitian := hQ.isHermitian
  let U : Matrix (Fin N_R) (Fin N_R) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N_R) (Fin N_R) ℂ)
  let d_sqrt : Fin N_R → ℂ := fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)
  let Q_sqrt : Matrix (Fin N_R) (Fin N_R) ℂ := U * Matrix.diagonal d_sqrt * Uᴴ
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    have := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using this
  have heig_nonneg : ∀ i : Fin N_R, 0 ≤ hH.eigenvalues i := fun i => hQ.eigenvalues_nonneg i
  have hQ_sqrt_herm : Q_sqrtᴴ = Q_sqrt := by
    have hd_star : star d_sqrt = d_sqrt := by ext i; simp [d_sqrt]
    dsimp only [Q_sqrt]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, hd_star, Matrix.mul_assoc]
  have hQ_sqrt_sq : Q_sqrt * Q_sqrt = Q := by
    have hdiag : Matrix.diagonal d_sqrt * Matrix.diagonal d_sqrt =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      simp only [d_sqrt, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      exact_mod_cast Real.mul_self_sqrt (heig_nonneg i)
    calc Q_sqrt * Q_sqrt
        = U * Matrix.diagonal d_sqrt * (Uᴴ * U) * Matrix.diagonal d_sqrt * Uᴴ := by
          simp only [Q_sqrt, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d_sqrt * Matrix.diagonal d_sqrt) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hdiag, ← hspec]
  -- Trace of `Q` equals `∑ i, hH.eigenvalues i`, so each eigenvalue `≤ P`!
  have htr : (Q.trace).re = ∑ i : Fin N_R, hH.eigenvalues i := by
    have htr_c : Q.trace = ∑ i : Fin N_R, (hH.eigenvalues i : ℂ) := by
      calc Q.trace = (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ).trace :=
            congrArg Matrix.trace hspec
        _ = (Uᴴ * U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = ∑ i : Fin N_R, (hH.eigenvalues i : ℂ) := by
            rw [hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
            simp [RCLike.ofReal_eq_complex_ofReal]
    rw [htr_c, Complex.re_sum]
    simp
  have heig_le : ∀ i : Fin N_R, hH.eigenvalues i ≤ P := by
    intro i
    have hle : hH.eigenvalues i ≤ ∑ j : Fin N_R, hH.eigenvalues j :=
      Finset.single_le_sum (fun j _ => heig_nonneg j) (Finset.mem_univ i)
    linarith
  have hop : opNorm Q_sqrt ≤ Real.sqrt P := by
    rw [opNorm_le_iff _ (Real.sqrt_nonneg P)]
    intro v
    -- `‖Q_sqrt v‖² = ‖U D Uᴴ v‖² = ∑ i, λ_i * ‖(Uᴴ v)_i‖² ≤ P * ‖Uᴴ v‖² = P * ‖v‖²`!
    have hnorm_U : ∀ w : EuclideanSpace ℂ (Fin N_R), ‖U.toEuclideanLin w‖ = ‖w‖ := by
      intro w
      have h1 : inner ℂ (U.toEuclideanLin w) (U.toEuclideanLin w) = inner ℂ w w := by
        rw [inner_toEuclideanLin]
        have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin w) = w := by
          ext j
          have ha := congrFun (toEuclideanLin_ofLp Uᴴ (U.toEuclideanLin w)) j
          have hb := toEuclideanLin_ofLp U w
          have hc := congrFun (congrArg (fun M => M.mulVec w.ofLp) hU_mul) j
          rw [ha, hb, Matrix.mulVec_mulVec]
          simpa using hc
        rw [hmul]
      have h2 := congrArg Complex.re h1
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re] at h2
      nlinarith [norm_nonneg (U.toEuclideanLin w), norm_nonneg w]
    have hnorm_Uh : ∀ w : EuclideanSpace ℂ (Fin N_R), ‖Uᴴ.toEuclideanLin w‖ = ‖w‖ := by
      intro w
      have h1 : inner ℂ (Uᴴ.toEuclideanLin w) (Uᴴ.toEuclideanLin w) = inner ℂ w w := by
        rw [inner_toEuclideanLin, conjTranspose_conjTranspose]
        have hmul : U.toEuclideanLin (Uᴴ.toEuclideanLin w) = w := by
          ext j
          have ha := congrFun (toEuclideanLin_ofLp U (Uᴴ.toEuclideanLin w)) j
          have hb := toEuclideanLin_ofLp Uᴴ w
          have hc := congrFun (congrArg (fun M => M.mulVec w.ofLp) hU_mul') j
          rw [ha, hb, Matrix.mulVec_mulVec]
          simpa using hc
        rw [hmul]
      have h2 := congrArg Complex.re h1
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
        ← Complex.ofReal_pow, Complex.ofReal_re] at h2
      nlinarith [norm_nonneg (Uᴴ.toEuclideanLin w), norm_nonneg w]
    set w := Uᴴ.toEuclideanLin v
    have hQ_v : Q_sqrt.toEuclideanLin v = U.toEuclideanLin ((Matrix.diagonal d_sqrt).toEuclideanLin w) := by
      ext j
      simp only [Q_sqrt, w, toEuclideanLin_ofLp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hQ_v, hnorm_U]
    have hsq : ‖(Matrix.diagonal d_sqrt).toEuclideanLin w‖ ^ 2 ≤ P * ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : ((Matrix.diagonal d_sqrt).toEuclideanLin w).ofLp i =
          (Real.sqrt (hH.eigenvalues i) : ℂ) * w.ofLp i := by
        have := congrFun (toEuclideanLin_ofLp (Matrix.diagonal d_sqrt) w) i
        simpa [Matrix.mulVec_diagonal, d_sqrt] using this
      rw [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (heig_nonneg i)]
      exact mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)
    rw [hnorm_Uh] at hsq
    have hrhs : (Real.sqrt P * ‖v‖) ^ 2 = P * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP0]
    nlinarith [norm_nonneg ((Matrix.diagonal d_sqrt).toEuclideanLin w),
      mul_nonneg (Real.sqrt_nonneg P) (norm_nonneg v)]
  exact ⟨Q_sqrt, hQ_sqrt_herm, hQ_sqrt_sq, hop⟩

/-- Rewriting `effChannel H0 F Gmat B` in terms of `resolvent B`. -/
lemma effChannel_eq_resolvent {N M N_R : ℕ}
    (H0 : Matrix (Fin N_R) (Fin M) ℂ)
    (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℝ) :
    effChannel H0 F Gmat B = (H0 - F * Gmat) + ((2 : ℂ) • F) * resolvent B * Gmat := by
  ext i j
  simp only [effChannel, scattering, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ x : Fin N, ∑ y : Fin N, F i y * (if y = x then (1 : ℂ) else 0) * Gmat x j =
      ∑ x : Fin N, F i x * Gmat x j := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : ∑ x : Fin N, ∑ y : Fin N, F i y * (2 * resolvent B y x) * Gmat x j =
      ∑ x : Fin N, ∑ y : Fin N, 2 * F i y * resolvent B y x * Gmat x j := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h2]; ring

/-! ### Part 3: Derivative bound on minors of `det(A + L Z W)` -/

/-- Entrywise norm bound `‖A i j‖ ≤ opNorm A`. -/
lemma norm_entry_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    ‖A i j‖ ≤ opNorm A := by
  let ej : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
  have hej_norm : ‖ej‖ = 1 := by
    simp [ej, EuclideanSpace.norm_eq]
  have happly := opNorm_apply_le A ej
  rw [hej_norm, mul_one] at happly
  have hi : (A.toEuclideanLin ej).ofLp i = A i j := by
    simpa [ej, Matrix.mulVec, dotProduct, Pi.single_apply] using
      congrFun (toEuclideanLin_ofLp A ej) i
  calc ‖A i j‖ = ‖(A.toEuclideanLin ej).ofLp i‖ := by rw [hi]
    _ ≤ ‖A.toEuclideanLin ej‖ := PiLp.norm_apply_le (A.toEuclideanLin ej) i
    _ ≤ opNorm A := happly

/-- Convert `pderivMulti α P` into `foldr pderiv` over a list of length `multiOrder α`. -/
lemma exists_list_pderivMulti {N : ℕ} (α : Fin N × Fin N → ℕ) :
    ∃ vars : List (Fin N × Fin N), vars.length = multiOrder α ∧
      ∀ P : MvPolynomial (Fin N × Fin N) ℂ,
        pderivMulti α P = vars.foldr (fun v Q => MvPolynomial.pderiv v Q) P := by
  suffices ∀ (k : ℕ) (α : Fin N × Fin N → ℕ), multiOrder α = k →
      ∃ vars : List (Fin N × Fin N), vars.length = k ∧
        ∀ P, pderivMulti α P = vars.foldr (fun v Q => MvPolynomial.pderiv v Q) P from
    this (multiOrder α) α rfl
  intro k
  induction k with
  | zero =>
    intro α hα
    have h0 : α = 0 := by
      funext rc
      have hle : α rc ≤ multiOrder α :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ rc)
      simp only [Pi.zero_apply]
      omega
    subst h0
    exact ⟨[], rfl, fun P => pderivMulti_zero P⟩
  | succ k ih =>
    intro α hα
    have hex : ∃ rc : Fin N × Fin N, 0 < α rc := by
      by_contra hall
      push Not at hall
      have h0 : multiOrder α = 0 := Finset.sum_eq_zero fun rc _ => Nat.eq_zero_of_le_zero (hall rc)
      omega
    obtain ⟨rc₀, hpos⟩ := hex
    let α' : Fin N × Fin N → ℕ := Function.update α rc₀ (α rc₀ - 1)
    have hα_upd : α = Function.update α' rc₀ (α' rc₀ + 1) := by
      ext rc
      by_cases hrc : rc = rc₀
      · subst hrc; simp [α']; omega
      · simp [α', hrc]
    have hord' : multiOrder α' = k := by
      have h1 : multiOrder α = multiOrder α' + 1 := by
        unfold multiOrder
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rc₀),
          ← Finset.add_sum_erase _ α' (Finset.mem_univ rc₀)]
        have hsum : ∑ x ∈ Finset.univ.erase rc₀, α x = ∑ x ∈ Finset.univ.erase rc₀, α' x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [α', (Finset.mem_erase.mp hx).1]
        rw [hsum]
        simp only [α', Function.update_self]
        omega
      omega
    obtain ⟨vars, hlen, hfold⟩ := ih α' hord'
    refine ⟨rc₀ :: vars, by simp [hlen], fun P => ?_⟩
    rw [hα_upd, pderivMulti_update_succ, hfold]
    rfl

/-- Generalized Laplace bound for a matrix `M` whose columns in `done` have entries bounded by `β`
and whose columns outside `done` agree with a matrix `B_mat` whose submatrices have det `≤ b`. -/
lemma norm_det_hybrid_le {l : ℕ} (M B_mat : Matrix (Fin l) (Fin l) ℂ)
    (done : Finset (Fin l)) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hdone : ∀ i (j : Fin l), j ∈ done → ‖M i j‖ ≤ β)
    (hother : ∀ i (j : Fin l), j ∉ done → M i j = B_mat i j)
    (hminor : ∀ (S_r S_c : Finset (Fin l)) (h : S_r.card = S_c.card),
      ‖(B_mat.submatrix (fun k : Fin S_c.card => (S_r.orderIsoOfFin h k).1)
        (fun k : Fin S_c.card => (S_c.orderIsoOfFin rfl k).1)).det‖ ≤ b) :
    ‖M.det‖ ≤ (2 ^ l * done.card.factorial : ℝ) * β ^ done.card * b := by
  classical
  -- Group `σ : Perm (Fin l)` by `S_r = done.image σ` (which has card `done.card`)!
  rw [Matrix.det_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin l) => done.image σ)
    (t := (Finset.univ : Finset (Fin l)).powersetCard done.card)
    (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_image_of_injective done σ.injective⟩)]
  calc ‖∑ S_r ∈ (Finset.univ : Finset (Fin l)).powersetCard done.card,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => done.image σ = S_r),
            (Equiv.Perm.sign σ : ℤˣ) • ∏ j : Fin l, M (σ j) j‖
      ≤ ∑ S_r ∈ (Finset.univ : Finset (Fin l)).powersetCard done.card,
          ‖∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => done.image σ = S_r),
            (Equiv.Perm.sign σ : ℤˣ) • ∏ j : Fin l, M (σ j) j‖ := norm_sum_le _ _
    _ ≤ ∑ _S_r ∈ (Finset.univ : Finset (Fin l)).powersetCard done.card,
          (done.card.factorial : ℝ) * β ^ done.card * b := by
        refine Finset.sum_le_sum fun S_r hS_r => ?_
        have hcard_r : S_r.card = done.card := (Finset.mem_powersetCard.mp hS_r).2
        let comp_c : Finset (Fin l) := Finset.univ \ done
        let comp_r : Finset (Fin l) := Finset.univ \ S_r
        have hcard_comp : comp_r.card = comp_c.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S_r),
            Finset.card_sdiff_of_subset (Finset.subset_univ done), hcard_r]
        -- Pick a fixed permutation `σ₀` mapping `done` to `S_r` (and hence `comp_c` to `comp_r`)!
        let e_c : Fin done.card ≃o done := done.orderIsoOfFin rfl
        let e_r : Fin done.card ≃o S_r := S_r.orderIsoOfFin hcard_r
        let e_cc : Fin comp_c.card ≃o comp_c := comp_c.orderIsoOfFin rfl
        let e_cr : Fin comp_c.card ≃o comp_r := comp_r.orderIsoOfFin hcard_comp
        let σ₀ : Equiv.Perm (Fin l) :=
          { toFun := fun j => if hj : j ∈ done then (e_r (e_c.symm ⟨j, hj⟩)).1
              else (e_cr (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1
            invFun := fun i => if hi : i ∈ S_r then (e_c (e_r.symm ⟨i, hi⟩)).1
              else (e_cc (e_cr.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).1
            left_inv := fun j => by
              by_cases hj : j ∈ done
              · simp [hj, (e_r _).2]
              · have hnt : (e_cr (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1 ∉ S_r :=
                  (Finset.mem_sdiff.mp (e_cr _).2).2
                simp [hj, hnt]
            right_inv := fun i => by
              by_cases hi : i ∈ S_r
              · simp [hi, (e_c _).2]
              · have hnt : (e_cc (e_cr.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)).1 ∉ done :=
                  (Finset.mem_sdiff.mp (e_cc _).2).2
                simp [hi, hnt] }
        -- Every `σ` with `done.image σ = S_r` factors uniquely as `σ = σ₀ * blockPerm(τ₁, τ₂)`
        -- where `τ₁ : Perm (Fin done.card)` acts on `done` and `τ₂ : Perm (Fin comp_c.card)` acts on `comp_c`!
        let blockPerm : Equiv.Perm (Fin done.card) → Equiv.Perm (Fin comp_c.card) → Equiv.Perm (Fin l) :=
          fun τ₁ τ₂ =>
            { toFun := fun j => if hj : j ∈ done then (e_c (τ₁ (e_c.symm ⟨j, hj⟩))).1
                else (e_cc (τ₂ (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1
              invFun := fun j => if hj : j ∈ done then (e_c (τ₁.symm (e_c.symm ⟨j, hj⟩))).1
                else (e_cc (τ₂.symm (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1
              left_inv := fun j => by
                by_cases hj : j ∈ done
                · simp [hj, (e_c _).2]
                · have hnt : (e_cc (τ₂ (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1 ∉ done :=
                    (Finset.mem_sdiff.mp (e_cc _).2).2
                  simp [hj, hnt]
              right_inv := fun j => by
                by_cases hj : j ∈ done
                · simp [hj, (e_c _).2]
                · have hnt : (e_cc (τ₂.symm (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1 ∉ done :=
                    (Finset.mem_sdiff.mp (e_cc _).2).2
                  simp [hj, hnt] }
        have hbp_mul : ∀ τ₁ τ₂, blockPerm τ₁ τ₂ = blockPerm τ₁ 1 * blockPerm 1 τ₂ := by
          intro τ₁ τ₂; ext j
          simp only [blockPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
            Equiv.Perm.one_apply]
          by_cases hj : j ∈ done
          · simp [hj, (e_c _).2]
          · have hnt : (e_cc (τ₂ (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1 ∉ done :=
              (Finset.mem_sdiff.mp (e_cc _).2).2
            simp [hj, hnt]
        have hsign_bp1 : ∀ τ₁ : Equiv.Perm (Fin done.card),
            Equiv.Perm.sign (blockPerm τ₁ 1) = Equiv.Perm.sign τ₁ := by
          intro τ₁
          have hhom : ∀ a b, blockPerm (a * b) 1 = blockPerm a 1 * blockPerm b 1 := by
            intro a b; ext j
            by_cases hj : j ∈ done <;> simp [blockPerm, hj, (e_c _).2]
          induction τ₁ using Equiv.Perm.swap_induction_on with
          | one =>
            have h1 : blockPerm 1 1 = 1 := by ext j; by_cases hj : j ∈ done <;> simp [blockPerm, hj]
            rw [h1, map_one, map_one]
          | swap_mul τ a b hab ih =>
            rw [hhom, map_mul, map_mul, ih]
            congr 1
            have hsw : blockPerm (Equiv.swap a b) 1 = Equiv.swap (e_c a).1 (e_c b).1 := by
              refine Equiv.ext fun j => ?_
              by_cases hj : j ∈ done
              · change (if hj' : j ∈ done then (e_c (Equiv.swap a b (e_c.symm ⟨j, hj'⟩))).1 else _) = _
                rw [dif_pos hj]
                by_cases ha : j = (e_c a).1
                · subst ha
                  have h1 : e_c.symm ⟨(e_c a).1, hj⟩ = a := by
                    have : (⟨(e_c a).1, hj⟩ : done) = e_c a := Subtype.ext rfl
                    rw [this, OrderIso.symm_apply_apply]
                  rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
                · by_cases hb : j = (e_c b).1
                  · subst hb
                    have h1 : e_c.symm ⟨(e_c b).1, hj⟩ = b := by
                      have : (⟨(e_c b).1, hj⟩ : done) = e_c b := Subtype.ext rfl
                      rw [this, OrderIso.symm_apply_apply]
                    rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
                  · have hna : e_c.symm ⟨j, hj⟩ ≠ a := fun h => ha (by
                      have := congrArg (fun x => (e_c x).1) h; simpa using this)
                    have hnb : e_c.symm ⟨j, hj⟩ ≠ b := fun h => hb (by
                      have := congrArg (fun x => (e_c x).1) h; simpa using this)
                    rw [Equiv.swap_apply_of_ne_of_ne hna hnb, Equiv.swap_apply_of_ne_of_ne ha hb]
                    simp
              · change (if hj' : j ∈ done then _ else
                  (e_cc ((1 : Equiv.Perm (Fin comp_c.card)) (e_cc.symm _))).1) = _
                rw [dif_neg hj]
                have ha : j ≠ (e_c a).1 := fun h => hj (h ▸ (e_c a).2)
                have hb : j ≠ (e_c b).1 := fun h => hj (h ▸ (e_c b).2)
                rw [Equiv.swap_apply_of_ne_of_ne ha hb]; simp
            rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap]
            intro h; exact hab (e_c.injective (Subtype.ext h))
        have hsign_bp2 : ∀ τ₂ : Equiv.Perm (Fin comp_c.card),
            Equiv.Perm.sign (blockPerm 1 τ₂) = Equiv.Perm.sign τ₂ := by
          intro τ₂
          have hhom : ∀ a b, blockPerm 1 (a * b) = blockPerm 1 a * blockPerm 1 b := by
            intro a b; refine Equiv.ext fun j => ?_
            by_cases hj : j ∈ done
            · simp [blockPerm, hj]
            · have hnt : (e_cc (b (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1 ∉ done :=
                (Finset.mem_sdiff.mp (e_cc _).2).2
              simp [blockPerm, hj, hnt]
          induction τ₂ using Equiv.Perm.swap_induction_on with
          | one =>
            have h1 : blockPerm 1 1 = 1 := Equiv.ext fun j => by
              by_cases hj : j ∈ done <;> simp [blockPerm, hj]
            rw [h1, map_one, map_one]
          | swap_mul τ a b hab ih =>
            rw [hhom, map_mul, map_mul, ih]
            congr 1
            have hsw : blockPerm 1 (Equiv.swap a b) = Equiv.swap (e_cc a).1 (e_cc b).1 := by
              refine Equiv.ext fun j => ?_
              by_cases hj : j ∈ done
              · change (if hj' : j ∈ done then
                  (e_c ((1 : Equiv.Perm (Fin done.card)) (e_c.symm ⟨j, hj'⟩))).1 else _) = _
                rw [dif_pos hj]
                have ha : j ≠ (e_cc a).1 := fun h => (Finset.mem_sdiff.mp (e_cc a).2).2 (h ▸ hj)
                have hb : j ≠ (e_cc b).1 := fun h => (Finset.mem_sdiff.mp (e_cc b).2).2 (h ▸ hj)
                rw [Equiv.swap_apply_of_ne_of_ne ha hb]; simp
              · change (if hj' : j ∈ done then _ else (e_cc (Equiv.swap a b (e_cc.symm _))).1) = _
                rw [dif_neg hj]
                have hjc : j ∈ comp_c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
                by_cases ha : j = (e_cc a).1
                · subst ha
                  have h1 : e_cc.symm ⟨(e_cc a).1, hjc⟩ = a := by
                    have : (⟨(e_cc a).1, hjc⟩ : comp_c) = e_cc a := Subtype.ext rfl
                    rw [this, OrderIso.symm_apply_apply]
                  rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
                · by_cases hb : j = (e_cc b).1
                  · subst hb
                    have h1 : e_cc.symm ⟨(e_cc b).1, hjc⟩ = b := by
                      have : (⟨(e_cc b).1, hjc⟩ : comp_c) = e_cc b := Subtype.ext rfl
                      rw [this, OrderIso.symm_apply_apply]
                    rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right]
                  · have hna : e_cc.symm ⟨j, hjc⟩ ≠ a := fun h => ha (by
                      have := congrArg (fun x => (e_cc x).1) h; simpa using this)
                    have hnb : e_cc.symm ⟨j, hjc⟩ ≠ b := fun h => hb (by
                      have := congrArg (fun x => (e_cc x).1) h; simpa using this)
                    rw [Equiv.swap_apply_of_ne_of_ne hna hnb, Equiv.swap_apply_of_ne_of_ne ha hb]
                    simp
            rw [hsw, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap]
            intro h; exact hab (e_cc.injective (Subtype.ext h))
        -- Factor the fiber sum as `sign σ₀ • det(M_{S_r, done}) * det(B_{comp_r, comp_c})`!
        have hfactor : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => done.image σ = S_r),
              (Equiv.Perm.sign σ : ℤˣ) • ∏ j : Fin l, M (σ j) j =
            (Equiv.Perm.sign σ₀ : ℤˣ) •
              ((M.submatrix (fun k => (e_r k).1) (fun k => (e_c k).1)).det *
               (B_mat.submatrix (fun k => (e_cr k).1) (fun k => (e_cc k).1)).det) := by
          rw [Matrix.det_apply, Matrix.det_apply, Finset.sum_mul_sum, ← Finset.sum_product',
            Finset.smul_sum]
          refine Finset.sum_bij (fun p _ => σ₀ * blockPerm p.1 p.2) ?_ ?_ ?_ ?_ |>.symm
          · intro ⟨τ₁, τ₂⟩ _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext i
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, rfl⟩
              simp [σ₀, blockPerm, hj, (e_c _).2, (e_r _).2]
            · intro hi
              refine ⟨(e_c (τ₁.symm (e_r.symm ⟨i, hi⟩))).1, (e_c _).2, ?_⟩
              simp [σ₀, blockPerm, (e_c _).2]
          · intro ⟨τ₁, τ₂⟩ _ ⟨τ₁', τ₂'⟩ _ heq
            have hbp := mul_left_cancel heq
            apply Prod.ext
            · refine Equiv.ext fun k => ?_
              have hk1 := congrArg (fun f => f (e_c k).1) hbp
              simp only [blockPerm, Equiv.coe_fn_mk, dif_pos (e_c k).2, Subtype.coe_eta,
                OrderIso.symm_apply_apply] at hk1
              exact e_c.injective (Subtype.ext hk1)
            · refine Equiv.ext fun k => ?_
              have hnt : (e_cc k).1 ∉ done := (Finset.mem_sdiff.mp (e_cc k).2).2
              have hk1 := congrArg (fun f => f (e_cc k).1) hbp
              simp only [blockPerm, Equiv.coe_fn_mk, dif_neg hnt, Subtype.coe_eta,
                OrderIso.symm_apply_apply] at hk1
              exact e_cc.injective (Subtype.ext hk1)
          · intro σ hσ
            have himg : done.image σ = S_r := (Finset.mem_filter.mp hσ).2
            have hmem_d : ∀ j ∈ done, σ j ∈ S_r := fun j hj =>
              himg ▸ Finset.mem_image_of_mem σ hj
            have hmem_c : ∀ j ∉ done, σ j ∉ S_r := by
              intro j hj hmem
              rw [← himg] at hmem
              obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem
              exact hj (σ.injective heq ▸ hj')
            let g₁ : Fin done.card → Fin done.card := fun k =>
              e_r.symm ⟨σ (e_c k).1, hmem_d _ (e_c k).2⟩
            have hg₁_inj : Function.Injective g₁ := fun a b hab =>
              e_c.injective (Subtype.ext (σ.injective (congrArg Subtype.val (e_r.symm.injective hab))))
            let τ₁ : Equiv.Perm (Fin done.card) :=
              Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj)
            let g₂ : Fin comp_c.card → Fin comp_c.card := fun k =>
              e_cr.symm ⟨σ (e_cc k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                hmem_c _ (Finset.mem_sdiff.mp (e_cc k).2).2⟩⟩
            have hg₂_inj : Function.Injective g₂ := fun a b hab =>
              e_cc.injective (Subtype.ext (σ.injective (congrArg Subtype.val (e_cr.symm.injective hab))))
            let τ₂ : Equiv.Perm (Fin comp_c.card) :=
              Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj)
            refine ⟨(τ₁, τ₂), Finset.mem_univ _, Equiv.ext fun j => ?_⟩
            by_cases hj : j ∈ done
            · simp [σ₀, blockPerm, τ₁, g₁, hj, (e_c _).2]
            · have hnt : (e_cc (τ₂ (e_cc.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩))).1 ∉ done :=
                (Finset.mem_sdiff.mp (e_cc _).2).2
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₀, blockPerm, Equiv.coe_fn_mk,
                dif_neg hj, dif_neg hnt, Subtype.coe_eta, OrderIso.symm_apply_apply]
              simp [τ₂, g₂]
          · intro ⟨τ₁, τ₂⟩ _
            dsimp only
            rw [smul_mul_smul_comm, ← mul_smul]
            have hsg : Equiv.Perm.sign σ₀ * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂) =
                Equiv.Perm.sign (σ₀ * blockPerm τ₁ τ₂) := by
              rw [map_mul, hbp_mul, map_mul, hsign_bp1, hsign_bp2]
            rw [hsg]
            congr 1
            have hunion : (Finset.univ : Finset (Fin l)) = done ∪ comp_c := by
              ext j; simp [comp_c]
            have hdisj : Disjoint done comp_c := Finset.disjoint_sdiff
            symm
            rw [hunion, Finset.prod_union hdisj]
            congr 1
            · rw [← Finset.prod_coe_sort done]
              refine (Equiv.prod_comp e_c.toEquiv _).symm.trans ?_
              refine Finset.prod_congr rfl fun k _ => ?_
              simp [σ₀, blockPerm, (e_c k).2, (e_c _).2]
            · rw [← Finset.prod_coe_sort comp_c]
              refine (Equiv.prod_comp e_cc.toEquiv _).symm.trans ?_
              refine Finset.prod_congr rfl fun k _ => ?_
              have hnt : (e_cc k).1 ∉ done := (Finset.mem_sdiff.mp (e_cc k).2).2
              have hnt2 : (e_cc (τ₂ k)).1 ∉ done := (Finset.mem_sdiff.mp (e_cc (τ₂ k)).2).2
              have hecc_symm : ∀ (k' : Fin comp_c.card) (h : (e_cc k').1 ∈ comp_c),
                  e_cc.symm ⟨(e_cc k').1, h⟩ = k' := fun k' h => by
                have : (⟨(e_cc k').1, h⟩ : comp_c) = e_cc k' := Subtype.ext rfl
                rw [this, OrderIso.symm_apply_apply]
              have harg : (σ₀ * blockPerm τ₁ τ₂) (e_cc k).1 = (e_cr (τ₂ k)).1 := by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₀, blockPerm, Equiv.coe_fn_mk,
                  dif_neg hnt, dif_neg hnt2, hecc_symm _ _]
              change M ((σ₀ * blockPerm τ₁ τ₂) (e_cc k).1) (e_cc k).1 = B_mat (e_cr (τ₂ k)).1 (e_cc k).1
              rw [harg]
              exact hother _ _ hnt
        rw [hfactor]
        have hsign_norm : ‖(Equiv.Perm.sign σ₀ : ℤˣ) •
              ((M.submatrix (fun k => (e_r k).1) (fun k => (e_c k).1)).det *
               (B_mat.submatrix (fun k => (e_cr k).1) (fun k => (e_cc k).1)).det)‖ =
            ‖(M.submatrix (fun k => (e_r k).1) (fun k => (e_c k).1)).det‖ *
            ‖(B_mat.submatrix (fun k => (e_cr k).1) (fun k => (e_cc k).1)).det‖ := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h, norm_mul]
        rw [hsign_norm]
        have hM_sub : ‖(M.submatrix (fun k => (e_r k).1) (fun k => (e_c k).1)).det‖ ≤
            (done.card.factorial : ℝ) * β ^ done.card := by
          rw [Matrix.det_apply]
          calc ‖∑ τ : Equiv.Perm (Fin done.card), (Equiv.Perm.sign τ : ℤˣ) •
                  ∏ k : Fin done.card, M (e_r (τ k)).1 (e_c k).1‖
              ≤ ∑ τ : Equiv.Perm (Fin done.card),
                  ‖(Equiv.Perm.sign τ : ℤˣ) • ∏ k : Fin done.card, M (e_r (τ k)).1 (e_c k).1‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _τ : Equiv.Perm (Fin done.card), β ^ done.card := by
                refine Finset.sum_le_sum fun τ _ => ?_
                have hs : ‖(Equiv.Perm.sign τ : ℤˣ) • ∏ k : Fin done.card, M (e_r (τ k)).1 (e_c k).1‖ =
                    ∏ k : Fin done.card, ‖M (e_r (τ k)).1 (e_c k).1‖ := by
                  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, norm_prod]
                rw [hs]
                have hprod_le : ∀ s : Finset (Fin done.card),
                    ∏ k ∈ s, ‖M (e_r (τ k)).1 (e_c k).1‖ ≤ β ^ s.card := by
                  intro s
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert a s ha ih =>
                    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                    exact mul_le_mul (hdone _ _ (e_c a).2) ih
                      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hβ
                simpa using hprod_le Finset.univ
            _ = (done.card.factorial : ℝ) * β ^ done.card := by simp [Fintype.card_perm]
        have hB_sub : ‖(B_mat.submatrix (fun k => (e_cr k).1) (fun k => (e_cc k).1)).det‖ ≤ b :=
          hminor comp_r comp_c hcard_comp
        exact mul_le_mul hM_sub hB_sub (norm_nonneg _) (by positivity)
    _ = (((Finset.univ : Finset (Fin l)).powersetCard done.card).card : ℝ) *
          ((done.card.factorial : ℝ) * β ^ done.card * b) := by simp
    _ ≤ (2 ^ l : ℝ) * ((done.card.factorial : ℝ) * β ^ done.card * b) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : ((Finset.univ : Finset (Fin l)).powersetCard done.card).card ≤ 2 ^ l := by
          calc ((Finset.univ : Finset (Fin l)).powersetCard done.card).card
              ≤ (Finset.univ : Finset (Fin l)).powerset.card :=
                Finset.card_le_card (fun s hs => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1)
            _ = 2 ^ l := by simp
        exact_mod_cast hle
    _ = (2 ^ l * done.card.factorial : ℝ) * β ^ done.card * b := by ring

/-- Uniform bound on `‖evalMat R (pderivMulti α (detPoly A L W))‖` in terms of the entry bound `β`
on `L i a * W b j` and the minor bound `b` on `A + L * R * W`. -/
lemma norm_pderivMulti_detPoly_le {N l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℂ)
    (L : Matrix (Fin l) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin l) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ)
    (α : Fin N × Fin N → ℕ)
    {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hLW : ∀ i j a b', ‖L i a * W b' j‖ ≤ β)
    (hminor : ∀ (S_r S_c : Finset (Fin l)) (h : S_r.card = S_c.card),
      ‖((A + L * R * W).submatrix (fun k : Fin S_c.card => (S_r.orderIsoOfFin h k).1)
        (fun k : Fin S_c.card => (S_c.orderIsoOfFin rfl k).1)).det‖ ≤ b) :
    ‖evalMat R (pderivMulti α (detPoly A L W))‖ ≤
      (l ^ multiOrder α * 2 ^ l * (multiOrder α).factorial : ℝ) * β ^ multiOrder α * b := by
  classical
  obtain ⟨vars, hlen, hfold⟩ := exists_list_pderivMulti α
  rw [hfold, ← hlen]
  -- Stronger inductive statement for any `vars : List (Fin N × Fin N)` and any `done : Finset (Fin l)`
  -- and constant columns `C_mat` on `done`!
  suffices hind : ∀ (vs : List (Fin N × Fin N)) (done : Finset (Fin l))
      (C_mat : Matrix (Fin l) (Fin l) ℂ),
      (∀ i j, j ∈ done → ‖C_mat i j‖ ≤ β) →
      let M_poly : Matrix (Fin l) (Fin l) (MvPolynomial (Fin N × Fin N) ℂ) :=
        fun i j => if j ∈ done then MvPolynomial.C (C_mat i j)
          else ((A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C :
            Matrix (Fin l) (Fin l) _) i j)
      ‖evalMat R (vs.foldr (fun v Q => MvPolynomial.pderiv v Q) M_poly.det)‖ ≤
        (l ^ vs.length * 2 ^ l * (done.card + vs.length).factorial : ℝ) *
          β ^ (done.card + vs.length) * b by
    have h0 := hind vars ∅ 0 (fun _ _ h => absurd h (Finset.notMem_empty _))
    have hM0 : (fun i j : Fin l => if j ∈ (∅ : Finset (Fin l)) then MvPolynomial.C ((0 : Matrix (Fin l) (Fin l) ℂ) i j)
        else ((A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C :
          Matrix (Fin l) (Fin l) _) i j)) =
        A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C := by
      apply Matrix.ext; intro i j; exact if_neg (Finset.notMem_empty j)
    dsimp only at h0
    rw [hM0, Finset.card_empty, zero_add] at h0
    exact h0
  intro vs
  induction vs with
  | nil =>
    intro done C_mat hC
    simp only [List.foldr_nil, List.length_nil, pow_zero, one_mul, add_zero]
    set M_poly : Matrix (Fin l) (Fin l) (MvPolynomial (Fin N × Fin N) ℂ) :=
      fun i j => if j ∈ done then MvPolynomial.C (C_mat i j)
        else ((A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C :
          Matrix (Fin l) (Fin l) _) i j)
    rw [evalMat_det R M_poly]
    refine norm_det_hybrid_le (M_poly.map (evalMat R)) (A + L * R * W) done hβ hb ?_ ?_ hminor
    · intro i j hj
      rw [Matrix.map_apply]
      dsimp only [M_poly]
      rw [if_pos hj]
      simpa [evalMat] using hC i j hj
    · intro i j hj
      rw [Matrix.map_apply]
      dsimp only [M_poly]
      rw [if_neg hj]
      simp [evalMat, Matrix.mul_apply, ZVar]
  | cons v vs ih =>
    intro done C_mat hC
    -- Wait: `foldr` applies `pderiv v` AFTER `vs.foldr`, which is harder to induct on; instead
    -- commute `pderiv v` INSIDE `vs.foldr` so `pderiv v` acts on `M_poly.det` FIRST!
    have hcomm_foldr : ∀ (L_v : List (Fin N × Fin N)) (P : MvPolynomial (Fin N × Fin N) ℂ),
        MvPolynomial.pderiv v (L_v.foldr (fun w Q => MvPolynomial.pderiv w Q) P) =
          L_v.foldr (fun w Q => MvPolynomial.pderiv w Q) (MvPolynomial.pderiv v P) := by
      intro L_v
      induction L_v with
      | nil => intro P; rfl
      | cons w ws ihw =>
        intro P
        simp only [List.foldr_cons, pderiv_comm v w, ihw]
    simp only [List.foldr_cons]
    rw [hcomm_foldr]
    set M_poly : Matrix (Fin l) (Fin l) (MvPolynomial (Fin N × Fin N) ℂ) :=
      fun i j => if j ∈ done then MvPolynomial.C (C_mat i j)
        else ((A.map MvPolynomial.C + L.map MvPolynomial.C * ZVar N * W.map MvPolynomial.C :
          Matrix (Fin l) (Fin l) _) i j)
    rw [pderiv_det v M_poly]
    have hfold_sum : ∀ (L_v : List (Fin N × Fin N)) (s : Finset (Fin l))
        (f : Fin l → MvPolynomial (Fin N × Fin N) ℂ),
        L_v.foldr (fun w Q => MvPolynomial.pderiv w Q) (∑ j ∈ s, f j) =
          ∑ j ∈ s, L_v.foldr (fun w Q => MvPolynomial.pderiv w Q) (f j) := by
      intro L_v
      induction L_v with
      | nil => intro s f; rfl
      | cons w ws ihw => intro s f; simp only [List.foldr_cons]; rw [ihw, map_sum]
    rw [hfold_sum]
    unfold evalMat
    rw [map_sum]
    calc ‖∑ j : Fin l, MvPolynomial.eval (fun rc => R rc.1 rc.2)
            (vs.foldr (fun w Q => MvPolynomial.pderiv w Q)
              (M_poly.updateCol j fun i => MvPolynomial.pderiv v (M_poly i j)).det)‖
        ≤ ∑ j : Fin l, ‖evalMat R (vs.foldr (fun w Q => MvPolynomial.pderiv w Q)
            (M_poly.updateCol j fun i => MvPolynomial.pderiv v (M_poly i j)).det)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin l, (l ^ vs.length * 2 ^ l * (done.card + 1 + vs.length).factorial : ℝ) *
            β ^ (done.card + 1 + vs.length) * b := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ∈ done
          · -- Column `j` is constant, so its derivative is 0 and the determinant is 0!
            have hdet0 : (M_poly.updateCol j fun i => MvPolynomial.pderiv v (M_poly i j)).det = 0 := by
              refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
              rw [Matrix.updateCol_self]
              dsimp only [M_poly]
              rw [if_pos hj, MvPolynomial.pderiv_C]
            have hfold0 : ∀ (L_v : List (Fin N × Fin N)),
                L_v.foldr (fun w Q => MvPolynomial.pderiv w Q) (0 : MvPolynomial (Fin N × Fin N) ℂ) = 0 := by
              intro L_v
              induction L_v with
              | nil => rfl
              | cons w ws ihw =>
                rw [List.foldr_cons, ihw]
                calc MvPolynomial.pderiv w (0 : MvPolynomial (Fin N × Fin N) ℂ)
                    = MvPolynomial.pderiv w (MvPolynomial.C 0) := by rw [MvPolynomial.C_0]
                  _ = 0 := MvPolynomial.pderiv_C
            rw [hdet0, hfold0 vs, evalMat, map_zero, norm_zero]
            positivity
          · -- Column `j` is replaced by `C (L i v.1 * W v.2 j)`!
            let C_mat' : Matrix (Fin l) (Fin l) ℂ :=
              fun i col => if col = j then L i v.1 * W v.2 j else C_mat i col
            have hC' : ∀ i col, col ∈ insert j done → ‖C_mat' i col‖ ≤ β := by
              intro i col hcol
              rcases Finset.mem_insert.mp hcol with rfl | hcd
              · dsimp only [C_mat']; rw [if_pos rfl]; exact hLW i col v.1 v.2
              · have hne : col ≠ j := fun h => hj (h ▸ hcd)
                dsimp only [C_mat']; rw [if_neg hne]; exact hC i col hcd
            let C_hom : ℂ →+* MvPolynomial (Fin N × Fin N) ℂ := MvPolynomial.C
            let basePoly : Matrix (Fin l) (Fin l) (MvPolynomial (Fin N × Fin N) ℂ) :=
              A.map C_hom + L.map C_hom * ZVar N * W.map C_hom
            have hMeq : M_poly.updateCol j (fun i => MvPolynomial.pderiv v (M_poly i j)) =
                fun i col => if col ∈ insert j done then MvPolynomial.C (C_mat' i col) else basePoly i col := by
              apply Matrix.ext; intro i col
              by_cases hcj : col = j
              · subst hcj
                rw [Matrix.updateCol_self, if_pos (Finset.mem_insert_self col done)]
                dsimp only [M_poly, C_mat']
                rw [if_pos rfl, if_neg hj]
                simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, ZVar, map_add,
                  MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
                  MvPolynomial.pderiv_X, smul_eq_mul, mul_zero, zero_mul, add_zero]
                rw [Finset.sum_eq_single v.2]
                · rw [Finset.sum_eq_single v.1]
                  · simp [mul_comm]
                  · intro a _ ha
                    have hne : (a, v.2) ≠ v := fun h => ha (congrArg Prod.fst h)
                    simp [Pi.single_eq_of_ne hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro b' _ hb'
                  have hinner0 : ∑ a : Fin N, MvPolynomial.C (L i a) *
                      Pi.single (M := fun _ => MvPolynomial (Fin N × Fin N) ℂ) v 1 (a, b') = 0 := by
                    refine Finset.sum_eq_zero fun a _ => ?_
                    have hne : (a, b') ≠ v := fun h => hb' (congrArg Prod.snd h)
                    simp [Pi.single_eq_of_ne hne]
                  rw [hinner0, mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Matrix.updateCol_ne hcj]
                dsimp only [M_poly, C_mat']
                by_cases hcd : col ∈ done
                · rw [if_pos hcd, if_pos (Finset.mem_insert_of_mem hcd), if_neg hcj]
                · have hni : col ∉ insert j done := by simp [hcj, hcd]
                  rw [if_neg hcd, if_neg hni]
            rw [hMeq]
            have hstep := ih (insert j done) C_mat' hC'
            rw [Finset.card_insert_of_notMem hj] at hstep
            exact hstep
      _ = (l ^ (v :: vs).length * 2 ^ l * (done.card + (v :: vs).length).factorial : ℝ) *
            β ^ (done.card + (v :: vs).length) * b := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            List.length_cons, pow_succ']
          have hadd : done.card + 1 + vs.length = done.card + (vs.length + 1) := by omega
          rw [hadd]
          ring

/-! ### Part 4: Theorem 1 Upper Bound (`eq:ub`) for Binary and Continuous Tuning -/

/-- Capacity set is bounded above and nonempty when `0 ≤ P` and `S` is nonempty. -/
lemma capacity_bddAbove {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) {P : ℝ} (hP : 0 ≤ P)
    {S : Set (Matrix (Fin N) (Fin N) ℝ)} (hS : ∀ B ∈ S, B.IsSymm) :
    BddAbove { r : ℝ | ∃ B ∈ S, ∃ Q, IsAdmissibleCov user P Q ∧
      r = capObj (effChannel H0 F Gmat B) Q } := by
  -- Every `H = H0 + F T(B) G` has `opNorm H ≤ ‖H0‖ + ‖F‖‖G‖`, and `‖Q^{1/2}‖ ≤ √P`!
  let M_H : ℝ := opNorm H0 + opNorm F * opNorm Gmat
  let B_ub : ℝ := (2 ^ M * 2 ^ N_R : ℝ) * ((M.factorial : ℝ) * (Real.sqrt P * M_H) ^ M + 1)
  -- Simpler: bound `det (1 + Jᴴ J).re` by `∑ T, ∑ S, minorDetSq J S T`!
  -- Each entry of `J = Q^{1/2} H` has norm `≤ √P * M_H`, so each `k × k` minor has norm
  -- `≤ k! * (√P * M_H)^k ≤ M! * (1 + √P * M_H)^M`!
  let C_det : ℝ := (2 ^ M * 2 ^ N_R : ℝ) * ((M.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ M) ^ 2
  refine ⟨Real.log (C_det + 1), ?_⟩
  rintro r ⟨B, hB, Q, hQ, rfl⟩
  obtain ⟨Q_sqrt, hQh, hQsq, hQop⟩ := exists_psd_sqrt hQ.1 hQ.2.2 hP
  set H := effChannel H0 F Gmat B
  set J := Q_sqrt * H
  have hcap_eq : capObj H Q = Real.log ((1 + Jᴴ * J).det.re) := by
    unfold capObj
    have hmul : Hᴴ * Q * H = Jᴴ * J := by
      simp only [J, conjTranspose_mul, hQh, ← hQsq, Matrix.mul_assoc]
    rw [hmul]
  rw [hcap_eq]
  refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_det_one_add_conjTranspose_mul_re J)) ?_
  have hHop : opNorm H ≤ M_H := by
    calc opNorm H = opNorm (H0 + F * scattering B * Gmat) := rfl
      _ ≤ opNorm H0 + opNorm (F * scattering B * Gmat) := opNorm_add_le _ _
      _ ≤ opNorm H0 + opNorm (F * scattering B) * opNorm Gmat :=
          add_le_add le_rfl (opNorm_mul_le _ _)
      _ ≤ opNorm H0 + (opNorm F * opNorm (scattering B)) * opNorm Gmat :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
      _ ≤ opNorm H0 + (opNorm F * 1) * opNorm Gmat := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (scattering_opNorm_le_one (hS B hB)) (opNorm_nonneg _))
            (opNorm_nonneg _))
      _ = M_H := by simp [M_H]
  have hJop : opNorm J ≤ Real.sqrt P * M_H :=
    le_trans (opNorm_mul_le Q_sqrt H) (mul_le_mul hQop hHop (opNorm_nonneg _) (Real.sqrt_nonneg _))
  rw [det_one_add_conjTranspose_mul_re]
  have hminor_le : ∀ (T : Finset (Fin M)) (S : Finset (Fin N_R)),
      minorDetSq J S T ≤ ((M.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ M) ^ 2 := by
    intro T S
    unfold minorDetSq
    split_ifs with hST
    · have hdet_le : ‖(J.submatrix (fun k : Fin T.card => (S.orderIsoOfFin hST k).1)
          (fun k : Fin T.card => (T.orderIsoOfFin rfl k).1)).det‖ ≤
          (M.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ M := by
        rw [Matrix.det_apply]
        have hTle : T.card ≤ M := by simpa using Finset.card_le_univ T
        calc ‖∑ σ : Equiv.Perm (Fin T.card), (Equiv.Perm.sign σ : ℤˣ) •
                ∏ k : Fin T.card, J (S.orderIsoOfFin hST (σ k)).1 (T.orderIsoOfFin rfl k).1‖
            ≤ ∑ σ : Equiv.Perm (Fin T.card),
                ‖(Equiv.Perm.sign σ : ℤˣ) •
                  ∏ k : Fin T.card, J (S.orderIsoOfFin hST (σ k)).1 (T.orderIsoOfFin rfl k).1‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _σ : Equiv.Perm (Fin T.card), (1 + Real.sqrt P * M_H) ^ T.card := by
              refine Finset.sum_le_sum fun σ _ => ?_
              have hs : ‖(Equiv.Perm.sign σ : ℤˣ) •
                    ∏ k : Fin T.card, J (S.orderIsoOfFin hST (σ k)).1 (T.orderIsoOfFin rfl k).1‖ =
                  ∏ k : Fin T.card, ‖J (S.orderIsoOfFin hST (σ k)).1 (T.orderIsoOfFin rfl k).1‖ := by
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
              rw [hs]
              have hprod : ∀ s : Finset (Fin T.card),
                  ∏ k ∈ s, ‖J (S.orderIsoOfFin hST (σ k)).1 (T.orderIsoOfFin rfl k).1‖ ≤
                    (1 + Real.sqrt P * M_H) ^ s.card := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
                  have he : ‖J (S.orderIsoOfFin hST (σ a)).1 (T.orderIsoOfFin rfl a).1‖ ≤
                      1 + Real.sqrt P * M_H := by
                    have h1 := le_trans (norm_entry_le_opNorm J
                      (S.orderIsoOfFin hST (σ a)).1 (T.orderIsoOfFin rfl a).1) hJop
                    linarith
                  exact mul_le_mul he ih (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    (by linarith [mul_nonneg (Real.sqrt_nonneg P) (show 0 ≤ M_H by
                      dsimp [M_H]; exact add_nonneg (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)))])
              simpa using hprod Finset.univ
          _ = (T.card.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ T.card := by
              simp [Fintype.card_perm]
          _ ≤ (M.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ M := by
              have h1 : (T.card.factorial : ℝ) ≤ (M.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le hTle
              have hM_H_nn : 0 ≤ M_H := by
                dsimp [M_H]; exact add_nonneg (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
              have h2 : (1 + Real.sqrt P * M_H) ^ T.card ≤ (1 + Real.sqrt P * M_H) ^ M :=
                pow_le_pow_right₀ (by linarith [mul_nonneg (Real.sqrt_nonneg P) hM_H_nn]) hTle
              exact mul_le_mul h1 h2 (by positivity) (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) hdet_le 2
    · positivity
  calc ∑ T : Finset (Fin M), ∑ S : Finset (Fin N_R), minorDetSq J S T
      ≤ ∑ _T : Finset (Fin M), ∑ _S : Finset (Fin N_R),
          ((M.factorial : ℝ) * (1 + Real.sqrt P * M_H) ^ M) ^ 2 :=
        Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun S _ => hminor_le T S
    _ = C_det := by
        simp [C_det, Fintype.card_finset, Fintype.card_fin]
        ring
    _ ≤ C_det + 1 := by linarith

/-- Casting the index of `Finset.orderIsoOfFin` preserves the underlying element. -/
private lemma orderIsoOfFin_cast {α : Type*} [LinearOrder α] (A : Finset α) {n₁ n₂ : ℕ}
    (h₁ : A.card = n₁) (h₂ : A.card = n₂) (hc : n₂ = n₁) (k : Fin n₂) :
    (A.orderIsoOfFin h₁ (Fin.cast hc k)).1 = (A.orderIsoOfFin h₂ k).1 := by
  subst h₁; subst h₂; rfl

/-- Two order isomorphisms from `Fin n` to the same finite linearly ordered type are equal. -/
private lemma orderIso_fin_unique {α : Type*} [LinearOrder α] {n : ℕ}
    (f g : Fin n ≃o α) : f = g := by
  ext k
  -- Strong induction on `k.1`!
  suffices ∀ m (hm : m < n), f ⟨m, hm⟩ = g ⟨m, hm⟩ from this k.1 k.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `f ⟨m, hm⟩ < g ⟨m, hm⟩`, so `g.symm (f ⟨m, hm⟩) < ⟨m, hm⟩`, contradicting `ih`!
      set j := g.symm (f ⟨m, hm⟩)
      have hj_lt : j < ⟨m, hm⟩ := by
        rw [← g.lt_iff_lt, OrderIso.apply_symm_apply]; exact hlt
      have heq := ih j.1 hj_lt j.2
      have hfj : f j = f ⟨m, hm⟩ := by rw [heq]; exact OrderIso.apply_symm_apply g _
      exact (ne_of_lt hj_lt) (f.injective hfj)
    · set j := f.symm (g ⟨m, hm⟩)
      have hj_lt : j < ⟨m, hm⟩ := by
        rw [← f.lt_iff_lt, OrderIso.apply_symm_apply]; exact hgt
      have heq := ih j.1 hj_lt j.2
      have hgj : g j = g ⟨m, hm⟩ := by rw [← heq]; exact OrderIso.apply_symm_apply f _
      exact (ne_of_lt hj_lt) (g.injective hgj)

/-- Iterated submatrix via order-preserving `Finset.orderIsoOfFin` equals the direct minor. -/
private lemma det_submatrix_orderIso_comp {N_R M l : ℕ} (J : Matrix (Fin N_R) (Fin M) ℂ)
    (eR : Fin l → Fin N_R) (eC : Fin l → Fin M)
    (heR : StrictMono eR) (heC : StrictMono eC)
    (S_r S_c : Finset (Fin l)) (hrc : S_r.card = S_c.card) :
    ‖((J.submatrix eR eC).submatrix
      (fun k : Fin S_c.card => (S_r.orderIsoOfFin hrc k).1)
      (fun k : Fin S_c.card => (S_c.orderIsoOfFin rfl k).1)).det‖ ^ 2 =
      minorDetSq J (S_r.image eR) (S_c.image eC) := by
  classical
  set S' : Finset (Fin N_R) := S_r.image eR
  set T' : Finset (Fin M) := S_c.image eC
  have hS'_card : S'.card = S_r.card := Finset.card_image_of_injective _ heR.injective
  have hT'_card : T'.card = S_c.card := Finset.card_image_of_injective _ heC.injective
  have hST' : S'.card = T'.card := by omega
  have heR_ord : ∀ k : Fin S_c.card,
      eR (S_r.orderIsoOfFin hrc k).1 = (S'.orderIsoOfFin (hS'_card.trans hrc) k).1 := by
    let f₁ : Fin S_c.card ≃o S' :=
      { toFun := fun k => ⟨eR (S_r.orderIsoOfFin hrc k).1,
          Finset.mem_image_of_mem eR (S_r.orderIsoOfFin hrc k).2⟩
        invFun := fun x => (S_r.orderIsoOfFin hrc).symm
          ⟨Classical.choose (Finset.mem_image.mp x.2),
            (Classical.choose_spec (Finset.mem_image.mp x.2)).1⟩
        left_inv := fun k => by
          have hspec := Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem eR (S_r.orderIsoOfFin hrc k).2))
          have hval := heR.injective hspec.2
          apply (S_r.orderIsoOfFin hrc).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext hval
        right_inv := fun x => by
          have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
          dsimp only
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext hspec.2
        map_rel_iff' := fun {a b} => by
          change eR (S_r.orderIsoOfFin hrc a).1 ≤ eR (S_r.orderIsoOfFin hrc b).1 ↔ a ≤ b
          rw [heR.le_iff_le]
          exact (S_r.orderIsoOfFin hrc).map_rel_iff }
    have huniq : f₁ = S'.orderIsoOfFin (hS'_card.trans hrc) :=
      orderIso_fin_unique f₁ (S'.orderIsoOfFin (hS'_card.trans hrc))
    intro k; exact congrArg (fun φ => (φ k).1) huniq
  have heC_ord : ∀ k : Fin S_c.card,
      eC (S_c.orderIsoOfFin rfl k).1 = (T'.orderIsoOfFin hT'_card k).1 := by
    let f₂ : Fin S_c.card ≃o T' :=
      { toFun := fun k => ⟨eC (S_c.orderIsoOfFin rfl k).1,
          Finset.mem_image_of_mem eC (S_c.orderIsoOfFin rfl k).2⟩
        invFun := fun x => (S_c.orderIsoOfFin rfl).symm
          ⟨Classical.choose (Finset.mem_image.mp x.2),
            (Classical.choose_spec (Finset.mem_image.mp x.2)).1⟩
        left_inv := fun k => by
          have hspec := Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem eC (S_c.orderIsoOfFin rfl k).2))
          have hval := heC.injective hspec.2
          apply (S_c.orderIsoOfFin rfl).injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext hval
        right_inv := fun x => by
          have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
          dsimp only
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext hspec.2
        map_rel_iff' := fun {a b} => by
          change eC (S_c.orderIsoOfFin rfl a).1 ≤ eC (S_c.orderIsoOfFin rfl b).1 ↔ a ≤ b
          rw [heC.le_iff_le]
          exact (S_c.orderIsoOfFin rfl).map_rel_iff }
    have huniq : f₂ = T'.orderIsoOfFin hT'_card :=
      orderIso_fin_unique f₂ (T'.orderIsoOfFin hT'_card)
    intro k; exact congrArg (fun φ => (φ k).1) huniq
  unfold minorDetSq
  rw [dif_pos hST']
  congr 2
  rw [Matrix.submatrix_submatrix]
  have hdet_congr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
      (r₁ : Fin k₁ → Fin N_R) (c₁ : Fin k₁ → Fin M)
      (r₂ : Fin k₂ → Fin N_R) (c₂ : Fin k₂ → Fin M),
      (∀ i, r₁ (Fin.cast hk.symm i) = r₂ i) →
      (∀ j, c₁ (Fin.cast hk.symm j) = c₂ j) →
      (J.submatrix r₁ c₁).det = (J.submatrix r₂ c₂).det := by
    intro k₁ k₂ hk r₁ c₁ r₂ c₂ hr hc
    subst hk
    congr 1; ext i j
    exact congrArg₂ J (hr i) (hc j)
  refine hdet_congr hT'_card.symm
    (eR ∘ fun k => (S_r.orderIsoOfFin hrc k).1)
    (eC ∘ fun k => (S_c.orderIsoOfFin rfl k).1)
    (fun k => (S'.orderIsoOfFin hST' k).1)
    (fun k => (T'.orderIsoOfFin rfl k).1) ?_ ?_
  · intro i
    change eR (S_r.orderIsoOfFin hrc (Fin.cast hT'_card i)).1 = _
    rw [heR_ord]
    exact orderIsoOfFin_cast S' (hS'_card.trans hrc) hST' hT'_card i
  · intro j
    change eC (S_c.orderIsoOfFin rfl (Fin.cast hT'_card j)).1 = _
    rw [heC_ord]
    exact orderIsoOfFin_cast T' hT'_card rfl hT'_card j

/-- **Theorem 1 (Upper Bound, Binary Tuning)**: For fixed dimensions, graph `G`, and binary
choices `ch`, there exists `K ≥ 0` such that for all `P ≥ 0` and all `(H0, F, Gmat)`,
`L_bin user G ch H0 F Gmat P ≤ K + δ(G, D) * log(1 + P * ‖F‖² * ‖G‖²)`. -/
theorem theorem1_upper_bound_bin {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (P : ℝ) (_hP : 0 ≤ P)
        (H0 : Matrix (Fin N_R) (Fin M) ℂ)
        (F : Matrix (Fin N_R) (Fin N) ℂ)
        (Gmat : Matrix (Fin N) (Fin M) ℂ),
        L_bin user G ch H0 F Gmat P ≤
          K + (cutPrelog G (D_dim M N_R) : ℝ) * Real.log (1 + P * opNorm F ^ 2 * opNorm Gmat ^ 2) := by
  classical
  set D := D_dim M N_R
  set δ := cutPrelog G D
  obtain ⟨c₀, hc₀_nn, hc₀_bound⟩ := lemma2_derivative_bound (D := D) G ch
  -- Constant `C_comb` absorbing `l^h * 2^l * h! * 2^h` over `l ≤ D, h ≤ δ`!
  let C_comb : ℝ := ((D + 1 : ℝ) ^ δ * (2 : ℝ) ^ D * (δ.factorial : ℝ)) * (2 : ℝ) ^ δ
  let N_minors : ℝ := (2 ^ M * 2 ^ N_R : ℝ)
  let C_tot : ℝ := N_minors * (c₀ * C_comb) ^ 2 + 1
  have hC_tot_ge1 : 1 ≤ C_tot := by
    have : 0 ≤ N_minors * (c₀ * C_comb) ^ 2 := by positivity
    linarith
  refine ⟨Real.log C_tot, Real.log_nonneg hC_tot_ge1, ?_⟩
  intro P hP H0 F Gmat
  unfold L_bin C_star C_cont C_bin capacity
  -- Show every element of the `C_star` set is bounded by `C_bin + K + δ * log(...)`!
  set rhs := Real.log C_tot + (δ : ℝ) * Real.log (1 + P * opNorm F ^ 2 * opNorm Gmat ^ 2)
  set S_bin := { r : ℝ | ∃ B ∈ BinaryBSet G ch, ∃ Q, IsAdmissibleCov user P Q ∧
    r = capObj (effChannel H0 F Gmat B) Q }
  set S_star := { r : ℝ | ∃ B ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)), ∃ Q,
    IsAdmissibleCov user P Q ∧ r = capObj (effChannel H0 F Gmat B) Q }
  have hS_bin_bdd : BddAbove S_bin :=
    capacity_bddAbove user H0 F Gmat hP (fun B ⟨t, _, ht⟩ => ht ▸ (physicalB_isGraphSymm t).1)
  have hS_star_ne : S_star.Nonempty := by
    refine ⟨capObj (effChannel H0 F Gmat (physicalB (fun _ => 0))) 0,
      physicalB (fun _ => 0), ⟨fun _ => 0, rfl⟩, 0, ?_, rfl⟩
    refine ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, ?_⟩
    simpa using hP
  rw [sub_le_iff_le_add']
  refine csSup_le hS_star_ne ?_
  rintro _ ⟨B_star, hB_star, Q, hQ, rfl⟩
  have hB_star_symm : B_star.IsSymm := by
    rw [continuousBSet_eq_graphSymmSet] at hB_star; exact hB_star.1
  obtain ⟨Q_sqrt, hQh, hQsq, hQop⟩ := exists_psd_sqrt hQ.1 hQ.2.2 hP
  -- Define `b_Q² = max_{t binary} det(I + J_Q(R(B(t)))ᴴ J_Q(R(B(t)))).re`!
  let J_of : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N_R) (Fin M) ℂ :=
    fun Z => Q_sqrt * (H0 - F * Gmat) + ((2 : ℂ) • (Q_sqrt * F)) * Z * Gmat
  have hJ_eff : ∀ B : Matrix (Fin N) (Fin N) ℝ,
      J_of (resolvent B) = Q_sqrt * effChannel H0 F Gmat B := by
    intro B
    dsimp only [J_of]
    have h2 : ((2 : ℂ) • (Q_sqrt * F)) * resolvent B * Gmat =
        Q_sqrt * (((2 : ℂ) • F) * resolvent B * Gmat) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [effChannel_eq_resolvent, Matrix.mul_add, h2]
  have hcap_J : ∀ B : Matrix (Fin N) (Fin N) ℝ,
      capObj (effChannel H0 F Gmat B) Q = Real.log ((1 + (J_of (resolvent B))ᴴ * J_of (resolvent B)).det.re) := by
    intro B
    unfold capObj
    rw [hJ_eff B]
    have hmul : (effChannel H0 F Gmat B)ᴴ * Q * effChannel H0 F Gmat B =
        (Q_sqrt * effChannel H0 F Gmat B)ᴴ * (Q_sqrt * effChannel H0 F Gmat B) := by
      simp only [conjTranspose_mul, hQh, ← hQsq, Matrix.mul_assoc]
    rw [hmul]
  have hne_bin : (binarySettingFinset G ch).Nonempty :=
    ⟨ch.val0, mem_binarySettingFinset.mpr (fun _ => Or.inl rfl)⟩
  let b_sq : ℝ := (binarySettingFinset G ch).sup' hne_bin
    (fun t => ((1 + (J_of (resolvent (physicalB t)))ᴴ * J_of (resolvent (physicalB t))).det).re)
  obtain ⟨t_max, ht_max_mem, ht_max_eq⟩ :=
    Finset.exists_mem_eq_sup' hne_bin
      (fun t => ((1 + (J_of (resolvent (physicalB t)))ᴴ * J_of (resolvent (physicalB t))).det).re)
  have hb_sq_ge1 : 1 ≤ b_sq := by
    dsimp only [b_sq]
    rw [ht_max_eq]; exact one_le_det_one_add_conjTranspose_mul_re _
  set b_Q : ℝ := Real.sqrt b_sq
  have hb_Q_nn : 0 ≤ b_Q := Real.sqrt_nonneg _
  have hlog_b_sq_le : Real.log b_sq ≤ sSup S_bin := by
    dsimp only [b_sq]
    rw [ht_max_eq, ← hcap_J (physicalB t_max)]
    refine le_csSup hS_bin_bdd ?_
    exact ⟨physicalB t_max, ⟨t_max, mem_binarySettingFinset.mp ht_max_mem, rfl⟩, Q, hQ, rfl⟩
  set x : ℝ := P * opNorm F ^ 2 * opNorm Gmat ^ 2
  have hx_nn : 0 ≤ x := mul_nonneg (mul_nonneg hP (sq_nonneg _)) (sq_nonneg _)
  let β : ℝ := 2 * Real.sqrt P * opNorm F * opNorm Gmat
  have hβ_nn : 0 ≤ β :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (opNorm_nonneg _))
      (opNorm_nonneg _)
  have hminor_star : ∀ (T : Finset (Fin M)) (S : Finset (Fin N_R)),
      minorDetSq (J_of (resolvent B_star)) S T ≤
        (c₀ * C_comb) ^ 2 * (1 + x) ^ δ * b_sq := by
    intro T S
    unfold minorDetSq
    split_ifs with hST
    · set l := T.card
      have hl_le_D : l ≤ D := by
        have h1 : T.card ≤ M := by simpa using Finset.card_le_univ T
        have h2 : S.card ≤ N_R := by simpa using Finset.card_le_univ S
        dsimp only [D, D_dim]; omega
      let eR : Fin l → Fin N_R := fun k => (S.orderIsoOfFin hST k).1
      let eC : Fin l → Fin M := fun k => (T.orderIsoOfFin rfl k).1
      let A_sub : Matrix (Fin l) (Fin l) ℂ := (Q_sqrt * (H0 - F * Gmat)).submatrix eR eC
      let L_sub : Matrix (Fin l) (Fin N) ℂ := ((2 : ℂ) • (Q_sqrt * F)).submatrix eR id
      let W_sub : Matrix (Fin N) (Fin l) ℂ := Gmat.submatrix id eC
      have hsub_eq : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          (J_of Z).submatrix eR eC = A_sub + L_sub * Z * W_sub := by
        intro Z
        ext i j
        simp only [J_of, A_sub, L_sub, W_sub, Matrix.submatrix_apply, Matrix.add_apply,
          Matrix.mul_apply, id_eq]
      rw [hsub_eq (resolvent B_star)]
      have hL2 := hc₀_bound l hl_le_D A_sub L_sub W_sub (resolvent B_star)
        (resolvent_opNorm_le_one hB_star_symm)
      -- Bound `maxBinaryDeriv G ch (detPoly A_sub L_sub W_sub)` by `C_comb * (1 + x)^(δ/2) * b_Q`!
      have hmax_le : maxBinaryDeriv (D := D) G ch (detPoly A_sub L_sub W_sub) ≤
          C_comb * Real.sqrt ((1 + x) ^ δ) * b_Q := by
        unfold maxBinaryDeriv
        rw [Finset.sup'_le_iff]
        rintro ⟨t, α⟩ hmem
        have ht_bin : IsBinarySetting ch t := mem_binarySettingFinset.mp (Finset.mem_product.mp hmem).1
        have hα_le : multiOrder α ≤ δ := mem_multiIndexFinset.mp (Finset.mem_product.mp hmem).2
        have hLW : ∀ i j a b', ‖L_sub i a * W_sub b' j‖ ≤ β := by
          intro i j a b'
          rw [norm_mul]
          have hL : ‖L_sub i a‖ ≤ 2 * Real.sqrt P * opNorm F := by
            have h1 : ‖L_sub i a‖ ≤ opNorm ((2 : ℂ) • (Q_sqrt * F)) :=
              norm_entry_le_opNorm ((2 : ℂ) • (Q_sqrt * F)) (eR i) a
            have h2 : opNorm ((2 : ℂ) • (Q_sqrt * F)) = 2 * opNorm (Q_sqrt * F) := by
              rw [opNorm_smul]; norm_num
            have h3 : opNorm (Q_sqrt * F) ≤ Real.sqrt P * opNorm F :=
              le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right hQop (opNorm_nonneg _))
            linarith
          have hW : ‖W_sub b' j‖ ≤ opNorm Gmat := norm_entry_le_opNorm Gmat b' (eC j)
          calc ‖L_sub i a‖ * ‖W_sub b' j‖
              ≤ (2 * Real.sqrt P * opNorm F) * opNorm Gmat :=
                mul_le_mul hL hW (norm_nonneg _)
                  (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (opNorm_nonneg _))
            _ = β := by ring
        have hminor_t : ∀ (S_r S_c : Finset (Fin l)) (h : S_r.card = S_c.card),
            ‖((A_sub + L_sub * resolvent (physicalB t) * W_sub).submatrix
              (fun k : Fin S_c.card => (S_r.orderIsoOfFin h k).1)
              (fun k : Fin S_c.card => (S_c.orderIsoOfFin rfl k).1)).det‖ ≤ b_Q := by
          intro S_r S_c hrc
          rw [← hsub_eq (resolvent (physicalB t))]
          have heR_strict : StrictMono eR := fun a b hab => (S.orderIsoOfFin hST).strictMono hab
          have heC_strict : StrictMono eC := fun a b hab => (T.orderIsoOfFin rfl).strictMono hab
          have hnorm_sq := det_submatrix_orderIso_comp (J_of (resolvent (physicalB t)))
            eR eC heR_strict heC_strict S_r S_c hrc
          have hle_det : minorDetSq (J_of (resolvent (physicalB t))) (S_r.image eR) (S_c.image eC) ≤ b_sq :=
            le_trans (minorDetSq_le_det_one_add _ _ _)
              (Finset.le_sup' (f := fun t' =>
                ((1 + (J_of (resolvent (physicalB t')))ᴴ * J_of (resolvent (physicalB t'))).det).re)
                (mem_binarySettingFinset.mpr ht_bin))
          rw [← hnorm_sq] at hle_det
          have hsqrt := Real.sqrt_le_sqrt hle_det
          rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
        have hpd := norm_pderivMulti_detPoly_le A_sub L_sub W_sub (resolvent (physicalB t)) α
          hβ_nn hb_Q_nn hLW hminor_t
        -- Compare `(l^h * 2^l * h!) * β^h * b_Q` with `C_comb * √((1 + x)^δ) * b_Q`!
        have hβ_pow : β ^ multiOrder α ≤ (2 : ℝ) ^ δ * Real.sqrt ((1 + x) ^ δ) := by
          have hβ_eq : β = 2 * Real.sqrt x := by
            dsimp only [β, x]
            rw [Real.sqrt_mul (mul_nonneg hP (sq_nonneg _)), Real.sqrt_mul hP,
              Real.sqrt_sq (opNorm_nonneg _), Real.sqrt_sq (opNorm_nonneg _)]
            ring
          rw [hβ_eq, mul_pow]
          have h2le : (2 : ℝ) ^ multiOrder α ≤ (2 : ℝ) ^ δ :=
            pow_le_pow_right₀ (by norm_num) hα_le
          have hsqrt_pow : ∀ k : ℕ, (Real.sqrt x) ^ k = Real.sqrt (x ^ k) := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx_nn k)]
          have hxle : (Real.sqrt x) ^ multiOrder α ≤ Real.sqrt ((1 + x) ^ δ) := by
            rw [hsqrt_pow]
            refine Real.sqrt_le_sqrt ?_
            calc x ^ multiOrder α ≤ (1 + x) ^ multiOrder α :=
                  pow_le_pow_left₀ hx_nn (by linarith) _
              _ ≤ (1 + x) ^ δ := pow_le_pow_right₀ (by linarith) hα_le
          exact mul_le_mul h2le hxle (by positivity) (by positivity)
        have hcoeff_le : (l ^ multiOrder α * 2 ^ l * (multiOrder α).factorial : ℝ) ≤
            (D + 1 : ℝ) ^ δ * (2 : ℝ) ^ D * (δ.factorial : ℝ) := by
          have h1 : (l : ℝ) ^ multiOrder α ≤ (D + 1 : ℝ) ^ δ := by
            calc (l : ℝ) ^ multiOrder α ≤ (D + 1 : ℝ) ^ multiOrder α :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ_of_le hl_le_D) _
              _ ≤ (D + 1 : ℝ) ^ δ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) D]) hα_le
          have h2 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hl_le_D
          have h3 : ((multiOrder α).factorial : ℝ) ≤ (δ.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hα_le
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity)
        calc ‖evalMat (resolvent (physicalB t)) (pderivMulti α (detPoly A_sub L_sub W_sub))‖
            ≤ (l ^ multiOrder α * 2 ^ l * (multiOrder α).factorial : ℝ) * β ^ multiOrder α * b_Q := hpd
          _ ≤ ((D + 1 : ℝ) ^ δ * (2 : ℝ) ^ D * (δ.factorial : ℝ)) *
                ((2 : ℝ) ^ δ * Real.sqrt ((1 + x) ^ δ)) * b_Q :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hcoeff_le hβ_pow (by positivity) (by positivity)) hb_Q_nn
          _ = C_comb * Real.sqrt ((1 + x) ^ δ) * b_Q := by dsimp only [C_comb]; ring
      have hdet_bound : ‖(A_sub + L_sub * resolvent B_star * W_sub).det‖ ≤
          (c₀ * C_comb) * Real.sqrt ((1 + x) ^ δ) * b_Q := by
        calc ‖(A_sub + L_sub * resolvent B_star * W_sub).det‖
            ≤ c₀ * maxBinaryDeriv (D := D) G ch (detPoly A_sub L_sub W_sub) := hL2
          _ ≤ c₀ * (C_comb * Real.sqrt ((1 + x) ^ δ) * b_Q) :=
              mul_le_mul_of_nonneg_left hmax_le hc₀_nn
          _ = (c₀ * C_comb) * Real.sqrt ((1 + x) ^ δ) * b_Q := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdet_bound 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)] at hsq
      exact hsq
    · positivity
  -- Sum over all minors `(T, S)` and take `Real.log`!
  rw [hcap_J B_star]
  have hdet_sum : ((1 + (J_of (resolvent B_star))ᴴ * J_of (resolvent B_star)).det).re ≤
      C_tot * (1 + x) ^ δ * b_sq := by
    rw [det_one_add_conjTranspose_mul_re]
    calc ∑ T : Finset (Fin M), ∑ S : Finset (Fin N_R), minorDetSq (J_of (resolvent B_star)) S T
        ≤ ∑ _T : Finset (Fin M), ∑ _S : Finset (Fin N_R),
            (c₀ * C_comb) ^ 2 * (1 + x) ^ δ * b_sq :=
          Finset.sum_le_sum fun T _ => Finset.sum_le_sum fun S _ => hminor_star T S
      _ = N_minors * (c₀ * C_comb) ^ 2 * (1 + x) ^ δ * b_sq := by
          simp [N_minors, Fintype.card_finset, Fintype.card_fin]; ring
      _ ≤ C_tot * (1 + x) ^ δ * b_sq := by
          have hle : N_minors * (c₀ * C_comb) ^ 2 ≤ C_tot := by dsimp [C_tot]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (by positivity)) (by linarith)
  have hlog_le := Real.log_le_log
    (lt_of_lt_of_le zero_lt_one (one_le_det_one_add_conjTranspose_mul_re _)) hdet_sum
  rw [Real.log_mul (by positivity) (by linarith),
    Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog_le
  linarith

/-- **Theorem 1 (Upper Bound, Continuous Tuning)**: Instant corollary using binary choices `{0, 1}`. -/
theorem theorem1_upper_bound_cont {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (P : ℝ) (_hP : 0 ≤ P)
        (H0 : Matrix (Fin N_R) (Fin M) ℂ)
        (F : Matrix (Fin N_R) (Fin N) ℂ)
        (Gmat : Matrix (Fin N) (Fin M) ℂ),
        L_cont user G H0 F Gmat P ≤
          K + (cutPrelog G (D_dim M N_R) : ℝ) * Real.log (1 + P * opNorm F ^ 2 * opNorm Gmat ^ 2) := by
  let ch01 : BinaryChoices G :=
    { val0 := fun _ => 0
      val1 := fun _ => 1
      distinct := fun _ => zero_ne_one }
  obtain ⟨K, hK, hbound⟩ := theorem1_upper_bound_bin (M := M) (N_R := N_R) user G ch01
  refine ⟨K, hK, fun P hP H0 F Gmat => ?_⟩
  have hbin_le_cont : C_bin user G ch01 H0 F Gmat P ≤ C_cont user G H0 F Gmat P := by
    unfold C_bin C_cont capacity
    refine csSup_le_csSup ?_ ?_ ?_
    · exact capacity_bddAbove user H0 F Gmat hP (fun B ⟨t, ht⟩ => ht ▸ (physicalB_isGraphSymm t).1)
    · refine ⟨capObj (effChannel H0 F Gmat (physicalB ch01.val0)) 0,
        physicalB ch01.val0, ⟨ch01.val0, fun _ => Or.inl rfl, rfl⟩, 0,
        ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simpa using hP⟩, rfl⟩
    · rintro r ⟨B, ⟨t, _, rfl⟩, Q, hQ, rfl⟩
      exact ⟨physicalB t, ⟨t, rfl⟩, Q, hQ, rfl⟩
  have h1 := hbound P hP H0 F Gmat
  unfold L_bin at h1
  unfold L_cont
  linarith

/-! ### Part 5: Cut Prelog Characterization, Lower Bound, and Unbounded-Link Dichotomy -/

lemma cutVal_le_cutPrelog {N : ℕ} {G : SimpleGraph (Fin N)} {A S C : Finset (Fin N)}
    (hpart : IsCutPartition G A S C) (D : ℕ) :
    cutVal D A S C ≤ cutPrelog G D := by
  unfold cutPrelog
  refine le_csSup ⟨D, ?_⟩ ⟨A, S, C, hpart, rfl⟩
  rintro k ⟨A', S', C', _, rfl⟩
  unfold cutVal; omega

lemma exists_max_cutPartition {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) :
    ∃ A S C : Finset (Fin N), IsCutPartition G A S C ∧ cutVal D A S C = cutPrelog G D := by
  set T : Set ℕ := { k : ℕ | ∃ A S C, IsCutPartition G A S C ∧ k = cutVal D A S C }
  have hne : T.Nonempty := by
    refine ⟨cutVal D ∅ Finset.univ ∅, ∅, Finset.univ, ∅, ?_, rfl⟩
    refine ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_right _, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hbdd : BddAbove T := by
    refine ⟨D, ?_⟩
    rintro k ⟨A, S, C, _, rfl⟩
    unfold cutVal; omega
  have hmem : sSup T ∈ T := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨A, S, C, hpart, heq⟩
  exact ⟨A, S, C, hpart, heq.symm⟩

/-- `cutPrelog G D = 0` iff `G` is `d`-vertex-connected (`d = min(D, N - 1)`). -/
lemma cutPrelog_eq_zero_iff_d_connected {N M N_R : ℕ} (G : SimpleGraph (Fin N))
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R) :
    cutPrelog G (D_dim M N_R) = 0 ↔ IsVertexConnected G (d_conn N M N_R) := by
  classical
  set D := D_dim M N_R
  set d := d_conn N M N_R
  have hD_pos : 1 ≤ D := Nat.le_min.mpr ⟨hM, hNR⟩
  constructor
  · -- `cutPrelog G D = 0 → IsVertexConnected G d`
    intro h0 S hS_lt
    -- Show `G.induce (Sᶜ)` is connected!
    have hnonempty : (Sᶜ : Set (Fin N)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcard : S.card = N := by
        have h1 : S = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hnv
          have : v ∈ (Sᶜ : Set (Fin N)) := hnv
          rw [hempty] at this
          exact this
        rw [h1, Finset.card_univ, Fintype.card_fin]
      have hd_le : d ≤ N - 1 := Nat.min_le_right D (N - 1)
      omega
    haveI : Nonempty { v : Fin N // v ∉ S } := ⟨⟨hnonempty.some, hnonempty.some_mem⟩⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, inferInstance⟩
    by_contra hnotpre
    rw [SimpleGraph.Preconnected] at hnotpre
    push Not at hnotpre
    obtain ⟨u, v, hnotreach⟩ := hnotpre
    -- Partition `Sᶜ` into `A` (reachable from `u` in `G.induce Sᶜ`) and `C` (not reachable)!
    let A : Finset (Fin N) := Finset.univ.filter (fun x =>
      ∃ hx : x ∉ S, (G.induce { w : Fin N | w ∉ S }).Reachable u ⟨x, hx⟩)
    let C : Finset (Fin N) := (Finset.univ \ S) \ A
    have hpart : IsCutPartition G A S C := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]; intro x hxA hxS
        obtain ⟨hx, _⟩ := (Finset.mem_filter.mp hxA).2
        exact hx hxS
      · rw [Finset.disjoint_left]; intro x hxA hxC
        exact (Finset.mem_sdiff.mp hxC).2 hxA
      · rw [Finset.disjoint_left]; intro x hxS hxC
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxS
      · ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hxS : x ∈ S
        · exact Or.inl (Or.inr hxS)
        · by_cases hxA : x ∈ A
          · exact Or.inl (Or.inl hxA)
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩, hxA⟩)
      · intro a haA c hcC hadj
        obtain ⟨haS, hreach⟩ := (Finset.mem_filter.mp haA).2
        have hcS : c ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hcC).1).2
        have hc_notA : c ∉ A := (Finset.mem_sdiff.mp hcC).2
        apply hc_notA
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcS, ?_⟩
        exact hreach.trans (SimpleGraph.Adj.reachable hadj)
    have huA : u.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, SimpleGraph.Reachable.refl u⟩
    have hvC : v.1 ∈ C := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, ?_⟩
      intro hvA
      obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hvA).2
      exact hnotreach hr
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u.1, huA⟩
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v.1, hvC⟩
    have hS_lt_D : S.card < D := lt_of_lt_of_le hS_lt (Nat.min_le_left D (N - 1))
    have hcv_pos : 1 ≤ cutVal D A S C := by
      unfold cutVal; omega
    have hle := cutVal_le_cutPrelog hpart D
    omega
  · -- `IsVertexConnected G d → cutPrelog G D = 0`
    intro hconn
    by_contra hne
    have hpos : 0 < cutPrelog G D := Nat.pos_of_ne_zero hne
    obtain ⟨A, S, C, hpart, hval⟩ := exists_max_cutPartition G D
    rw [← hval] at hpos
    unfold cutVal at hpos
    have hA_pos : 0 < A.card := by omega
    have hC_pos : 0 < C.card := by omega
    have hS_lt_D : S.card < D := by omega
    have hS_lt_N1 : S.card < N - 1 := by
      have hsum : A.card + S.card + C.card = N := by
        have h1 : (A ∪ S ∪ C).card = N := by rw [hpart.2.2.2.1]; simp
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩),
          Finset.card_union_of_disjoint hpart.1] at h1
        exact h1
      omega
    have hS_lt_d : S.card < d := Nat.lt_min.mpr ⟨hS_lt_D, hS_lt_N1⟩
    have hG_conn := hconn S hS_lt_d
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hA_pos
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hC_pos
    have haS : a ∉ S := Finset.disjoint_left.mp hpart.1 ha
    have hcS : c ∉ S := Finset.disjoint_right.mp hpart.2.2.1 hc
    obtain ⟨w⟩ := hG_conn ⟨a, haS⟩ ⟨c, hcS⟩
    -- Walk `w` from `a ∈ A` to `c ∈ C` in `G.induce Sᶜ` must cross from `A` to `C`, contradicting `hpart`!
    have hwalk_in_A : ∀ {x y : { v : Fin N // v ∉ S }},
        (G.induce { v : Fin N | v ∉ S }).Walk x y → x.1 ∈ A → y.1 ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hxA
        apply ih
        have hy_union : y.1 ∈ A ∪ S ∪ C := by rw [hpart.2.2.2.1]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hy_union with hAS | hyC
        · rcases Finset.mem_union.mp hAS with hyA | hyS
          · exact hyA
          · exact absurd hyS y.2
        · exact absurd hadj (hpart.2.2.2.2 x.1 hxA y.1 hyC)
    have hcA : c ∈ A := hwalk_in_A w ha
    exact Finset.disjoint_left.mp hpart.2.1 hcA hc

/-- Upper bound on `log det (I_M + Hᴴ Q H)` when `H.rank ≤ s`, `opNorm H ≤ 1`, and `tr Q ≤ P`. -/
lemma capObj_le_rank_mul_log {M N_R : ℕ} {H : Matrix (Fin N_R) (Fin M) ℂ}
    {Q : Matrix (Fin N_R) (Fin N_R) ℂ} {P : ℝ} {s : ℕ}
    (hQ : Q.PosSemidef) (hP : (Q.trace).re ≤ P) (hP0 : 0 ≤ P)
    (hH_norm : opNorm H ≤ 1) (hH_rank : H.rank ≤ s) :
    capObj H Q ≤ (s : ℝ) * Real.log (1 + P) := by
  obtain ⟨Q_sqrt, hQh, hQsq, hQop⟩ := exists_psd_sqrt hQ hP hP0
  set J := Q_sqrt * H
  set K_mat : Matrix (Fin M) (Fin M) ℂ := Jᴴ * J
  have hK_eq : Hᴴ * Q * H = K_mat := by
    simp only [K_mat, J, conjTranspose_mul, hQh, ← hQsq, Matrix.mul_assoc]
  have hK_psd : K_mat.PosSemidef := by
    have h1 := Matrix.posSemidef_conjTranspose_mul_self J
    exact h1
  have hK_herm : K_mat.IsHermitian := hK_psd.isHermitian
  -- Every eigenvalue of `K_mat` is `≥ 0` and `≤ P` (since `opNorm J ≤ √P`)!
  have hJ_op : opNorm J ≤ Real.sqrt P := by
    calc opNorm J ≤ opNorm Q_sqrt * opNorm H := opNorm_mul_le _ _
      _ ≤ Real.sqrt P * 1 := mul_le_mul hQop hH_norm (opNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt P := mul_one _
  have heig_nn : ∀ i : Fin M, 0 ≤ hK_herm.eigenvalues i := fun i => hK_psd.eigenvalues_nonneg i
  have heig_le : ∀ i : Fin M, hK_herm.eigenvalues i ≤ P := by
    intro i
    let v : EuclideanSpace ℂ (Fin M) := hK_herm.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hK_herm.eigenvectorBasis.orthonormal.1 i
    have hv_eig : K_mat.toEuclideanLin v = (hK_herm.eigenvalues i : ℂ) • v := by
      have := hK_herm.mulVec_eigenvectorBasis i
      ext j
      have h1 := congrFun (toEuclideanLin_ofLp K_mat v) j
      simpa [v, h1] using congrFun this j
    have hinner : (inner ℂ v (K_mat.toEuclideanLin v)).re = hK_herm.eigenvalues i := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    have hinner2 : (inner ℂ v (K_mat.toEuclideanLin v)).re = ‖J.toEuclideanLin v‖ ^ 2 := by
      have hmul : K_mat.toEuclideanLin v = Jᴴ.toEuclideanLin (J.toEuclideanLin v) := by
        ext j; simp [K_mat, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]
      rw [hmul, inner_toEuclideanLin, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    have hJv : ‖J.toEuclideanLin v‖ ≤ Real.sqrt P := by
      calc ‖J.toEuclideanLin v‖ ≤ opNorm J * ‖v‖ := opNorm_apply_le J v
        _ ≤ Real.sqrt P * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_right hJ_op zero_le_one
        _ = Real.sqrt P := mul_one _
    rw [← hinner, hinner2]
    calc ‖J.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt P) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hJv 2
      _ = P := Real.sq_sqrt hP0
  -- Number of nonzero eigenvalues of `K_mat` is `≤ K_mat.rank ≤ J.rank ≤ H.rank ≤ s`!
  have hK_rank : K_mat.rank ≤ s := by
    have h1 : K_mat.rank ≤ J.rank := Matrix.rank_mul_le_right Jᴴ J
    have h2 : J.rank ≤ H.rank := Matrix.rank_mul_le_right Q_sqrt H
    omega
  let nz : Finset (Fin M) := Finset.univ.filter (fun i => hK_herm.eigenvalues i ≠ 0)
  have hnz_card : nz.card ≤ s := by
    -- The eigenvectors for `i ∈ nz` are orthonormal (hence linearly independent) and lie in `range K_mat.mulVecLin`!
    have hle_rank : nz.card ≤ K_mat.rank := by
      let U : Matrix (Fin M) (Fin M) ℂ := (hK_herm.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
      have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK_herm.eigenvectorUnitary
      have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK_herm.eigenvectorUnitary
      have hspec : K_mat = U * Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues) * Uᴴ := by
        have := hK_herm.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          RCLike.ofReal_eq_complex_ofReal] using this
      have hdiag_rank : nz.card ≤ (Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues)).rank := by
        let e : Fin nz.card ↪ Fin M :=
          ⟨fun k => (nz.orderIsoOfFin rfl k).1,
            fun a b h => (nz.orderIsoOfFin rfl).injective (Subtype.ext h)⟩
        have hdet_ne : ((Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues)).submatrix e e).det ≠ 0 := by
          have hsub : (Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues)).submatrix e e =
              Matrix.diagonal (fun k : Fin nz.card => (hK_herm.eigenvalues (e k) : ℂ)) := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij, e.injective.ne hij]
          rw [hsub, Matrix.det_diagonal]
          refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
          exact Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp (nz.orderIsoOfFin rfl k).2).2
        exact (rank_ge_iff_exists_submatrix_det_ne_zero _ _).mpr ⟨e, e, hdet_ne⟩
      have hinv : Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues) = Uᴴ * K_mat * U := by
        calc Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues)
            = Uᴴ * (U * Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues) * Uᴴ) * U := by
              simp only [Matrix.mul_assoc]
              rw [hU_mul, Matrix.mul_one, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
          _ = Uᴴ * K_mat * U := by rw [← hspec]
      have hle1 : (Matrix.diagonal (Complex.ofReal ∘ hK_herm.eigenvalues)).rank ≤ K_mat.rank := by
        rw [hinv]; exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      omega
    omega
  -- Now `det (1 + K_mat) = ∏ i, (1 + λ_i) = ∏ i ∈ nz, (1 + λ_i) ≤ (1 + P)^{nz.card} ≤ (1 + P)^s`!
  have hdet_eq : ((1 + K_mat).det).re = ∏ i : Fin M, (1 + hK_herm.eigenvalues i) := by
    let U : Matrix (Fin M) (Fin M) ℂ := (hK_herm.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
    have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hK_herm.eigenvectorUnitary
    have hU_mul' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hK_herm.eigenvectorUnitary
    have hspec : K_mat = U * Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues) * Uᴴ := by
      have := hK_herm.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using this
    have h1K : 1 + K_mat = U * Matrix.diagonal (fun i => ((1 + hK_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hdiag : (1 : Matrix (Fin M) (Fin M) ℂ) +
          Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues) =
          Matrix.diagonal (fun i => ((1 + hK_herm.eigenvalues i : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij, RCLike.ofReal_eq_complex_ofReal]
      calc (1 : Matrix (Fin M) (Fin M) ℂ) + K_mat
          = 1 + U * Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues) * Uᴴ :=
            congrArg ((1 : Matrix (Fin M) (Fin M) ℂ) + ·) hspec
        _ = U * 1 * Uᴴ + U * Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues) * Uᴴ := by
            rw [Matrix.mul_one, hU_mul']
        _ = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ hK_herm.eigenvalues)) * Uᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
        _ = U * Matrix.diagonal (fun i => ((1 + hK_herm.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            rw [hdiag]
    have hdet_c : (1 + K_mat).det = ∏ i : Fin M, ((1 + hK_herm.eigenvalues i : ℝ) : ℂ) := by
      rw [h1K, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Uᴴ.det), ← mul_assoc, ← Matrix.det_mul,
        hU_mul, Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [hdet_c, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod_le : ∏ i : Fin M, (1 + hK_herm.eigenvalues i) ≤ (1 + P) ^ s := by
    have hfilt : ∏ i : Fin M, (1 + hK_herm.eigenvalues i) =
        ∏ i ∈ nz, (1 + hK_herm.eigenvalues i) := by
      rw [← Finset.prod_subset (Finset.subset_univ nz)]
      intro i _ hi
      have h0 : hK_herm.eigenvalues i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [h0]
    rw [hfilt]
    have h1 : ∀ t : Finset (Fin M),
        ∏ i ∈ t, (1 + hK_herm.eigenvalues i) ≤ (1 + P) ^ t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (by linarith [heig_le a]) ih
          (Finset.prod_nonneg fun i _ => by linarith [heig_nn i]) (by linarith)
    exact le_trans (h1 nz) (pow_le_pow_right₀ (by linarith) hnz_card)
  unfold capObj
  rw [hK_eq, hdet_eq]
  have hpos : 0 < ∏ i : Fin M, (1 + hK_herm.eigenvalues i) :=
    Finset.prod_pos fun i _ => by linarith [heig_nn i]
  calc Real.log (∏ i : Fin M, (1 + hK_herm.eigenvalues i))
      ≤ Real.log ((1 + P) ^ s) := Real.log_le_log hpos hprod_le
    _ = (s : ℝ) * Real.log (1 + P) := Real.log_pow (1 + P) s

/-- **Theorem 1 (Matching Lower Bound, Continuous Tuning)**: There exists a single fixed triple
`(H0, F, Gmat)` with `opNorm F * opNorm Gmat ≤ 1` and a constant `K ≥ 0` such that for all `P > 0`,
`L_cont user G H0 F Gmat P ≥ δ(G, D) * log(1 + P) - K`. -/
theorem theorem1_lower_bound_cont {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) :
    ∃ (K : ℝ) (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
      (Gmat : Matrix (Fin N) (Fin M) ℂ),
      0 ≤ K ∧ opNorm F * opNorm Gmat ≤ 1 ∧
      ∀ P : ℝ, 0 < P →
        (cutPrelog G (D_dim M N_R) : ℝ) * Real.log (1 + P) - K ≤
          L_cont user G H0 F Gmat P := by
  classical
  set D := D_dim M N_R
  set δ := cutPrelog G D
  by_cases hδ : δ = 0
  · refine ⟨0, 0, 0, 0, le_rfl, by simp [opNorm], fun P hP => ?_⟩
    rw [hδ]; simp only [Nat.cast_zero, zero_mul, sub_zero]
    -- `L_cont ≥ 0` because `ContinuousBSet G ⊆ ContinuousBSet ⊤`!
    unfold L_cont C_star C_cont capacity
    let H0z : Matrix (Fin N_R) (Fin M) ℂ := 0
    let Fz : Matrix (Fin N_R) (Fin N) ℂ := 0
    let Gz : Matrix (Fin N) (Fin M) ℂ := 0
    have hle : sSup { r : ℝ | ∃ B ∈ ContinuousBSet G, ∃ Q, IsAdmissibleCov user P Q ∧
          r = capObj (effChannel H0z Fz Gz B) Q } ≤
        sSup { r : ℝ | ∃ B ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)), ∃ Q,
          IsAdmissibleCov user P Q ∧ r = capObj (effChannel H0z Fz Gz B) Q } := by
      refine csSup_le_csSup ?_ ?_ ?_
      · exact capacity_bddAbove user H0z Fz Gz hP.le (fun B ⟨t, ht⟩ => ht ▸ (physicalB_isGraphSymm t).1)
      · refine ⟨capObj (effChannel H0z Fz Gz (physicalB (fun _ => 0))) 0,
          physicalB (fun _ => 0), ⟨fun _ => 0, rfl⟩, 0,
          ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simpa using hP.le⟩, rfl⟩
      · rintro r ⟨B, hB, Q, hQ, rfl⟩
        rw [continuousBSet_eq_graphSymmSet] at hB
        refine ⟨B, ?_, Q, hQ, rfl⟩
        rw [continuousBSet_eq_graphSymmSet]
        exact ⟨hB.1, fun i j hij hnot => absurd hij hnot⟩
    linarith
  · -- `δ > 0`: construct the active-block channel realizing `R(B)_{S ∪ A₀, S ∪ C₀}`!
    have hδ_pos : 0 < δ := Nat.pos_of_ne_zero hδ
    obtain ⟨A, S, C, hpart, hval⟩ := exists_max_cutPartition G D
    set s := S.card
    set m := s + δ
    have hδ_le_A : δ ≤ A.card := by dsimp only [δ]; rw [← hval]; unfold cutVal; omega
    have hδ_le_C : δ ≤ C.card := by dsimp only [δ]; rw [← hval]; unfold cutVal; omega
    have hm_le_D : m ≤ D := by
      have hpos : 0 < cutVal D A S C := hval.symm ▸ hδ_pos
      have hle : δ ≤ D - S.card := by dsimp only [δ]; rw [← hval]; unfold cutVal; omega
      unfold cutVal at hpos
      dsimp only [m, s]; omega
    have hm_le_M : m ≤ M := le_trans hm_le_D (Nat.min_le_left M N_R)
    have hm_le_NR : m ≤ N_R := le_trans hm_le_D (Nat.min_le_right M N_R)
    have hm_pos : 0 < m := by omega
    -- Choose `A₀ ⊆ A` and `C₀ ⊆ C` of size `δ`!
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hδ_le_A
    obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hδ_le_C
    -- Order isomorphisms: `eS : Fin s ≃o S`, `eA₀ : Fin δ ≃o A₀`, `eC₀ : Fin δ ≃o C₀`!
    let eS : Fin s ≃o S := S.orderIsoOfFin rfl
    let eA₀ : Fin δ ≃o A₀ := A₀.orderIsoOfFin hA₀_card
    let eC₀ : Fin δ ≃o C₀ := C₀.orderIsoOfFin hC₀_card
    -- Map `k : Fin m` to port `rowPort k ∈ S ∪ A₀` and `colPort k ∈ S ∪ C₀`!
    let rowPort : Fin m → Fin N := fun k =>
      if h : k.1 < s then (eS ⟨k.1, h⟩).1 else (eA₀ ⟨k.1 - s, by omega⟩).1
    let colPort : Fin m → Fin N := fun k =>
      if h : k.1 < s then (eS ⟨k.1, h⟩).1 else (eC₀ ⟨k.1 - s, by omega⟩).1
    have hrowPort_inj : Function.Injective rowPort := by
      intro k₁ k₂ heq
      dsimp only [rowPort] at heq
      split_ifs at heq with h1 h2 h2
      · have := eS.injective (Subtype.ext heq); exact Fin.ext (congrArg (Fin.val (n := s)) this)
      · exfalso
        have hmemS : (eS ⟨k₁.1, h1⟩).1 ∈ S := (eS _).2
        have hmemA : (eA₀ ⟨k₂.1 - s, by omega⟩).1 ∈ A := hA₀_sub (eA₀ _).2
        exact Finset.disjoint_left.mp hpart.1 hmemA (heq ▸ hmemS)
      · exfalso
        have hmemS : (eS ⟨k₂.1, h2⟩).1 ∈ S := (eS _).2
        have hmemA : (eA₀ ⟨k₁.1 - s, by omega⟩).1 ∈ A := hA₀_sub (eA₀ _).2
        exact Finset.disjoint_left.mp hpart.1 hmemA (heq.symm ▸ hmemS)
      · have := eA₀.injective (Subtype.ext heq)
        have hsub : k₁.1 - s = k₂.1 - s := congrArg Fin.val this
        exact Fin.ext (by omega)
    have hcolPort_inj : Function.Injective colPort := by
      intro k₁ k₂ heq
      dsimp only [colPort] at heq
      split_ifs at heq with h1 h2 h2
      · have := eS.injective (Subtype.ext heq); exact Fin.ext (congrArg (Fin.val (n := s)) this)
      · exfalso
        have hmemS : (eS ⟨k₁.1, h1⟩).1 ∈ S := (eS _).2
        have hmemC : (eC₀ ⟨k₂.1 - s, by omega⟩).1 ∈ C := hC₀_sub (eC₀ _).2
        exact Finset.disjoint_left.mp hpart.2.2.1 hmemS (heq ▸ hmemC)
      · exfalso
        have hmemS : (eS ⟨k₂.1, h2⟩).1 ∈ S := (eS _).2
        have hmemC : (eC₀ ⟨k₁.1 - s, by omega⟩).1 ∈ C := hC₀_sub (eC₀ _).2
        exact Finset.disjoint_left.mp hpart.2.2.1 hmemS (heq.symm ▸ hmemC)
      · have := eC₀.injective (Subtype.ext heq)
        have hsub : k₁.1 - s = k₂.1 - s := congrArg Fin.val this
        exact Fin.ext (by omega)
    -- Define selector matrices `F_sel` (`N_R × N`), `G_sel` (`N × M`), `F = (1/2) • F_sel`, `H0 = F * G_sel`!
    let F_sel : Matrix (Fin N_R) (Fin N) ℂ := fun i p =>
      if h : i.1 < m then (if p = rowPort ⟨i.1, h⟩ then 1 else 0) else 0
    let Gmat : Matrix (Fin N) (Fin M) ℂ := fun p j =>
      if h : j.1 < m then (if p = colPort ⟨j.1, h⟩ then 1 else 0) else 0
    let F : Matrix (Fin N_R) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • F_sel
    let H0 : Matrix (Fin N_R) (Fin M) ℂ := F * Gmat
    -- Norm bounds: `opNorm F_sel ≤ 1`, `opNorm Gmat ≤ 1`, so `opNorm F ≤ 1/2` and `opNorm F * opNorm Gmat ≤ 1`!
    have hF_sel_op : opNorm F_sel ≤ 1 := by
      rw [opNorm_le_iff _ zero_le_one]
      intro v; rw [one_mul]
      have hsq : ‖F_sel.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin N_R, ‖(F_sel.toEuclideanLin v).ofLp i‖ ^ 2 =
            if h : i.1 < m then ‖v.ofLp (rowPort ⟨i.1, h⟩)‖ ^ 2 else 0 := by
          intro i
          have hi := congrFun (toEuclideanLin_ofLp F_sel v) i
          rw [hi]
          by_cases h : i.1 < m
          · rw [dif_pos h]
            have hdot : (F_sel.mulVec v.ofLp) i = v.ofLp (rowPort ⟨i.1, h⟩) := by
              simp only [Matrix.mulVec, dotProduct, F_sel, dif_pos h]
              rw [Finset.sum_eq_single (rowPort ⟨i.1, h⟩)]
              · simp
              · intro p _ hp; simp [hp]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            rw [hdot]
          · rw [dif_neg h]
            have hdot : (F_sel.mulVec v.ofLp) i = 0 := by
              simp [Matrix.mulVec, dotProduct, F_sel, h]
            simp [hdot]
        simp_rw [hterm]
        -- Sum over `i` with `i.1 < m` is a sub-sum of `∑ p : Fin N, ‖v.ofLp p‖²` since `rowPort` is injective!
        calc ∑ i : Fin N_R, (if h : i.1 < m then ‖v.ofLp (rowPort ⟨i.1, h⟩)‖ ^ 2 else 0)
            = ∑ i ∈ Finset.univ.filter (fun i : Fin N_R => i.1 < m),
                (if h : i.1 < m then ‖v.ofLp (rowPort ⟨i.1, h⟩)‖ ^ 2 else 0) := by
              rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin N_R => i.1 < m) Finset.univ)]
              intro i _ hi
              have hnot : ¬ i.1 < m := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              rw [dif_neg hnot]
          _ = ∑ k : Fin m, ‖v.ofLp (rowPort k)‖ ^ 2 := by
              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := m)) heq)
              · intro k _; exact ⟨⟨k.1, lt_of_lt_of_le k.2 hm_le_NR⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
              · intro i hi; simp [(Finset.mem_filter.mp hi).2]
          _ = ∑ p ∈ Finset.univ.image rowPort, ‖v.ofLp p‖ ^ 2 :=
              (Finset.sum_image (f := fun p => ‖v.ofLp p‖ ^ 2) (g := rowPort)
                (fun a _ b _ h => hrowPort_inj h)).symm
          _ ≤ ∑ p : Fin N, ‖v.ofLp p‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      nlinarith [norm_nonneg (F_sel.toEuclideanLin v), norm_nonneg v]
    have hG_op : opNorm Gmat ≤ 1 := by
      rw [opNorm_le_iff _ zero_le_one]
      intro v; rw [one_mul]
      have hsq : ‖Gmat.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hcol : ∀ p : Fin N, (Gmat.toEuclideanLin v).ofLp p =
            if h : ∃ k : Fin m, colPort k = p then
              v.ofLp ⟨(Classical.choose h).1, lt_of_lt_of_le (Classical.choose h).2 hm_le_M⟩
            else 0 := by
          intro p
          rw [congrFun (toEuclideanLin_ofLp Gmat v) p]
          simp only [Matrix.mulVec, dotProduct, Gmat]
          by_cases h : ∃ k : Fin m, colPort k = p
          · rw [dif_pos h]
            set k₀ := Classical.choose h
            have hk₀ : colPort k₀ = p := Classical.choose_spec h
            rw [Finset.sum_eq_single ⟨k₀.1, lt_of_lt_of_le k₀.2 hm_le_M⟩]
            · simp [k₀.2, hk₀]
            · intro j _ hj
              by_cases hjm : j.1 < m
              · rw [dif_pos hjm]
                have hne : p ≠ colPort ⟨j.1, hjm⟩ := fun heq =>
                  hj (Fin.ext (congrArg (Fin.val (n := m)) (hcolPort_inj (hk₀.trans heq)).symm))
                simp [hne]
              · simp [hjm]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · rw [dif_neg h]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjm : j.1 < m
            · rw [dif_pos hjm]
              have hne : p ≠ colPort ⟨j.1, hjm⟩ := fun heq => h ⟨⟨j.1, hjm⟩, heq.symm⟩
              simp [hne]
            · simp [hjm]
        calc ∑ p : Fin N, ‖(Gmat.toEuclideanLin v).ofLp p‖ ^ 2
            = ∑ p ∈ Finset.univ.image colPort, ‖(Gmat.toEuclideanLin v).ofLp p‖ ^ 2 := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro p _ hp
              rw [hcol p, dif_neg]
              · simp
              · rintro ⟨k, rfl⟩; exact hp (Finset.mem_image_of_mem colPort (Finset.mem_univ k))
          _ = ∑ k : Fin m, ‖(Gmat.toEuclideanLin v).ofLp (colPort k)‖ ^ 2 :=
              Finset.sum_image (fun a _ b _ h => hcolPort_inj h)
          _ = ∑ k : Fin m, ‖v.ofLp ⟨k.1, lt_of_lt_of_le k.2 hm_le_M⟩‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hcol (colPort k), dif_pos ⟨k, rfl⟩]
              have hch : Classical.choose (⟨k, rfl⟩ : ∃ k', colPort k' = colPort k) = k :=
                hcolPort_inj (Classical.choose_spec (⟨k, rfl⟩ : ∃ k', colPort k' = colPort k))
              simp [hch]
          _ ≤ ∑ j : Fin M, ‖v.ofLp j‖ ^ 2 := by
              have hsub : ∑ k : Fin m, ‖v.ofLp ⟨k.1, lt_of_lt_of_le k.2 hm_le_M⟩‖ ^ 2 =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m), ‖v.ofLp j‖ ^ 2 := by
                refine Finset.sum_bij (fun k _ => ⟨k.1, lt_of_lt_of_le k.2 hm_le_M⟩) ?_ ?_ ?_ ?_
                · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
                · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := M)) heq)
                · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
                · intro _ _; rfl
              rw [hsub]
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      nlinarith [norm_nonneg (Gmat.toEuclideanLin v), norm_nonneg v]
    have hF_op : opNorm F ≤ 1 / 2 := by
      dsimp only [F]
      rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hFG_op : opNorm F * opNorm Gmat ≤ 1 := by
      nlinarith [opNorm_nonneg F, opNorm_nonneg Gmat, hF_op, hG_op]
    -- Key formula: `effChannel H0 F Gmat B = F_sel * resolvent B * Gmat`!
    have heff_eq : ∀ B : Matrix (Fin N) (Fin N) ℝ,
        effChannel H0 F Gmat B = F_sel * resolvent B * Gmat := by
      intro B
      rw [effChannel_eq_resolvent]
      dsimp only [H0, F]
      rw [sub_self, zero_add, smul_smul]
      have h2 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [h2, one_smul]
    -- Entry formula for `effChannel H0 F Gmat B`:
    have heff_apply : ∀ (B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N_R) (j : Fin M),
        effChannel H0 F Gmat B i j =
          if hi : i.1 < m then
            if hj : j.1 < m then resolvent B (rowPort ⟨i.1, hi⟩) (colPort ⟨j.1, hj⟩) else 0
          else 0 := by
      intro B i j
      rw [heff_eq B]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      dsimp only [F_sel, Gmat]
      by_cases hi : i.1 < m
      · rw [dif_pos hi]
        simp_rw [dif_pos hi]
        by_cases hj : j.1 < m
        · rw [dif_pos hj]
          simp_rw [dif_pos hj]
          rw [Finset.sum_eq_single (colPort ⟨j.1, hj⟩)]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (rowPort ⟨i.1, hi⟩)]
            · simp
            · intro p _ hp; simp [hp]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro q _ hq; simp [hq]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [dif_neg hj]; simp_rw [dif_neg hj]; simp
      · rw [dif_neg hi]; simp_rw [dif_neg hi]; simp
    -- Bound on `G`: for every `B ∈ ContinuousBSet G`, `opNorm (effChannel H0 F Gmat B) ≤ 1` and `rank ≤ s`!
    have hG_upper : ∀ P : ℝ, 0 < P → C_cont user G H0 F Gmat P ≤ (s : ℝ) * Real.log (1 + P) := by
      intro P hP
      unfold C_cont capacity
      refine csSup_le ?_ ?_
      · refine ⟨capObj (effChannel H0 F Gmat (physicalB (fun _ => 0))) 0,
          physicalB (fun _ => 0), ⟨fun _ => 0, rfl⟩, 0,
          ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simpa using hP.le⟩, rfl⟩
      · rintro _ ⟨B, hB, Q, hQ, rfl⟩
        rw [continuousBSet_eq_graphSymmSet] at hB
        set H := effChannel H0 F Gmat B
        have hH_op : opNorm H ≤ 1 := by
          rw [show H = F_sel * resolvent B * Gmat from heff_eq B]
          have h1 := opNorm_mul_le (F_sel * resolvent B) Gmat
          have h2 := opNorm_mul_le F_sel (resolvent B)
          have hR := resolvent_opNorm_le_one hB.1
          nlinarith [opNorm_nonneg F_sel, opNorm_nonneg (resolvent B), opNorm_nonneg Gmat,
            opNorm_nonneg (F_sel * resolvent B), hF_sel_op, hG_op]
        -- Prove `H.rank ≤ s`: rows `i` with `s ≤ i.1 < m` are linear combinations of rows `i` with `i.1 < s`!
        have hH_rank : H.rank ≤ s := by
          -- Block equation `(1 + i B_{AA}) R_{A, S ∪ C₀} = -i B_{AS} R_{S, S ∪ C₀}`!
          -- Every row `a ∈ A` of `(1 + i B) R = I` on columns `c ∈ S ∪ C₀` satisfies:
          -- `∑_{a' ∈ A} (1 + i B)_{a, a'} R_{a', c} + ∑_{x ∈ S} (i B_{a, x}) R_{x, c} = 0`!
          -- Wait: since `1 + i B_{AA}` is invertible (because `B_{AA}` is real symmetric!),
          -- `R_{A, S ∪ C₀} = -(1 + i B_{AA})⁻¹ (i B_{AS}) R_{S, S ∪ C₀}`!
          let B_AA : Matrix A A ℝ := fun a₁ a₂ => B a₁.1 a₂.1
          have hB_AA_symm : B_AA.IsSymm := by
            ext a₁ a₂; exact hB.1.apply a₁.1 a₂.1
          -- `1 + i B_AA` is invertible: same proof as `one_add_I_mul_isUnit`!
          let M_AA : Matrix A A ℂ := 1 + Complex.I • (B_AA.map Complex.ofReal)
          have hM_AA_det : M_AA.det ≠ 0 := by
            intro hdet0
            obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
            -- Take `Re (vᴴ (1 + i B_AA) v) = ∑ |v_a|² = 0`, contradicting `v ≠ 0`!
            have hsum0 : ∑ a : A, star (v a) * (M_AA.mulVec v a) = 0 :=
              Finset.sum_eq_zero fun a _ => by rw [congrFun hv_zero a, Pi.zero_apply, mul_zero]
            have hre : (∑ a : A, star (v a) * (M_AA.mulVec v a)).re = ∑ a : A, ‖v a‖ ^ 2 := by
              have hsplit : ∑ a : A, star (v a) * (M_AA.mulVec v a) =
                  (∑ a : A, star (v a) * v a) +
                  Complex.I * ∑ a : A, ∑ b : A, star (v a) * ((B_AA a b : ℝ) : ℂ) * v b := by
                have hterm : ∀ a : A, star (v a) * (M_AA.mulVec v a) =
                    star (v a) * v a +
                    Complex.I * ∑ b : A, star (v a) * ((B_AA a b : ℝ) : ℂ) * v b := by
                  intro a
                  simp only [M_AA, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply,
                    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
                    Finset.mul_sum, mul_add]
                  congr 1
                  · rw [Finset.sum_eq_single a]
                    · simp
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro h'; exact absurd (Finset.mem_univ _) h'
                  · refine Finset.sum_congr rfl fun b _ => by ring
                simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hquad_real : (∑ a : A, ∑ b : A, star (v a) * ((B_AA a b : ℝ) : ℂ) * v b).im = 0 := by
                set q_val : ℂ := ∑ a : A, ∑ b : A, star (v a) * ((B_AA a b : ℝ) : ℂ) * v b
                have hconj : star q_val = q_val := by
                  dsimp only [q_val]
                  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [hB_AA_symm.apply b a]; ring
                have him := congrArg Complex.im hconj
                have h1 : (star q_val).im = -q_val.im := Complex.conj_im q_val
                linarith
              rw [hsplit, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
                one_mul, hquad_real, zero_sub, neg_zero, add_zero, Complex.re_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            rw [hsum0, Complex.zero_re] at hre
            have hv0 : ∀ a : A, v a = 0 := fun a => by
              have hle : ‖v a‖ ^ 2 ≤ ∑ b : A, ‖v b‖ ^ 2 :=
                Finset.single_le_sum (f := fun b : A => ‖v b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
              have hsq0 : ‖v a‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
            exact hv_ne (funext hv0)
          have hM_AA_unit : IsUnit M_AA.det := isUnit_iff_ne_zero.mpr hM_AA_det
          -- Every row of `H` lies in the span of the first `s` rows `H.row ⟨k, _⟩` (`k < s`)!
          rw [Matrix.rank_eq_finrank_span_row]
          let S_rows : Set (Fin M → ℂ) :=
            Set.range (fun k : Fin s => H.row ⟨k.1, lt_of_lt_of_le (by omega) hm_le_NR⟩)
          have hsub : Set.range H.row ⊆ Submodule.span ℂ S_rows := by
            rintro _ ⟨i, rfl⟩
            by_cases hi : i.1 < m
            · by_cases his : i.1 < s
              · exact Submodule.subset_span ⟨⟨i.1, his⟩, rfl⟩
              · -- `s ≤ i.1 < m`, so `rowPort ⟨i.1, hi⟩ ∈ A₀ ⊆ A`!
                let a₀ : A := ⟨rowPort ⟨i.1, hi⟩, by
                  dsimp only [rowPort]; rw [dif_neg his]; exact hA₀_sub (eA₀ _).2⟩
                -- Show `H.row i = ∑ k : Fin s, coeff k • H.row ⟨k, _⟩`!
                let coeff : Fin s → ℂ := fun k =>
                  -(∑ a : A, M_AA⁻¹ a₀ a * (Complex.I * (B a.1 (eS k).1 : ℂ)))
                have hrow_eq : H.row i =
                    ∑ k : Fin s, coeff k • H.row ⟨k.1, lt_of_lt_of_le (by omega) hm_le_NR⟩ := by
                  ext j
                  simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    H, heff_apply]
                  by_cases hj : j.1 < m
                  · rw [dif_pos hi, dif_pos hj]
                    have hcol_not_A : colPort ⟨j.1, hj⟩ ∉ A := by
                      dsimp only [colPort]
                      split_ifs with hjs
                      · exact Finset.disjoint_right.mp hpart.1 (eS ⟨j.1, hjs⟩).2
                      · exact Finset.disjoint_right.mp hpart.2.1 (hC₀_sub (eC₀ _).2)
                    -- Block equation `(M_AA * R_A)_a = - ∑_{x ∈ S} i B_{a, x} R_{x, colPort j}`!
                    have hblk : ∀ a : A,
                        ∑ a' : A, M_AA a a' * resolvent B a'.1 (colPort ⟨j.1, hj⟩) =
                        - ∑ k : Fin s, (Complex.I * (B a.1 (eS k).1 : ℂ)) *
                            resolvent B (eS k).1 (colPort ⟨j.1, hj⟩) := by
                      intro a
                      have hid := congrFun (congrFun (one_add_I_mul_resolvent hB.1) a.1) (colPort ⟨j.1, hj⟩)
                      have hne_ac : a.1 ≠ colPort ⟨j.1, hj⟩ := fun h => hcol_not_A (h ▸ a.2)
                      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
                        Matrix.smul_apply, ofRealMat, Matrix.map_apply, smul_eq_mul, hne_ac,
                        ↓reduceIte] at hid
                      -- Split `∑ p : Fin N` into `A ∪ S ∪ C`; on `C`, `B a.1 p = 0`!
                      have hC0 : ∀ p ∈ C, ((if a.1 = p then (1 : ℂ) else 0) +
                          Complex.I * (B a.1 p : ℂ)) * resolvent B p (colPort ⟨j.1, hj⟩) = 0 := by
                        intro p hp
                        have hne : a.1 ≠ p := fun h => Finset.disjoint_left.mp hpart.2.1 a.2 (h ▸ hp)
                        have hnotadj : ¬ G.Adj a.1 p := hpart.2.2.2.2 a.1 a.2 p hp
                        have hB0 : B a.1 p = 0 := hB.2 a.1 p hne hnotadj
                        simp [hne, hB0]
                      have hunion : (Finset.univ : Finset (Fin N)) = A ∪ S ∪ C := hpart.2.2.2.1.symm
                      rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hpart.2.1, hpart.2.2.1⟩),
                        Finset.sum_union hpart.1] at hid
                      rw [Finset.sum_eq_zero hC0, add_zero] at hid
                      have hsumA : ∑ p ∈ A, ((if a.1 = p then (1 : ℂ) else 0) +
                          Complex.I * (B a.1 p : ℂ)) * resolvent B p (colPort ⟨j.1, hj⟩) =
                          ∑ a' : A, M_AA a a' * resolvent B a'.1 (colPort ⟨j.1, hj⟩) := by
                        rw [← Finset.sum_coe_sort A]
                        refine Finset.sum_congr rfl fun a' _ => ?_
                        simp only [M_AA, B_AA, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
                          smul_eq_mul, ← Subtype.ext_iff]
                        rfl
                      have hsumS : ∑ p ∈ S, ((if a.1 = p then (1 : ℂ) else 0) +
                          Complex.I * (B a.1 p : ℂ)) * resolvent B p (colPort ⟨j.1, hj⟩) =
                          ∑ k : Fin s, (Complex.I * (B a.1 (eS k).1 : ℂ)) *
                            resolvent B (eS k).1 (colPort ⟨j.1, hj⟩) := by
                        rw [← Finset.sum_coe_sort S]
                        refine (Equiv.sum_comp eS.toEquiv _).symm.trans ?_
                        refine Finset.sum_congr rfl fun k _ => ?_
                        have hne : a.1 ≠ (eS k).1 := fun h =>
                          Finset.disjoint_left.mp hpart.1 a.2 (h ▸ (eS k).2)
                        simp [hne]
                      rw [hsumA, hsumS] at hid
                      exact eq_neg_of_add_eq_zero_left hid
                    -- Multiply by `M_AA⁻¹` on the left!
                    have hinv_apply : resolvent B a₀.1 (colPort ⟨j.1, hj⟩) =
                        ∑ a : A, M_AA⁻¹ a₀ a *
                          (∑ a' : A, M_AA a a' * resolvent B a'.1 (colPort ⟨j.1, hj⟩)) := by
                      have h1 := congrFun (congrArg (fun X => X.mulVec (fun a' : A =>
                        resolvent B a'.1 (colPort ⟨j.1, hj⟩))) (Matrix.nonsing_inv_mul M_AA hM_AA_unit)) a₀
                      rw [Matrix.one_mulVec] at h1
                      rw [← h1]
                      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
                        Finset.sum_mul, mul_assoc]
                      exact Finset.sum_comm
                    rw [show rowPort ⟨i.1, hi⟩ = a₀.1 from rfl, hinv_apply]
                    simp_rw [hblk]
                    have hrhs_simp : ∀ k : Fin s,
                        (if h1 : k.1 < m then if h2 : j.1 < m then
                          resolvent B (rowPort ⟨k.1, h1⟩) (colPort ⟨j.1, h2⟩) else 0 else 0) =
                        resolvent B (eS k).1 (colPort ⟨j.1, hj⟩) := by
                      intro k
                      have hkm : k.1 < m := by omega
                      rw [dif_pos hkm, dif_pos hj]
                      simp [rowPort, k.2]
                    simp_rw [hrhs_simp, coeff, neg_mul, Finset.sum_neg_distrib, mul_neg,
                      Finset.sum_neg_distrib]
                    congr 1
                    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                    exact Finset.sum_comm
                  · rw [dif_pos hi, dif_neg hj]; simp [dif_neg hj]
                rw [hrow_eq]
                exact Submodule.sum_mem _ fun k _ =>
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
            · -- `i.1 ≥ m`: row `i` of `H` is `0`!
              have hrow0 : H.row i = 0 := by ext j; simp [H, heff_apply, hi]
              rw [hrow0]; exact Submodule.zero_mem _
          have hle : Submodule.span ℂ (Set.range H.row) ≤ Submodule.span ℂ S_rows :=
            Submodule.span_le.mpr hsub
          calc Module.finrank ℂ (Submodule.span ℂ (Set.range H.row))
              ≤ Module.finrank ℂ (Submodule.span ℂ S_rows) := Submodule.finrank_mono hle
            _ ≤ (Set.toFinset S_rows).card := finrank_span_le_card S_rows
            _ ≤ s := by
                have h1 : Set.toFinset S_rows = Finset.univ.image
                    (fun k : Fin s => H.row ⟨k.1, lt_of_lt_of_le (by omega) hm_le_NR⟩) := by
                  ext x; simp [S_rows]
                rw [h1]
                exact le_trans Finset.card_image_le (by simp)
        exact capObj_le_rank_mul_log hQ.1 hQ.2.2 hP.le hH_op hH_rank
    -- Lower bound on `K_N`: construct `B_*` with unit matching between `A₀` and `C₀`!
    let B_star : Matrix (Fin N) (Fin N) ℝ := fun p q =>
      if ∃ k : Fin δ, (p = (eA₀ k).1 ∧ q = (eC₀ k).1) ∨ (p = (eC₀ k).1 ∧ q = (eA₀ k).1) then 1 else 0
    have hB_star_symm : B_star.IsSymm := by
      ext p q
      change B_star q p = B_star p q
      dsimp only [B_star]
      exact if_congr ⟨fun ⟨k, h⟩ => ⟨k, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩,
        fun ⟨k, h⟩ => ⟨k, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩ rfl rfl
    have hB_star_mem : B_star ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)) := by
      rw [continuousBSet_eq_graphSymmSet]
      exact ⟨hB_star_symm, fun i j hij hnot => absurd hij hnot⟩
    -- Compute `resolvent B_star` on `S ∪ A₀` × `S ∪ C₀`!
    have hR_star_def : ∀ p q : Fin N,
        resolvent B_star p q =
          if ∃ k : Fin δ, p = (eA₀ k).1 ∧ q = (eA₀ k).1 then (1 / 2 : ℂ)
          else if ∃ k : Fin δ, p = (eC₀ k).1 ∧ q = (eC₀ k).1 then (1 / 2 : ℂ)
          else if ∃ k : Fin δ, (p = (eA₀ k).1 ∧ q = (eC₀ k).1) ∨ (p = (eC₀ k).1 ∧ q = (eA₀ k).1) then
            -(Complex.I / 2)
          else if p = q then 1 else 0 := by
      -- Let `R₀` be the RHS matrix; verify `(1 + i B_star) * R₀ = 1`!
      let R₀ : Matrix (Fin N) (Fin N) ℂ := fun p q =>
        if ∃ k : Fin δ, p = (eA₀ k).1 ∧ q = (eA₀ k).1 then (1 / 2 : ℂ)
        else if ∃ k : Fin δ, p = (eC₀ k).1 ∧ q = (eC₀ k).1 then (1 / 2 : ℂ)
        else if ∃ k : Fin δ, (p = (eA₀ k).1 ∧ q = (eC₀ k).1) ∨ (p = (eC₀ k).1 ∧ q = (eA₀ k).1) then
          -(Complex.I / 2)
        else if p = q then 1 else 0
      have hAC_disj : ∀ (k₁ k₂ : Fin δ), (eA₀ k₁).1 ≠ (eC₀ k₂).1 := fun k₁ k₂ h =>
        Finset.disjoint_left.mp hpart.2.1 (hA₀_sub (eA₀ k₁).2) (h ▸ hC₀_sub (eC₀ k₂).2)
      have hmul : (1 + Complex.I • ofRealMat B_star) * R₀ = 1 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          ofRealMat, Matrix.map_apply, smul_eq_mul]
        -- Case split on whether `p ∈ A₀`, `p ∈ C₀`, or neither!
        by_cases hpA : ∃ k : Fin δ, p = (eA₀ k).1
        · obtain ⟨k, rfl⟩ := hpA
          -- Only `r = (eA₀ k).1` and `r = (eC₀ k).1` contribute to the sum!
          have hsum : ∑ r : Fin N, ((if (eA₀ k).1 = r then (1 : ℂ) else 0) +
                Complex.I * (B_star (eA₀ k).1 r : ℂ)) * R₀ r q =
              R₀ (eA₀ k).1 q + Complex.I * R₀ (eC₀ k).1 q := by
            have hne_pair : (eA₀ k).1 ≠ (eC₀ k).1 := hAC_disj k k
            rw [← Finset.sum_subset (s₁ := {(eA₀ k).1, (eC₀ k).1}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne_pair]
              have hB1 : B_star (eA₀ k).1 (eA₀ k).1 = 0 := by
                dsimp only [B_star]; rw [if_neg]
                rintro ⟨k', ⟨_, h⟩ | ⟨h, _⟩⟩ <;> exact hAC_disj _ _ (by first | exact h | exact h.symm)
              have hB2 : B_star (eA₀ k).1 (eC₀ k).1 = 1 := by
                dsimp only [B_star]; rw [if_pos ⟨k, Or.inl ⟨rfl, rfl⟩⟩]
              simp [hB1, hB2, hne_pair]
            · intro r _ hr
              have hr1 : (eA₀ k).1 ≠ r := fun h => hr (by simp [h])
              have hr2 : r ≠ (eC₀ k).1 := fun h => hr (by simp [h])
              have hB0 : B_star (eA₀ k).1 r = 0 := by
                dsimp only [B_star]; rw [if_neg]
                rintro ⟨k', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                · have hk' : k = k' := eA₀.injective (Subtype.ext h1)
                  exact hr2 (hk' ▸ h2)
                · exact hAC_disj k k' h1
              simp [hr1, hB0]
          rw [hsum]
          by_cases hq1 : q = (eA₀ k).1
          · subst hq1
            have h1 : R₀ (eA₀ k).1 (eA₀ k).1 = 1 / 2 := by
              dsimp only [R₀]; rw [if_pos ⟨k, rfl, rfl⟩]
            have h2 : R₀ (eC₀ k).1 (eA₀ k).1 = -(Complex.I / 2) := by
              dsimp only [R₀]
              rw [if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k' k h.symm),
                if_neg (by rintro ⟨k', _, h⟩; exact hAC_disj k k' h),
                if_pos ⟨k, Or.inr ⟨rfl, rfl⟩⟩]
            rw [h1, h2, if_pos rfl]
            ring_nf; rw [Complex.I_sq]; norm_num
          · by_cases hq2 : q = (eC₀ k).1
            · subst hq2
              have h1 : R₀ (eA₀ k).1 (eC₀ k).1 = -(Complex.I / 2) := by
                dsimp only [R₀]
                rw [if_neg (by rintro ⟨k', _, h⟩; exact hAC_disj k' k h.symm),
                  if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k k' h),
                  if_pos ⟨k, Or.inl ⟨rfl, rfl⟩⟩]
              have h2 : R₀ (eC₀ k).1 (eC₀ k).1 = 1 / 2 := by
                dsimp only [R₀]
                rw [if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k' k h.symm),
                  if_pos ⟨k, rfl, rfl⟩]
              rw [h1, h2, if_neg (hAC_disj k k)]
              ring
            · have h1 : R₀ (eA₀ k).1 q = 0 := by
                dsimp only [R₀]
                have hnot3 : ¬ ∃ k' : Fin δ, ((eA₀ k).1 = (eA₀ k').1 ∧ q = (eC₀ k').1) ∨
                    ((eA₀ k).1 = (eC₀ k').1 ∧ q = (eA₀ k').1) := by
                  rintro ⟨k', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · exact hq2 (h2.trans (eA₀.injective (Subtype.ext h1) ▸ rfl))
                  · exact hAC_disj k k' h1
                rw [if_neg (by rintro ⟨k', h1, h2⟩; exact hq1 (h2.trans (eA₀.injective (Subtype.ext h1) ▸ rfl))),
                  if_neg (by rintro ⟨k', h1, _⟩; exact hAC_disj k k' h1),
                  if_neg hnot3, if_neg (Ne.symm hq1)]
              have h2 : R₀ (eC₀ k).1 q = 0 := by
                dsimp only [R₀]
                have hnot3 : ¬ ∃ k' : Fin δ, ((eC₀ k).1 = (eA₀ k').1 ∧ q = (eC₀ k').1) ∨
                    ((eC₀ k).1 = (eC₀ k').1 ∧ q = (eA₀ k').1) := by
                  rintro ⟨k', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                  · exact hAC_disj k' k h1.symm
                  · exact hq1 (h2.trans (eC₀.injective (Subtype.ext h1) ▸ rfl))
                rw [if_neg (by rintro ⟨k', h1, _⟩; exact hAC_disj k' k h1.symm),
                  if_neg (by rintro ⟨k', h1, h2⟩; exact hq2 (h2.trans (eC₀.injective (Subtype.ext h1) ▸ rfl))),
                  if_neg hnot3, if_neg (Ne.symm hq2)]
              rw [h1, h2, if_neg (Ne.symm hq1)]; ring
        · by_cases hpC : ∃ k : Fin δ, p = (eC₀ k).1
          · obtain ⟨k, rfl⟩ := hpC
            have hsum : ∑ r : Fin N, ((if (eC₀ k).1 = r then (1 : ℂ) else 0) +
                  Complex.I * (B_star (eC₀ k).1 r : ℂ)) * R₀ r q =
                R₀ (eC₀ k).1 q + Complex.I * R₀ (eA₀ k).1 q := by
              have hne_pair : (eC₀ k).1 ≠ (eA₀ k).1 := (hAC_disj k k).symm
              rw [← Finset.sum_subset (s₁ := {(eC₀ k).1, (eA₀ k).1}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hne_pair]
                have hB1 : B_star (eC₀ k).1 (eC₀ k).1 = 0 := by
                  dsimp only [B_star]; rw [if_neg]
                  rintro ⟨k', ⟨h, _⟩ | ⟨_, h⟩⟩ <;> exact hAC_disj _ _ (by first | exact h.symm | exact h)
                have hB2 : B_star (eC₀ k).1 (eA₀ k).1 = 1 := by
                  dsimp only [B_star]; rw [if_pos ⟨k, Or.inr ⟨rfl, rfl⟩⟩]
                simp [hB1, hB2, hne_pair]
              · intro r _ hr
                have hr1 : (eC₀ k).1 ≠ r := fun h => hr (by simp [h])
                have hr2 : r ≠ (eA₀ k).1 := fun h => hr (by simp [h])
                have hB0 : B_star (eC₀ k).1 r = 0 := by
                  dsimp only [B_star]; rw [if_neg]
                  rintro ⟨k', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                  · exact hAC_disj k' k h1.symm
                  · have hk' : k = k' := eC₀.injective (Subtype.ext h1)
                    exact hr2 (hk' ▸ h2)
                simp [hr1, hB0]
            rw [hsum]
            by_cases hq1 : q = (eC₀ k).1
            · subst hq1
              have h1 : R₀ (eC₀ k).1 (eC₀ k).1 = 1 / 2 := by
                dsimp only [R₀]
                rw [if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k' k h.symm),
                  if_pos ⟨k, rfl, rfl⟩]
              have h2 : R₀ (eA₀ k).1 (eC₀ k).1 = -(Complex.I / 2) := by
                dsimp only [R₀]
                rw [if_neg (by rintro ⟨k', _, h⟩; exact hAC_disj k' k h.symm),
                  if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k k' h),
                  if_pos ⟨k, Or.inl ⟨rfl, rfl⟩⟩]
              rw [h1, h2, if_pos rfl]
              ring_nf; rw [Complex.I_sq]; norm_num
            · by_cases hq2 : q = (eA₀ k).1
              · subst hq2
                have h1 : R₀ (eC₀ k).1 (eA₀ k).1 = -(Complex.I / 2) := by
                  dsimp only [R₀]
                  rw [if_neg (by rintro ⟨k', h, _⟩; exact hAC_disj k' k h.symm),
                    if_neg (by rintro ⟨k', _, h⟩; exact hAC_disj k k' h),
                    if_pos ⟨k, Or.inr ⟨rfl, rfl⟩⟩]
                have h2 : R₀ (eA₀ k).1 (eA₀ k).1 = 1 / 2 := by
                  dsimp only [R₀]; rw [if_pos ⟨k, rfl, rfl⟩]
                rw [h1, h2, if_neg (hAC_disj k k).symm]
                ring
              · have h1 : R₀ (eC₀ k).1 q = 0 := by
                  dsimp only [R₀]
                  have hnot3 : ¬ ∃ k' : Fin δ, ((eC₀ k).1 = (eA₀ k').1 ∧ q = (eC₀ k').1) ∨
                      ((eC₀ k).1 = (eC₀ k').1 ∧ q = (eA₀ k').1) := by
                    rintro ⟨k', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
                    · exact hAC_disj k' k h1.symm
                    · exact hq2 (h2.trans (eC₀.injective (Subtype.ext h1) ▸ rfl))
                  rw [if_neg (by rintro ⟨k', h1, _⟩; exact hAC_disj k' k h1.symm),
                    if_neg (by rintro ⟨k', h1, h2⟩; exact hq1 (h2.trans (eC₀.injective (Subtype.ext h1) ▸ rfl))),
                    if_neg hnot3, if_neg (Ne.symm hq1)]
                have h2 : R₀ (eA₀ k).1 q = 0 := by
                  dsimp only [R₀]
                  have hnot3 : ¬ ∃ k' : Fin δ, ((eA₀ k).1 = (eA₀ k').1 ∧ q = (eC₀ k').1) ∨
                      ((eA₀ k).1 = (eC₀ k').1 ∧ q = (eA₀ k').1) := by
                    rintro ⟨k', ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                    · exact hq1 (h2.trans (eA₀.injective (Subtype.ext h1) ▸ rfl))
                    · exact hAC_disj k k' h1
                  rw [if_neg (by rintro ⟨k', h1, h2⟩; exact hq2 (h2.trans (eA₀.injective (Subtype.ext h1) ▸ rfl))),
                    if_neg (by rintro ⟨k', h1, _⟩; exact hAC_disj k k' h1),
                    if_neg hnot3, if_neg (Ne.symm hq2)]
                rw [h1, h2, if_neg (Ne.symm hq1)]; ring
          · -- Neither `p ∈ A₀` nor `p ∈ C₀`: `B_star p r = 0` for all `r`!
            have hB0 : ∀ r, B_star p r = 0 := by
              intro r; dsimp only [B_star]; rw [if_neg]
              rintro ⟨k, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · exact hpA ⟨k, h1⟩
              · exact hpC ⟨k, h1⟩
            simp_rw [hB0, Complex.ofReal_zero, mul_zero, add_zero]
            rw [Finset.sum_eq_single p]
            · simp only [↓reduceIte, one_mul]
              dsimp only [R₀]
              rw [if_neg (by rintro ⟨k, h, _⟩; exact hpA ⟨k, h⟩),
                if_neg (by rintro ⟨k, h, _⟩; exact hpC ⟨k, h⟩),
                if_neg (by rintro ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩; exact hpA ⟨k, h⟩; exact hpC ⟨k, h⟩)]
            · intro r _ hr; simp [Ne.symm hr]
            · intro h'; exact absurd (Finset.mem_univ _) h'
      have hR_eq : resolvent B_star = R₀ := by
        have h1 := congrArg (fun X => resolvent B_star * X) hmul
        rw [Matrix.mul_one, ← Matrix.mul_assoc, resolvent_mul_one_add_I hB_star_symm,
          Matrix.one_mul] at h1
        exact h1.symm
      intro p q
      exact congrFun (congrFun hR_eq p) q
    -- Therefore `effChannel H0 F Gmat B_star` is diagonal on the first `m` entries:
    -- `1` for `k < s`, `-I / 2` for `s ≤ k < m`, and `0` elsewhere!
    have hH_star_diag : ∀ (i : Fin N_R) (j : Fin M),
        effChannel H0 F Gmat B_star i j =
          if hi : i.1 < m then
            if i.1 = j.1 then (if i.1 < s then (1 : ℂ) else -(Complex.I / 2)) else 0
          else 0 := by
      intro i j
      rw [heff_apply B_star i j]
      by_cases hi : i.1 < m
      · rw [dif_pos hi, dif_pos hi]
        by_cases hj : j.1 < m
        · rw [dif_pos hj]
          have hSA_disj : ∀ (k₁ : Fin s) (k₂ : Fin δ), (eS k₁).1 ≠ (eA₀ k₂).1 := fun k₁ k₂ h =>
            Finset.disjoint_left.mp hpart.1 (hA₀_sub (eA₀ k₂).2) (h ▸ (eS k₁).2)
          have hSC_disj : ∀ (k₁ : Fin s) (k₂ : Fin δ), (eS k₁).1 ≠ (eC₀ k₂).1 := fun k₁ k₂ h =>
            Finset.disjoint_left.mp hpart.2.2.1 (eS k₁).2 (h ▸ hC₀_sub (eC₀ k₂).2)
          have hAC_disj : ∀ (k₁ k₂ : Fin δ), (eA₀ k₁).1 ≠ (eC₀ k₂).1 := fun k₁ k₂ h =>
            Finset.disjoint_left.mp hpart.2.1 (hA₀_sub (eA₀ k₁).2) (h ▸ hC₀_sub (eC₀ k₂).2)
          by_cases his : i.1 < s
          · by_cases hjs : j.1 < s
            · have hr : rowPort ⟨i.1, hi⟩ = (eS ⟨i.1, his⟩).1 := dif_pos his
              have hc : colPort ⟨j.1, hj⟩ = (eS ⟨j.1, hjs⟩).1 := dif_pos hjs
              rw [hr, hc, hR_star_def, if_pos his]
              have hn1 : ¬ ∃ k : Fin δ, (eS ⟨i.1, his⟩).1 = (eA₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eA₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hSA_disj _ k h
              have hn2 : ¬ ∃ k : Fin δ, (eS ⟨i.1, his⟩).1 = (eC₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eC₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hSC_disj _ k h
              have hn3 : ¬ ∃ k : Fin δ,
                  ((eS ⟨i.1, his⟩).1 = (eA₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eC₀ k).1) ∨
                  ((eS ⟨i.1, his⟩).1 = (eC₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eA₀ k).1) := by
                rintro ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact hSA_disj _ k h
                · exact hSC_disj _ k h
              rw [if_neg hn1, if_neg hn2, if_neg hn3]
              by_cases hij : i.1 = j.1
              · have hfeq : (⟨i.1, his⟩ : Fin s) = ⟨j.1, hjs⟩ := Fin.ext hij
                rw [if_pos hij, if_pos (by rw [hfeq])]
              · rw [if_neg hij, if_neg (fun h => hij (congrArg (Fin.val (n := s)) (eS.injective (Subtype.ext h))))]
            · have hij : i.1 ≠ j.1 := by omega
              have hr : rowPort ⟨i.1, hi⟩ = (eS ⟨i.1, his⟩).1 := dif_pos his
              have hc : colPort ⟨j.1, hj⟩ = (eC₀ ⟨j.1 - s, by omega⟩).1 := dif_neg hjs
              rw [hr, hc, hR_star_def, if_neg hij]
              have hn1 : ¬ ∃ k : Fin δ, (eS ⟨i.1, his⟩).1 = (eA₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eA₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hSA_disj _ k h
              have hn2 : ¬ ∃ k : Fin δ, (eS ⟨i.1, his⟩).1 = (eC₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eC₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hSC_disj _ k h
              have hn3 : ¬ ∃ k : Fin δ,
                  ((eS ⟨i.1, his⟩).1 = (eA₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eC₀ k).1) ∨
                  ((eS ⟨i.1, his⟩).1 = (eC₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eA₀ k).1) := by
                rintro ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩
                · exact hSA_disj _ k h
                · exact hSC_disj _ k h
              rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg (hSC_disj _ _)]
          · by_cases hjs : j.1 < s
            · have hij : i.1 ≠ j.1 := by omega
              have hr : rowPort ⟨i.1, hi⟩ = (eA₀ ⟨i.1 - s, by omega⟩).1 := dif_neg his
              have hc : colPort ⟨j.1, hj⟩ = (eS ⟨j.1, hjs⟩).1 := dif_pos hjs
              rw [hr, hc, hR_star_def, if_neg hij]
              have hn1 : ¬ ∃ k : Fin δ, (eA₀ ⟨i.1 - s, by omega⟩).1 = (eA₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eA₀ k).1 := by
                rintro ⟨k, _, h⟩; exact hSA_disj ⟨j.1, hjs⟩ k h
              have hn2 : ¬ ∃ k : Fin δ, (eA₀ ⟨i.1 - s, by omega⟩).1 = (eC₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eC₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hAC_disj _ k h
              have hn3 : ¬ ∃ k : Fin δ,
                  ((eA₀ ⟨i.1 - s, by omega⟩).1 = (eA₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eC₀ k).1) ∨
                  ((eA₀ ⟨i.1 - s, by omega⟩).1 = (eC₀ k).1 ∧ (eS ⟨j.1, hjs⟩).1 = (eA₀ k).1) := by
                rintro ⟨k, ⟨_, h⟩ | ⟨h, _⟩⟩
                · exact hSC_disj _ k h
                · exact hAC_disj _ k h
              rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg (hSA_disj _ _).symm]
            · have hr : rowPort ⟨i.1, hi⟩ = (eA₀ ⟨i.1 - s, by omega⟩).1 := dif_neg his
              have hc : colPort ⟨j.1, hj⟩ = (eC₀ ⟨j.1 - s, by omega⟩).1 := dif_neg hjs
              rw [hr, hc, hR_star_def, if_neg his]
              have hn1 : ¬ ∃ k : Fin δ, (eA₀ ⟨i.1 - s, by omega⟩).1 = (eA₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eA₀ k).1 := by
                rintro ⟨k, _, h⟩; exact hAC_disj k _ h.symm
              have hn2 : ¬ ∃ k : Fin δ, (eA₀ ⟨i.1 - s, by omega⟩).1 = (eC₀ k).1 ∧ (eC₀ ⟨j.1 - s, by omega⟩).1 = (eC₀ k).1 := by
                rintro ⟨k, h, _⟩; exact hAC_disj _ k h
              rw [if_neg hn1, if_neg hn2]
              by_cases hij : i.1 = j.1
              · have his_lt : i.1 - s < δ := by dsimp only [m] at hi; omega
                have hjs_lt : j.1 - s < δ := by dsimp only [m] at hj; omega
                have hjs_eq : (⟨j.1 - s, hjs_lt⟩ : Fin δ) = ⟨i.1 - s, his_lt⟩ :=
                  Fin.ext (congrArg (· - s) hij.symm)
                rw [if_pos hij, if_pos ⟨⟨i.1 - s, his_lt⟩, Or.inl ⟨rfl, by rw [hjs_eq]⟩⟩]
              · have his_lt : i.1 - s < δ := by dsimp only [m] at hi; omega
                have hjs_lt : j.1 - s < δ := by dsimp only [m] at hj; omega
                have hnot3 : ¬ ∃ k : Fin δ,
                    ((eA₀ ⟨i.1 - s, his_lt⟩).1 = (eA₀ k).1 ∧ (eC₀ ⟨j.1 - s, hjs_lt⟩).1 = (eC₀ k).1) ∨
                    ((eA₀ ⟨i.1 - s, his_lt⟩).1 = (eC₀ k).1 ∧ (eC₀ ⟨j.1 - s, hjs_lt⟩).1 = (eA₀ k).1) := by
                  rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
                  · have hk1 : i.1 - s = k.1 := congrArg (Fin.val (n := δ)) (eA₀.injective (Subtype.ext h1))
                    have hk2 : j.1 - s = k.1 := congrArg (Fin.val (n := δ)) (eC₀.injective (Subtype.ext h2))
                    omega
                  · exact hAC_disj _ k h1
                rw [if_neg hij, if_neg hnot3, if_neg (hAC_disj _ _)]
        · rw [dif_neg hj, if_neg (by omega)]
      · rw [dif_neg hi, dif_neg hi]
    -- Now take `K = m * log (4 * m)` and diagonal covariance `Q_* = diag(P/m on first m rows, 0 else)`!
    refine ⟨(m : ℝ) * Real.log (4 * (m : ℝ)), H0, F, Gmat,
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        linarith)),
      hFG_op, fun P hP => ?_⟩
    -- Lower bound `C_star P ≥ m * log(1 + P / (4m))`!
    let Q_star : Matrix (Fin N_R) (Fin N_R) ℂ :=
      Matrix.diagonal (fun i : Fin N_R => if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0)
    have hQ_star_adm : IsAdmissibleCov user P Q_star := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]
        intro i
        split_ifs
        · exact_mod_cast div_nonneg hP.le (Nat.cast_nonneg m)
        · exact le_rfl
      · intro i j hij
        have hne : i ≠ j := fun h => hij (h ▸ rfl)
        simp [Q_star, Matrix.diagonal_apply_ne _ hne]
      · rw [Matrix.trace_diagonal, Complex.re_sum]
        have hre_if : ∀ i : Fin N_R,
            (if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0).re =
            if i.1 < m then P / (m : ℝ) else 0 := fun i => by split_ifs <;> simp
        simp_rw [hre_if, ← Finset.sum_filter]
        have hcard_f : (Finset.univ.filter (fun i : Fin N_R => i.1 < m)).card = m := by
          have : (Finset.univ.filter (fun i : Fin N_R => i.1 < m)).card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := m)) heq)
            · intro k _; exact ⟨⟨k.1, lt_of_lt_of_le k.2 hm_le_NR⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_const, hcard_f, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    have hC_star_ge : (m : ℝ) * Real.log (1 + P / (4 * (m : ℝ))) ≤ C_star user H0 F Gmat P := by
      have hmem : capObj (effChannel H0 F Gmat B_star) Q_star ≤ C_star user H0 F Gmat P := by
        unfold C_star C_cont capacity
        refine le_csSup (capacity_bddAbove user H0 F Gmat hP.le
          (fun B ⟨t, ht⟩ => ht ▸ (physicalB_isGraphSymm t).1)) ?_
        exact ⟨B_star, hB_star_mem, Q_star, hQ_star_adm, rfl⟩
      -- Compute `capObj (effChannel H0 F Gmat B_star) Q_star`!
      have hdiag_mat : (1 : Matrix (Fin M) (Fin M) ℂ) +
          (effChannel H0 F Gmat B_star)ᴴ * Q_star * effChannel H0 F Gmat B_star =
          Matrix.diagonal (fun j : Fin M =>
            if j.1 < m then
              if j.1 < s then ((1 + P / (m : ℝ) : ℝ) : ℂ)
              else ((1 + P / (4 * (m : ℝ)) : ℝ) : ℂ)
            else 1) := by
        ext j₁ j₂
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q_star,
          Matrix.diagonal_apply, Matrix.one_apply, hH_star_diag]
        by_cases h12 : j₁ = j₂
        · subst h12
          simp only [↓reduceIte]
          by_cases hjm : j₁.1 < m
          · rw [if_pos hjm]
            -- Only `i = ⟨j₁.1, _⟩` contributes!
            let i₀ : Fin N_R := ⟨j₁.1, lt_of_lt_of_le hjm hm_le_NR⟩
            have hsum : ∑ i : Fin N_R,
                  (∑ x : Fin N_R,
                    star (if hi : x.1 < m then if x.1 = j₁.1 then if x.1 < s then (1 : ℂ) else -(Complex.I / 2) else 0 else 0) *
                    (if x = i then if x.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0 else 0)) *
                  (if hi : i.1 < m then if i.1 = j₁.1 then if i.1 < s then (1 : ℂ) else -(Complex.I / 2) else 0 else 0) =
                if j₁.1 < s then ((P / (m : ℝ) : ℝ) : ℂ) else ((P / (4 * (m : ℝ)) : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single i₀]
              · rw [Finset.sum_eq_single i₀]
                · simp only [i₀, hjm, ↓reduceDIte, ↓reduceIte]
                  by_cases hjs : j₁.1 < s
                  · simp [hjs]
                  · simp only [hjs, ↓reduceIte, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
                      map_ofNat]
                    have : (-(-Complex.I / 2)) * ((P / (m : ℝ) : ℝ) : ℂ) * (-(Complex.I / 2)) =
                        ((P / (4 * (m : ℝ)) : ℝ) : ℂ) := by
                      push_cast; ring_nf; rw [Complex.I_sq]; ring
                    exact this
                · intro x _ hx; simp [hx]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · intro i _ hi
                have hne : i.1 ≠ j₁.1 := fun h => hi (Fin.ext h)
                simp [hne]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            rw [hsum]
            split_ifs <;> push_cast <;> ring
          · rw [if_neg hjm]
            have hsum0 : ∑ i : Fin N_R,
                (∑ x : Fin N_R,
                  star (if hi : x.1 < m then if x.1 = j₁.1 then if x.1 < s then (1 : ℂ) else -(Complex.I / 2) else 0 else 0) *
                  (if x = i then if x.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0 else 0)) *
                (if hi : i.1 < m then if i.1 = j₁.1 then if i.1 < s then (1 : ℂ) else -(Complex.I / 2) else 0 else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hi : i.1 < m
              · have hne : i.1 ≠ j₁.1 := by omega
                simp [hi, hne]
              · simp [hi]
            rw [hsum0, add_zero]
        · simp only [if_neg h12, zero_add]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i.1 < m
          · by_cases hij2 : i.1 = j₂.1
            · have hij1 : i.1 ≠ j₁.1 := fun h => h12 (Fin.ext (h.symm.trans hij2))
              have hinner0 : ∑ x : Fin N_R,
                  star (if hx : x.1 < m then if x.1 = j₁.1 then if x.1 < s then (1 : ℂ) else -(Complex.I / 2) else 0 else 0) *
                  (if x = i then if x.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0 else 0) = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxi : x = i
                · subst hxi; simp [hi, hij1]
                · simp [hxi]
              rw [hinner0, zero_mul]
            · simp [hi, hij2]
          · simp [hi]
      have hdet_ge : (1 + P / (4 * (m : ℝ))) ^ m ≤
          ((1 + (effChannel H0 F Gmat B_star)ᴴ * Q_star * effChannel H0 F Gmat B_star).det).re := by
        rw [hdiag_mat, Matrix.det_diagonal]
        have hre : (∏ j : Fin M, (if j.1 < m then
              if j.1 < s then ((1 + P / (m : ℝ) : ℝ) : ℂ) else ((1 + P / (4 * (m : ℝ)) : ℝ) : ℂ)
              else (1 : ℂ))).re =
            ∏ j : Fin M, (if j.1 < m then
              if j.1 < s then (1 + P / (m : ℝ)) else (1 + P / (4 * (m : ℝ))) else 1) := by
          have hcast : ∀ j : Fin M,
              (if j.1 < m then
                if j.1 < s then ((1 + P / (m : ℝ) : ℝ) : ℂ) else ((1 + P / (4 * (m : ℝ)) : ℝ) : ℂ)
                else (1 : ℂ)) =
              Complex.ofReal (if j.1 < m then
                if j.1 < s then (1 + P / (m : ℝ)) else (1 + P / (4 * (m : ℝ))) else (1 : ℝ)) := by
            intro j
            by_cases h1 : j.1 < m
            · rw [if_pos h1, if_pos h1]
              by_cases h2 : j.1 < s
              · rw [if_pos h2, if_pos h2]
              · rw [if_neg h2, if_neg h2]
            · rw [if_neg h1, if_neg h1, Complex.ofReal_one]
          rw [Finset.prod_congr rfl (fun j _ => hcast j), ← Complex.ofReal_prod, Complex.ofReal_re]
        rw [hre]
        have hfilt : ∏ j : Fin M, (if j.1 < m then
              if j.1 < s then (1 + P / (m : ℝ)) else (1 + P / (4 * (m : ℝ))) else 1) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin M => j.1 < m),
              (if j.1 < s then (1 + P / (m : ℝ)) else (1 + P / (4 * (m : ℝ)))) :=
          (Finset.prod_filter (p := fun j : Fin M => j.1 < m) _).symm
        rw [hfilt]
        have hcard_f : (Finset.univ.filter (fun j : Fin M => j.1 < m)).card = m := by
          have : (Finset.univ.filter (fun j : Fin M => j.1 < m)).card = (Finset.univ : Finset (Fin m)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ heq; exact Fin.ext (congrArg (Fin.val (n := m)) heq)
            · intro k _; exact ⟨⟨k.1, lt_of_lt_of_le k.2 hm_le_M⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_fin]
        have hbase_nn : 0 ≤ 1 + P / (4 * (m : ℝ)) := by
          have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          exact add_nonneg zero_le_one (div_nonneg hP.le (by linarith))
        have hprod_ge : ∀ t : Finset (Fin M),
            (1 + P / (4 * (m : ℝ))) ^ t.card ≤
              ∏ j ∈ t, (if j.1 < s then (1 + P / (m : ℝ)) else (1 + P / (4 * (m : ℝ)))) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            have hle : 1 + P / (4 * (m : ℝ)) ≤
                if a.1 < s then 1 + P / (m : ℝ) else 1 + P / (4 * (m : ℝ)) := by
              split_ifs
              · have : P / (4 * (m : ℝ)) ≤ P / (m : ℝ) := by
                  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
                  rw [div_le_div_iff₀ (by linarith) hm_r]
                  nlinarith
                linarith
              · exact le_rfl
            have hnn_rhs : 0 ≤ if a.1 < s then 1 + P / (m : ℝ) else 1 + P / (4 * (m : ℝ)) :=
              le_trans hbase_nn hle
            exact mul_le_mul hle ih (pow_nonneg hbase_nn _) hnn_rhs
        have hfinal := hprod_ge (Finset.univ.filter (fun j : Fin M => j.1 < m))
        rwa [hcard_f] at hfinal
      have hlog_ge : (m : ℝ) * Real.log (1 + P / (4 * (m : ℝ))) ≤
          capObj (effChannel H0 F Gmat B_star) Q_star := by
        unfold capObj
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hdet_ge
      exact le_trans hlog_ge hmem
    -- Combine: `L_cont(P) ≥ m log(1 + P/(4m)) - s log(1 + P) ≥ δ log(1 + P) - m log(4m)`!
    have hlog_step : (1 + P) / (4 * (m : ℝ)) ≤ 1 + P / (4 * (m : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
    have h4m_pos : 0 < 4 * (m : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hm_pos)
    have hlog_ineq : Real.log (1 + P) - Real.log (4 * (m : ℝ)) ≤ Real.log (1 + P / (4 * (m : ℝ))) := by
      rw [← Real.log_div (by linarith) h4m_pos.ne']
      exact Real.log_le_log (div_pos (by linarith) h4m_pos) hlog_step
    have hG_ub := hG_upper P hP
    unfold L_cont
    have hm_cast : (m : ℝ) = (s : ℝ) + (δ : ℝ) := Nat.cast_add s δ
    have hm_mul : (m : ℝ) * Real.log (1 + P) = (s : ℝ) * Real.log (1 + P) + (δ : ℝ) * Real.log (1 + P) := by
      rw [hm_cast, add_mul]
    have hmul_log : (m : ℝ) * (Real.log (1 + P) - Real.log (4 * (m : ℝ))) ≤
        (m : ℝ) * Real.log (1 + P / (4 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_ineq (Nat.cast_nonneg m)
    linarith

/-- **Theorem 1 (Matching Lower Bound, Binary Tuning)**: Immediate from `C_bin ≤ C_cont`. -/
theorem theorem1_lower_bound_bin {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) :
    ∃ (K : ℝ) (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
      (Gmat : Matrix (Fin N) (Fin M) ℂ),
      0 ≤ K ∧ opNorm F * opNorm Gmat ≤ 1 ∧
      ∀ P : ℝ, 0 < P →
        (cutPrelog G (D_dim M N_R) : ℝ) * Real.log (1 + P) - K ≤
          L_bin user G ch H0 F Gmat P := by
  obtain ⟨K, H0, F, Gmat, hK, hFG, hbound⟩ := theorem1_lower_bound_cont (M := M) (N_R := N_R) user G
  refine ⟨K, H0, F, Gmat, hK, hFG, fun P hP => ?_⟩
  have hbin_le_cont : C_bin user G ch H0 F Gmat P ≤ C_cont user G H0 F Gmat P := by
    unfold C_bin C_cont capacity
    refine csSup_le_csSup ?_ ?_ ?_
    · exact capacity_bddAbove user H0 F Gmat hP.le (fun B ⟨t, ht⟩ => ht ▸ (physicalB_isGraphSymm t).1)
    · refine ⟨capObj (effChannel H0 F Gmat (physicalB ch.val0)) 0,
        physicalB ch.val0, ⟨ch.val0, fun _ => Or.inl rfl, rfl⟩, 0,
        ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simpa using hP.le⟩, rfl⟩
    · rintro r ⟨B, ⟨t, _, rfl⟩, Q, hQ, rfl⟩
      exact ⟨physicalB t, ⟨t, rfl⟩, Q, hQ, rfl⟩
  have h1 := hbound P hP
  unfold L_cont at h1
  unfold L_bin
  linarith

/-- Scaling `(H0, F)` by `g > 0` replaces power `P` by `g² * P` in `capacity`. -/
lemma capacity_scale {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
    (Gmat : Matrix (Fin N) (Fin M) ℂ) (P : ℝ) {g : ℝ} (hg : 0 < g)
    (S : Set (Matrix (Fin N) (Fin N) ℝ)) :
    capacity user ((g : ℂ) • H0) ((g : ℂ) • F) Gmat P S =
      capacity user H0 F Gmat (g ^ 2 * P) S := by
  unfold capacity
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨B, hB, Q, hQ, rfl⟩
    refine ⟨B, hB, ((g ^ 2 : ℝ) : ℂ) • Q, ?_, ?_⟩
    · refine ⟨hQ.1.smul (by positivity), fun i j hij => by simp [hQ.2.1 i j hij], ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left hQ.2.2 (sq_nonneg g)
    · have hsc : effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B =
          (g : ℂ) • effChannel H0 F Gmat B := by
        unfold effChannel
        rw [smul_add, Matrix.smul_mul, Matrix.smul_mul]
      have hEq : (effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B)ᴴ * Q *
            effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B =
          (effChannel H0 F Gmat B)ᴴ * (((g ^ 2 : ℝ) : ℂ) • Q) * effChannel H0 F Gmat B := by
        rw [hsc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1
        push_cast; ring
      unfold capObj; rw [hEq]
  · rintro ⟨B, hB, Q, hQ, rfl⟩
    refine ⟨B, hB, (((g ^ 2)⁻¹ : ℝ) : ℂ) • Q, ?_, ?_⟩
    · refine ⟨hQ.1.smul (by positivity), fun i j hij => by simp [hQ.2.1 i j hij], ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hQ.2.2 (inv_nonneg.mpr (sq_nonneg g))
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hg.ne'), one_mul] at h1
    · have hsc : effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B =
          (g : ℂ) • effChannel H0 F Gmat B := by
        unfold effChannel
        rw [smul_add, Matrix.smul_mul, Matrix.smul_mul]
      have hEq : (effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B)ᴴ *
            ((((g ^ 2)⁻¹ : ℝ) : ℂ) • Q) * effChannel ((g : ℂ) • H0) ((g : ℂ) • F) Gmat B =
          (effChannel H0 F Gmat B)ᴴ * Q * effChannel H0 F Gmat B := by
        rw [hsc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
          Complex.star_def, Complex.conj_ofReal]
        have h1 : (g : ℂ) * (g : ℂ) * (((g ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
          have : g * g * (g ^ 2)⁻¹ = 1 := by field_simp [hg.ne']
          exact_mod_cast this
        rw [h1, one_smul]
      unfold capObj; rw [hEq]

/-- **Theorem 1 (Unbounded-Link Dichotomy, Continuous Tuning)**: At any fixed `P > 0`,
the supremum of `L_cont` over all `(H0, F, Gmat)` is finite iff `G` is `d`-vertex-connected. -/
theorem theorem1_unbounded_iff_d_connected_cont {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (hN : 1 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    {P : ℝ} (hP : 0 < P) :
    BddAbove (Set.range (fun t : Matrix (Fin N_R) (Fin M) ℂ × Matrix (Fin N_R) (Fin N) ℂ ×
        Matrix (Fin N) (Fin M) ℂ => L_cont user G t.1 t.2.1 t.2.2 P)) ↔
      IsVertexConnected G (d_conn N M N_R) := by
  rw [← cutPrelog_eq_zero_iff_d_connected G hN hM hNR]
  constructor
  · rintro ⟨B_ub, hB_ub⟩
    by_contra hδ_ne
    have hδ_ge1 : (1 : ℝ) ≤ (cutPrelog G (D_dim M N_R) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hδ_ne
    obtain ⟨K, H0, F, Gmat, _, _, hlb⟩ := theorem1_lower_bound_cont (M := M) (N_R := N_R) user G
    -- Choose `g > 0` so large that `log(1 + g² * P) > B_ub + K`!
    let g : ℝ := Real.sqrt ((Real.exp (B_ub + K + 1)) / P) + 1
    have hg_pos : 0 < g := by positivity
    have hscaled : L_cont user G ((g : ℂ) • H0) ((g : ℂ) • F) Gmat P =
        L_cont user G H0 F Gmat (g ^ 2 * P) := by
      unfold L_cont C_star C_cont
      rw [capacity_scale user H0 F Gmat P hg_pos, capacity_scale user H0 F Gmat P hg_pos]
    have hle_ub : L_cont user G H0 F Gmat (g ^ 2 * P) ≤ B_ub := by
      rw [← hscaled]
      exact hB_ub ⟨((g : ℂ) • H0, (g : ℂ) • F, Gmat), rfl⟩
    have hge_lb := hlb (g ^ 2 * P) (by positivity)
    have hlog_big : B_ub + K + 1 ≤ Real.log (1 + g ^ 2 * P) := by
      rw [← Real.log_exp (B_ub + K + 1)]
      refine Real.log_le_log (Real.exp_pos _) ?_
      have hg2 : Real.exp (B_ub + K + 1) / P ≤ g ^ 2 := by
        have h1 : Real.sqrt (Real.exp (B_ub + K + 1) / P) ≤ g := by dsimp [g]; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right hg2 hP.le
      rw [div_mul_cancel₀ _ hP.ne'] at h3
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + g ^ 2 * P) := Real.log_nonneg (by nlinarith [sq_nonneg g])
    nlinarith
  · intro hδ0
    obtain ⟨K, _, hub⟩ := theorem1_upper_bound_cont (M := M) (N_R := N_R) user G
    refine ⟨K, ?_⟩
    rintro _ ⟨⟨H0, F, Gmat⟩, rfl⟩
    have h1 := hub P hP.le H0 F Gmat
    rw [hδ0] at h1
    simpa using h1

/-- **Theorem 1 (Unbounded-Link Dichotomy, Binary Tuning)**: Same dichotomy for binary tuning. -/
theorem theorem1_unbounded_iff_d_connected_bin {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (G : SimpleGraph (Fin N)) (ch : BinaryChoices G) (hN : 1 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    {P : ℝ} (hP : 0 < P) :
    BddAbove (Set.range (fun t : Matrix (Fin N_R) (Fin M) ℂ × Matrix (Fin N_R) (Fin N) ℂ ×
        Matrix (Fin N) (Fin M) ℂ => L_bin user G ch t.1 t.2.1 t.2.2 P)) ↔
      IsVertexConnected G (d_conn N M N_R) := by
  rw [← cutPrelog_eq_zero_iff_d_connected G hN hM hNR]
  constructor
  · rintro ⟨B_ub, hB_ub⟩
    by_contra hδ_ne
    have hδ_ge1 : (1 : ℝ) ≤ (cutPrelog G (D_dim M N_R) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hδ_ne
    obtain ⟨K, H0, F, Gmat, _, _, hlb⟩ := theorem1_lower_bound_bin (M := M) (N_R := N_R) user G ch
    let g : ℝ := Real.sqrt ((Real.exp (B_ub + K + 1)) / P) + 1
    have hg_pos : 0 < g := by positivity
    have hscaled : L_bin user G ch ((g : ℂ) • H0) ((g : ℂ) • F) Gmat P =
        L_bin user G ch H0 F Gmat (g ^ 2 * P) := by
      unfold L_bin C_star C_cont C_bin
      rw [capacity_scale user H0 F Gmat P hg_pos, capacity_scale user H0 F Gmat P hg_pos]
    have hle_ub : L_bin user G ch H0 F Gmat (g ^ 2 * P) ≤ B_ub := by
      rw [← hscaled]
      exact hB_ub ⟨((g : ℂ) • H0, (g : ℂ) • F, Gmat), rfl⟩
    have hge_lb := hlb (g ^ 2 * P) (by positivity)
    have hlog_big : B_ub + K + 1 ≤ Real.log (1 + g ^ 2 * P) := by
      rw [← Real.log_exp (B_ub + K + 1)]
      refine Real.log_le_log (Real.exp_pos _) ?_
      have hg2 : Real.exp (B_ub + K + 1) / P ≤ g ^ 2 := by
        have h1 : Real.sqrt (Real.exp (B_ub + K + 1) / P) ≤ g := by dsimp [g]; linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have h3 := mul_le_mul_of_nonneg_right hg2 hP.le
      rw [div_mul_cancel₀ _ hP.ne'] at h3
      linarith
    have hlog_nn : 0 ≤ Real.log (1 + g ^ 2 * P) := Real.log_nonneg (by nlinarith [sq_nonneg g])
    nlinarith
  · intro hδ0
    obtain ⟨K, _, hub⟩ := theorem1_upper_bound_bin (M := M) (N_R := N_R) user G ch
    refine ⟨K, ?_⟩
    rintro _ ⟨⟨H0, F, Gmat⟩, rfl⟩
    have h1 := hub P hP.le H0 F Gmat
    rw [hδ0] at h1
    simpa using h1

end InfoTheory.PaperProofs.RisConnectivity
