import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.QTilt

/-!
# Section III (Part 3): Strict Projection Gap via Entropy Submodularity

Formalizes **Lemma 3 (`lem:proj-gap`)**:
- General reusable theorem `proj_gap_of_line_gap`: for any `S_t`-invariant distribution `Q` on
  `D = U^t / diag(U)` (`t = r + 1 ≥ 3`), if every 1-dimensional line `⟨u⟩ ≤ E` satisfies
  `f(⟨u⟩) > H_q(Q) / r`, then every proper nonzero subspace `0 < V < E` satisfies
  `f(V) > (dim V / r) * H_q(Q)`.
- **Lemma 3 (`lem_proj_gap`)**: for every fixed `(q, U, p)` and sufficiently large `L ≥ L_0(q, U, p)`,
  every proper nonzero `0 < V < E` satisfies `f(V) > (dim V / r) * H`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section ProjGap

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

local instance (priority := low) instFintypeOfFinitePG {α : Type*} [Finite α] : Fintype α := Fintype.ofFinite α

/-- `S_t` action on `zeroSumHyperplane 𝔽 t`: `(π • u)_i = u_{π⁻¹(i)}`. -/
def permAutE {t : ℕ} (π : Equiv.Perm (Fin t)) :
    zeroSumHyperplane 𝔽 t ≃ₗ[𝔽] zeroSumHyperplane 𝔽 t where
  toFun u := ⟨fun i => u.1 (π.symm i), by
    change ∑ i : Fin t, u.1 (π.symm i) = 0
    rw [Equiv.sum_comp π.symm u.1]
    exact u.2⟩
  invFun u := ⟨fun i => u.1 (π i), by
    change ∑ i : Fin t, u.1 (π i) = 0
    rw [Equiv.sum_comp π u.1]
    exact u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp

/-- `S_t` action on `QuotD U t`: `[x_1, ..., x_t] ↦ [x_{π⁻¹(1)}, ..., x_{π⁻¹(t)}]`. -/
def permAutD {b t : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽)) (π : Equiv.Perm (Fin t)) :
    QuotD U t ≃ₗ[𝔽] QuotD U t :=
  let fwd : QuotD U t →ₗ[𝔽] QuotD U t :=
    Submodule.liftQ (diagSubmodule U t)
      ((Submodule.mkQ (diagSubmodule U t)).comp
        ({ toFun := fun x i => x (π.symm i)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin t → U) →ₗ[𝔽] (Fin t → U)))
      (by
        rintro x ⟨u, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
        exact ⟨u, rfl⟩)
  let bwd : QuotD U t →ₗ[𝔽] QuotD U t :=
    Submodule.liftQ (diagSubmodule U t)
      ((Submodule.mkQ (diagSubmodule U t)).comp
        ({ toFun := fun x i => x (π i)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin t → U) →ₗ[𝔽] (Fin t → U)))
      (by
        rintro x ⟨u, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
        exact ⟨u, rfl⟩)
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext; intro v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => x (π (π.symm i))) = Submodule.Quotient.mk x
      congr 1; funext i; simp)
    (by
      apply LinearMap.ext; intro v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change Submodule.Quotient.mk (fun i => x (π.symm (π i))) = Submodule.Quotient.mk x
      congr 1; funext i; simp)

/-- `minorityCost` is `S_t`-invariant. -/
lemma minorityCost_permAutD {b t : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (π : Equiv.Perm (Fin t)) (v : QuotD U t) :
    minorityCost (permAutD U π v) = minorityCost v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change tupleMinorityCost (fun i => (x (π.symm i)).1) = tupleMinorityCost (fun i => (x i).1)
  unfold tupleMinorityCost
  congr 1; funext y
  exact Equiv.sum_comp π.symm (fun i => hammingDist (x i).1 y)

/-- `minorityTilt U t z` is `S_t`-invariant. -/
lemma minorityTilt_permAutD {b t : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (z : ℝ) (π : Equiv.Perm (Fin t)) (v : QuotD U t) :
    minorityTilt U t z (permAutD U π v) = minorityTilt U t z v := by
  unfold minorityTilt
  rw [minorityCost_permAutD]

/-- Compatibility of `pairingEV` with `S_t`: `(π u) · (π v) = u · v`. -/
lemma pairingEV_perm {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    (π : Equiv.Perm (Fin t)) (u : zeroSumHyperplane 𝔽 t) (v : QuotD U t) :
    pairingEV (permAutE π u) (permAutD U π v) = pairingEV u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change ∑ i : Fin t, u.1 (π.symm i) • x (π.symm i) = ∑ i : Fin t, u.1 i • x i
  exact Equiv.sum_comp π.symm (fun i => u.1 i • x i)

/-- `projEntropy` is `S_t`-invariant whenever `Q` is `S_t`-invariant. -/
lemma projEntropy_perm_invariant {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {Q : QuotD U t → ℝ} (hQ_inv : ∀ (π : Equiv.Perm (Fin t)) (v : QuotD U t), Q (permAutD U π v) = Q v)
    (π : Equiv.Perm (Fin t)) (V : Submodule 𝔽 (zeroSumHyperplane 𝔽 t)) :
    projEntropy Q (V.map (permAutE π).toLinearMap) = projEntropy Q V := by
  -- Build a bijection `e : (V → U) ≃ (V.map (permAutE π) → U)` such that
  -- `projMap (V.map (permAutE π)) (permAutD U π v) = e (projMap V v)`.
  let eV : V ≃ₗ[𝔽] ↥(V.map (permAutE π).toLinearMap) :=
    LinearEquiv.ofBijective
      { toFun := fun u => ⟨permAutE π u.1, Submodule.mem_map_of_mem u.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      ⟨fun u₁ u₂ h => Subtype.ext ((permAutE π).injective (congr_arg Subtype.val h)),
       by rintro ⟨w, hw⟩; rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩
  let e : (V → U) ≃ (↥(V.map (permAutE π).toLinearMap) → U) :=
    Equiv.arrowCongr eV.toEquiv (Equiv.refl U)
  have hcomp : ∀ v : QuotD U t,
      projMap (V.map (permAutE π).toLinearMap) (permAutD U π v) = e (projMap V v) := by
    intro v; funext ⟨w, hw⟩
    rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
    have hsymm : eV.symm ⟨permAutE π u, Submodule.mem_map_of_mem hu⟩ = ⟨u, hu⟩ := by
      apply eV.injective
      rw [eV.apply_symm_apply]; rfl
    change pairingEV (permAutE π u) (permAutD U π v) =
      pairingEV (eV.symm ⟨permAutE π u, Submodule.mem_map_of_mem hu⟩).1 v
    rw [hsymm, pairingEV_perm]
  have hpf_eq : pushforward (projMap (V.map (permAutE π).toLinearMap)) Q =
      pushforward e (pushforward (projMap V) Q) := by
    funext g
    unfold pushforward
    have h1 : ∑ x ∈ univ.filter (fun x : V → U => e x = g),
        ∑ v ∈ univ.filter (fun v : QuotD U t => projMap V v = x), Q v =
        ∑ v ∈ univ.filter (fun v : QuotD U t => e (projMap V v) = g), Q v := by
      have hfilt : univ.filter (fun x : V → U => e x = g) = {e.symm g} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact e.eq_symm_apply.symm
      rw [hfilt, Finset.sum_singleton]
      exact Finset.sum_congr (Finset.filter_congr (fun v _ => e.eq_symm_apply)) (fun _ _ => rfl)
    rw [h1]
    refine Finset.sum_nbij (fun v => (permAutD U π).symm v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
      rw [← hcomp, LinearEquiv.apply_symm_apply, hv]
    · intro v₁ _ v₂ _ h; exact (permAutD U π).symm.injective h
    · intro w hw
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hw
      refine ⟨permAutD U π w, ?_, LinearEquiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, hcomp, hw]
    · intro v _
      have := hQ_inv π ((permAutD U π).symm v)
      rwa [LinearEquiv.apply_symm_apply] at this
  unfold projEntropy
  rw [hpf_eq, discEntropy_map_equiv]

/-- Two maps with identical fibers have identical pushforward `discEntropy`. -/
private lemma discEntropy_pushforward_eq_of_fiber_iff {ι α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {q : ℕ} (Q : ι → ℝ) (f : ι → α) (g : ι → β)
    (hiff : ∀ v₁ v₂ : ι, f v₁ = f v₂ ↔ g v₁ = g v₂) :
    discEntropy q (pushforward f Q) = discEntropy q (pushforward g Q) := by
  by_cases hne : Nonempty ι
  · rcases hne with ⟨v_def⟩
    unfold discEntropy
    congr 1
    have hsum_f : ∑ y : α, pushforward f Q y * logq q (pushforward f Q y) =
        ∑ y ∈ univ.image f, pushforward f Q y * logq q (pushforward f Q y) := by
      symm; apply Finset.sum_subset (subset_univ _); intro y _ hy
      have hpf0 : pushforward f Q y = 0 := by
        unfold pushforward; apply Finset.sum_eq_zero; intro v hv
        exfalso; exact hy (mem_image.mpr ⟨v, mem_univ v, (mem_filter.mp hv).2⟩)
      simp [hpf0]
    have hsum_g : ∑ y : β, pushforward g Q y * logq q (pushforward g Q y) =
        ∑ y ∈ univ.image g, pushforward g Q y * logq q (pushforward g Q y) := by
      symm; apply Finset.sum_subset (subset_univ _); intro y _ hy
      have hpf0 : pushforward g Q y = 0 := by
        unfold pushforward; apply Finset.sum_eq_zero; intro v hv
        exfalso; exact hy (mem_image.mpr ⟨v, mem_univ v, (mem_filter.mp hv).2⟩)
      simp [hpf0]
    rw [hsum_f, hsum_g]
    have hmap : ∀ y ∈ univ.image f, ∃ v : ι, f v = y := fun y hy => by
      rcases mem_image.mp hy with ⟨v, _, hv⟩; exact ⟨v, hv⟩
    let φ : α → β := fun y =>
      if hy : y ∈ univ.image f then g (Classical.choose (hmap y hy)) else g v_def
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro y hy
      have hy' : y ∈ univ.image f := Finset.mem_coe.mp hy
      dsimp only [φ]; rw [dif_pos hy']; exact Finset.mem_coe.mpr (mem_image_of_mem g (mem_univ _))
    · intro y₁ hy₁ y₂ hy₂ heq
      have hy₁' : y₁ ∈ univ.image f := Finset.mem_coe.mp hy₁
      have hy₂' : y₂ ∈ univ.image f := Finset.mem_coe.mp hy₂
      dsimp only [φ] at heq
      rw [dif_pos hy₁', dif_pos hy₂'] at heq
      have hf_eq := (hiff _ _).mpr heq
      rw [Classical.choose_spec (hmap y₁ hy₁'), Classical.choose_spec (hmap y₂ hy₂')] at hf_eq
      exact hf_eq
    · intro z hz
      have hz' : z ∈ univ.image g := Finset.mem_coe.mp hz
      rcases mem_image.mp hz' with ⟨v, _, rfl⟩
      have hfv : f v ∈ univ.image f := mem_image_of_mem f (mem_univ v)
      refine ⟨f v, Finset.mem_coe.mpr hfv, ?_⟩
      dsimp only [φ]; rw [dif_pos hfv]
      exact (hiff _ _).mp (Classical.choose_spec (hmap (f v) hfv))
    · intro y hy
      have hy' : y ∈ univ.image f := Finset.mem_coe.mp hy
      have hpf_eq : pushforward f Q y = pushforward g Q (φ y) := by
        dsimp only [φ]; rw [dif_pos hy']
        set v₀ := Classical.choose (hmap y hy')
        have hv₀ : f v₀ = y := Classical.choose_spec (hmap y hy')
        unfold pushforward
        congr 1; ext v
        simp only [mem_filter, mem_univ, true_and, ← hv₀]
        exact hiff v v₀
      rw [hpf_eq]
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    unfold discEntropy pushforward
    simp

private lemma pushforward_comp_eq {ι α β : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Q : ι → ℝ) (f : ι → α) (g : α → β) :
    pushforward g (pushforward f Q) = pushforward (g ∘ f) Q := by
  funext z; unfold pushforward
  rw [← Finset.sum_biUnion]
  · congr 1; ext v; simp
  · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro v h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

private lemma discEntropy_congr_inst {α : Type*} {i₁ i₂ : Fintype α} {q : ℕ} {P₁ P₂ : α → ℝ}
    (hP : P₁ = P₂) :
    @discEntropy q α i₁ P₁ = @discEntropy q α i₂ P₂ := by
  subst hP; cases Subsingleton.elim i₁ i₂; rfl

private lemma pushforward_congr_inst {ι α : Type*} {i₁ i₂ : Fintype ι} {d₁ d₂ : DecidableEq α}
    (f : ι → α) (P : ι → ℝ) :
    @pushforward ι α i₁ d₁ f P = @pushforward ι α i₂ d₂ f P := by
  cases Subsingleton.elim i₁ i₂; cases Subsingleton.elim d₁ d₂; rfl

/-- Submodularity of `projEntropy Q`: `f(V₁ ⊔ V₂) + f(V₁ ⊓ V₂) ≤ f(V₁) + f(V₂)`. -/
lemma projEntropy_submodular {b t : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {Q : QuotD U t → ℝ} (hQ : IsProbDist Q)
    (V₁ V₂ : Submodule 𝔽 (zeroSumHyperplane 𝔽 t)) :
    projEntropy Q (V₁ ⊔ V₂) + projEntropy Q (V₁ ⊓ V₂) ≤
      projEntropy Q V₁ + projEntropy Q V₂ := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  -- Pick complements `W₁` of `V₁ ⊓ V₂` in `V₁` and `W₂` of `V₁ ⊓ V₂` in `V₂`
  let I : Submodule 𝔽 (zeroSumHyperplane 𝔽 t) := V₁ ⊓ V₂
  let I₁ : Submodule 𝔽 V₁ := I.comap V₁.subtype
  let I₂ : Submodule 𝔽 V₂ := I.comap V₂.subtype
  obtain ⟨W₁', hW₁'⟩ := Submodule.exists_isCompl (K := 𝔽) (V := ↥V₁) I₁
  obtain ⟨W₂', hW₂'⟩ := Submodule.exists_isCompl (K := 𝔽) (V := ↥V₂) I₂
  let W₁ : Submodule 𝔽 (zeroSumHyperplane 𝔽 t) := W₁'.map V₁.subtype
  let W₂ : Submodule 𝔽 (zeroSumHyperplane 𝔽 t) := W₂'.map V₂.subtype
  have hW₁_le : W₁ ≤ V₁ := Submodule.map_subtype_le V₁ W₁'
  have hW₂_le : W₂ ≤ V₂ := Submodule.map_subtype_le V₂ W₂'
  have hV₁_sup : W₁ ⊔ I = V₁ := by
    apply le_antisymm (sup_le hW₁_le inf_le_left)
    intro x hx
    have hmem : (⟨x, hx⟩ : V₁) ∈ I₁ ⊔ W₁' := by rw [hW₁'.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, w, hw, haw⟩
    have hx_eq : x = w.1 + a.1 := by
      have := congr_arg Subtype.val haw; dsimp at this; rw [← this, add_comm]
    rw [hx_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) ha
  have hV₂_sup : W₂ ⊔ I = V₂ := by
    apply le_antisymm (sup_le hW₂_le inf_le_right)
    intro x hx
    have hmem : (⟨x, hx⟩ : V₂) ∈ I₂ ⊔ W₂' := by rw [hW₂'.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, w, hw, haw⟩
    have hx_eq : x = w.1 + a.1 := by
      have := congr_arg Subtype.val haw; dsimp at this; rw [← this, add_comm]
    rw [hx_eq]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hw) ha
  have hW₁_disj : Disjoint W₁ I := by
    rw [Submodule.disjoint_def]
    intro x hxW hxI
    rcases Submodule.mem_map.mp hxW with ⟨w, hw, rfl⟩
    have hwI : w ∈ I₁ := hxI
    have hw0 : w = 0 := Submodule.disjoint_def.mp hW₁'.disjoint w hwI hw
    simp [hw0]
  have hW₂_disj : Disjoint W₂ I := by
    rw [Submodule.disjoint_def]
    intro x hxW hxI
    rcases Submodule.mem_map.mp hxW with ⟨w, hw, rfl⟩
    have hwI : w ∈ I₂ := hxI
    have hw0 : w = 0 := Submodule.disjoint_def.mp hW₂'.disjoint w hwI hw
    simp [hw0]
  -- Define triple projection `ψ : QuotD U t → (W₁ → U) × (W₂ → U) × (I → U)`
  let ψ : QuotD U t → (W₁ → U) × (W₂ → U) × (I → U) := fun v =>
    (projMap W₁ v, projMap W₂ v, projMap I v)
  let P_triple := pushforward ψ Q
  have hP_triple : IsProbDist P_triple := pushforward_isProbDist ψ hQ
  have hsubmod := discEntropy_submodular hq2 hP_triple
  -- Helper: if `A ⊔ B = C`, then `projMap C` is in bijection with `(projMap A, projMap B)` on the image
  -- Specifically, `H_q(projMap C) = H_q(projMap A, projMap B)`!
  -- Even simpler: for `v ↦ (projMap A v, projMap B v)`, two `v₁, v₂` have the same `projMap C` iff
  -- they have the same `(projMap A, projMap B)` (because `pairingEV` is linear in the first argument!).
  -- Pairwise projection linearity helper: `projMap (A ⊔ B) v` has the same fibers as `(projMap A v, projMap B v)`.
  -- Apply `hent_of_same_fibers` to all 4 terms!
  have hpair_lin : ∀ (v₁ v₂ : QuotD U t) (A B : Submodule 𝔽 (zeroSumHyperplane 𝔽 t)),
      projMap (A ⊔ B) v₁ = projMap (A ⊔ B) v₂ ↔
        (projMap A v₁, projMap B v₁) = (projMap A v₂, projMap B v₂) := by
    intro v₁ v₂ A B
    constructor
    · intro h
      refine Prod.ext ?_ ?_
      · funext ⟨u, hu⟩; exact congr_fun h ⟨u, Submodule.mem_sup_left hu⟩
      · funext ⟨u, hu⟩; exact congr_fun h ⟨u, Submodule.mem_sup_right hu⟩
    · rintro h
      have hA := congr_arg Prod.fst h
      have hB := congr_arg Prod.snd h
      funext ⟨u, hu⟩
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, hb, rfl⟩
      have h1 : pairingEV a v₁ = pairingEV a v₂ := congr_fun hA ⟨a, ha⟩
      have h2 : pairingEV b v₁ = pairingEV b v₂ := congr_fun hB ⟨b, hb⟩
      change pairingEV (a + b) v₁ = pairingEV (a + b) v₂
      have hadd : ∀ v : QuotD U t, pairingEV (a + b) v = pairingEV a v + pairingEV b v := by
        intro v; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change ∑ i : Fin t, (a.1 i + b.1 i) • x i =
          (∑ i : Fin t, a.1 i • x i) + ∑ i : Fin t, b.1 i • x i
        simp [add_smul, Finset.sum_add_distrib]
      rw [hadd v₁, hadd v₂, h1, h2]
  have hE1 : discEntropy (Fintype.card 𝔽) P_triple = projEntropy Q (V₁ ⊔ V₂) := by
    unfold projEntropy P_triple
    symm
    apply discEntropy_pushforward_eq_of_fiber_iff Q (projMap (V₁ ⊔ V₂)) ψ
    intro v₁ v₂
    have hsup : V₁ ⊔ V₂ = (W₁ ⊔ W₂) ⊔ I := by
      rw [← hV₁_sup, ← hV₂_sup]; ac_rfl
    rw [hsup, hpair_lin v₁ v₂ (W₁ ⊔ W₂) I]
    constructor
    · intro h
      have h12 := (hpair_lin v₁ v₂ W₁ W₂).mp (congr_arg Prod.fst h)
      have h1 := congr_arg Prod.fst h12
      have h2 := congr_arg Prod.snd h12
      have h3 := congr_arg Prod.snd h
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro h
      have h1 := congr_arg Prod.fst h
      have h2 := congr_arg (fun p => p.2.1) h
      have h3 := congr_arg (fun p => p.2.2) h
      exact Prod.ext ((hpair_lin v₁ v₂ W₁ W₂).mpr (Prod.ext h1 h2)) h3
  have hE2 : discEntropy (Fintype.card 𝔽) (pushforward (fun p => p.2.2) P_triple) =
      projEntropy Q (V₁ ⊓ V₂) := by
    dsimp only [P_triple]; rw [pushforward_comp_eq]; rfl
  have hE3 : discEntropy (Fintype.card 𝔽) (pushforward (fun p => (p.1, p.2.2)) P_triple) =
      projEntropy Q V₁ := by
    dsimp only [P_triple]; rw [pushforward_comp_eq]
    symm
    apply discEntropy_pushforward_eq_of_fiber_iff Q (projMap V₁) (fun v => (projMap W₁ v, projMap I v))
    intro v₁ v₂
    rw [← hV₁_sup]
    exact hpair_lin v₁ v₂ W₁ I
  have hE4 : discEntropy (Fintype.card 𝔽) (pushforward (fun p => (p.2.1, p.2.2)) P_triple) =
      projEntropy Q V₂ := by
    dsimp only [P_triple]; rw [pushforward_comp_eq]
    symm
    apply discEntropy_pushforward_eq_of_fiber_iff Q (projMap V₂) (fun v => (projMap W₂ v, projMap I v))
    intro v₁ v₂
    rw [← hV₂_sup]
    exact hpair_lin v₁ v₂ W₂ I
  calc projEntropy Q (V₁ ⊔ V₂) + projEntropy Q (V₁ ⊓ V₂)
      = discEntropy (Fintype.card 𝔽) P_triple +
          discEntropy (Fintype.card 𝔽) (pushforward (fun p => p.2.2) P_triple) := by rw [hE1, hE2]
    _ ≤ discEntropy (Fintype.card 𝔽) (pushforward (fun p => (p.1, p.2.2)) P_triple) +
          discEntropy (Fintype.card 𝔽) (pushforward (fun p => (p.2.1, p.2.2)) P_triple) := by
        refine le_trans (le_of_eq ?_) (hsubmod.trans (le_of_eq ?_))
        · exact congrArg₂ HAdd.hAdd (discEntropy_congr_inst rfl)
            (discEntropy_congr_inst (pushforward_congr_inst _ _))
        · exact congrArg₂ HAdd.hAdd (discEntropy_congr_inst (pushforward_congr_inst _ _))
            (discEntropy_congr_inst (pushforward_congr_inst _ _))
    _ = projEntropy Q V₁ + projEntropy Q V₂ := by rw [hE3, hE4]

/-- Dimension of `zeroSumHyperplane 𝔽 (r + 1)` is `r`. -/
lemma finrank_zeroSumHyperplane (r : ℕ) :
    Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) = r := by
  let e : zeroSumHyperplane 𝔽 (r + 1) ≃ₗ[𝔽] (Fin r → 𝔽) :=
    LinearEquiv.ofBijective
      { toFun := fun u i => u.1 i.castSucc
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ⟨by
        intro u₁ u₂ h
        apply Subtype.ext; funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact congr_fun h j
        · have h1 : ∑ i : Fin (r + 1), u₁.1 i = 0 := u₁.2
          have h2 : ∑ i : Fin (r + 1), u₂.1 i = 0 := u₂.2
          rw [Fin.sum_univ_castSucc] at h1 h2
          have hsum : ∑ j : Fin r, u₁.1 j.castSucc = ∑ j : Fin r, u₂.1 j.castSucc :=
            Finset.sum_congr rfl fun j _ => congr_fun h j
          linear_combination h1 - h2 - hsum,
       by
        intro v
        refine ⟨⟨Fin.snoc (α := fun _ => 𝔽) v (-∑ j : Fin r, v j), ?_⟩, ?_⟩
        · change ∑ i : Fin (r + 1), Fin.snoc (α := fun _ => 𝔽) v (-∑ j : Fin r, v j) i = 0
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        · funext j; simp [Fin.snoc_castSucc]⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- `projEntropy Q ⊤ = discEntropy q Q` (since `projMap ⊤` is injective on `QuotD U (r + 1)`). -/
lemma projEntropy_top {b r : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} (Q : QuotD U (r + 1) → ℝ) :
    projEntropy Q ⊤ = discEntropy (Fintype.card 𝔽) Q := by
  -- `projMap ⊤` is injective on `QuotD U (r + 1)`
  have hinj : Function.Injective (projMap (U := U) (t := r + 1) (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)))) := by
    intro v₁ v₂ h
    apply (quotDEquiv U r).injective
    funext j
    -- Test with `e_j - e_{last} ∈ E`
    let u : zeroSumHyperplane 𝔽 (r + 1) :=
      ⟨Pi.single (M := fun _ => 𝔽) j.castSucc 1 - Pi.single (M := fun _ => 𝔽) (Fin.last r) 1, by
        change ∑ i : Fin (r + 1), (Pi.single (M := fun _ => 𝔽) j.castSucc (1 : 𝔽) i -
            Pi.single (M := fun _ => 𝔽) (Fin.last r) (1 : 𝔽) i) = 0
        rw [Finset.sum_sub_distrib]
        simp⟩
    have hu := congr_fun h ⟨u, Submodule.mem_top⟩
    have heval : ∀ v : QuotD U (r + 1), pairingEV u v = quotDEquiv U r v j := by
      intro v
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change ∑ i : Fin (r + 1), (Pi.single (M := fun _ => 𝔽) j.castSucc (1 : 𝔽) i -
          Pi.single (M := fun _ => 𝔽) (Fin.last r) (1 : 𝔽) i) • x i = x j.castSucc - x (Fin.last r)
      have hsub : ∀ i : Fin (r + 1),
          (Pi.single (M := fun _ => 𝔽) j.castSucc (1 : 𝔽) i -
            Pi.single (M := fun _ => 𝔽) (Fin.last r) (1 : 𝔽) i) • x i =
          Pi.single (M := fun _ => 𝔽) j.castSucc (1 : 𝔽) i • x i -
            Pi.single (M := fun _ => 𝔽) (Fin.last r) (1 : 𝔽) i • x i := fun i => by
        apply Subtype.ext; funext coord; simp [sub_mul]
      simp_rw [hsub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (r + 1), Pi.single (M := fun _ => 𝔽) j.castSucc (1 : 𝔽) i • x i = x j.castSucc := by
        rw [Finset.sum_eq_single j.castSucc]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h0; exact absurd (mem_univ _) h0
      have h2 : ∑ i : Fin (r + 1), Pi.single (M := fun _ => 𝔽) (Fin.last r) (1 : 𝔽) i • x i = x (Fin.last r) := by
        rw [Finset.sum_eq_single (Fin.last r)]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h0; exact absurd (mem_univ _) h0
      rw [h1, h2]
    rw [← heval v₁, ← heval v₂]
    exact hu
  unfold projEntropy discEntropy
  congr 1
  have hsum_img : ∑ y : (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) → U,
      pushforward (projMap ⊤) Q y * logq (Fintype.card 𝔽) (pushforward (projMap ⊤) Q y) =
      ∑ y ∈ univ.image (projMap ⊤),
        pushforward (projMap ⊤) Q y * logq (Fintype.card 𝔽) (pushforward (projMap ⊤) Q y) := by
    symm
    apply Finset.sum_subset (subset_univ _)
    intro y _ hy
    have h0 : pushforward (projMap ⊤) Q y = 0 := by
      unfold pushforward; apply Finset.sum_eq_zero; intro v hv
      exfalso; exact hy (mem_image.mpr ⟨v, mem_univ v, (mem_filter.mp hv).2⟩)
    simp [h0]
  rw [hsum_img, Finset.sum_image (fun v₁ _ v₂ _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro v _
  have hpf : pushforward (projMap ⊤) Q (projMap ⊤ v) = Q v := by
    unfold pushforward
    have : univ.filter (fun x : QuotD U (r + 1) => projMap ⊤ x = projMap ⊤ v) = {v} := by
      ext x; simp [hinj.eq_iff]
    rw [this, Finset.sum_singleton]
  rw [hpf]

/-- **Core Submodularity + `S_t`-Invariance Theorem**:
If `Q` is an `S_{r+1}`-invariant probability distribution on `QuotD U (r + 1)` (`r ≥ 2`) and every
1-dimensional line `⟨u⟩ ≤ E` satisfies `projEntropy Q ⟨u⟩ > discEntropy q Q / r`, then every
proper nonzero subspace `⊥ < V < ⊤` of `E` satisfies `projEntropy Q V > (dim V / r) * H_q(Q)`. -/
theorem proj_gap_of_line_gap {b r : ℕ} (hr : 2 ≤ r) {U : Submodule 𝔽 (Fin b → 𝔽)}
    {Q : QuotD U (r + 1) → ℝ} (hQ : IsProbDist Q)
    (hQ_inv : ∀ (π : Equiv.Perm (Fin (r + 1))) (v : QuotD U (r + 1)), Q (permAutD U π v) = Q v)
    (hline : ∀ u : zeroSumHyperplane 𝔽 (r + 1), u ≠ 0 →
      discEntropy (Fintype.card 𝔽) Q / (r : ℝ) < projEntropy Q (Submodule.span 𝔽 {u})) :
    ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)), V ≠ ⊥ → V ≠ ⊤ →
      ((Module.finrank 𝔽 V : ℝ) / (r : ℝ)) * discEntropy (Fintype.card 𝔽) Q < projEntropy Q V := by
  have hr_pos : (0 : ℝ) < r := by positivity
  -- Collect all nonzero subspaces of `E`
  let NZ : Finset (Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) :=
    univ.filter fun V => V ≠ ⊥
  have htop_NZ : (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) ∈ NZ := by
    simp only [NZ, mem_filter, mem_univ, true_and]
    intro hbot
    have hdim := finrank_zeroSumHyperplane (𝔽 := 𝔽) r
    have : Module.finrank 𝔽 (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) = r := by
      rw [finrank_top]; exact hdim
    rw [hbot, finrank_bot] at this
    omega
  have hNZ_ne : NZ.Nonempty := ⟨⊤, htop_NZ⟩
  let ratio : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) → ℝ :=
    fun V => projEntropy Q V / (Module.finrank 𝔽 V : ℝ)
  let α : ℝ := NZ.inf' hNZ_ne ratio
  have hα_le : ∀ V ∈ NZ, α ≤ ratio V := fun V hV => Finset.inf'_le ratio hV
  have hα_le_top : α ≤ discEntropy (Fintype.card 𝔽) Q / (r : ℝ) := by
    have h1 := hα_le ⊤ htop_NZ
    have hdim : Module.finrank 𝔽 (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) = r := by
      rw [finrank_top]; exact finrank_zeroSumHyperplane r
    rwa [show ratio ⊤ = discEntropy (Fintype.card 𝔽) Q / (r : ℝ) by
      simp [ratio, projEntropy_top, hdim]] at h1
  -- Pick `V* ∈ NZ` attaining `ratio V* = α` of MINIMUM dimension
  let Mins : Finset (Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) :=
    NZ.filter fun V => ratio V = α
  have hMins_ne : Mins.Nonempty := by
    obtain ⟨V, hV, hVeq⟩ := Finset.exists_mem_eq_inf' hNZ_ne ratio
    exact ⟨V, mem_filter.mpr ⟨hV, hVeq.symm⟩⟩
  obtain ⟨V_star, hV_star_mem, hV_star_min_dim⟩ :=
    Finset.exists_min_image Mins (fun V => Module.finrank 𝔽 V) hMins_ne
  have hV_star_NZ : V_star ∈ NZ := (mem_filter.mp hV_star_mem).1
  have hV_star_ne_bot : V_star ≠ ⊥ := (mem_filter.mp hV_star_NZ).2
  have hV_star_ratio : ratio V_star = α := (mem_filter.mp hV_star_mem).2
  have hV_star_dim_pos : 0 < Module.finrank 𝔽 V_star := by
    by_contra h0; exact hV_star_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
  have hV_star_f : projEntropy Q V_star = α * (Module.finrank 𝔽 V_star : ℝ) := by
    have hdp : (0 : ℝ) < Module.finrank 𝔽 V_star := by positivity
    exact (div_eq_iff hdp.ne').mp hV_star_ratio
  -- Step 1: `2 ≤ dim V_star` (since every 1-dim line has `ratio > H/r ≥ α`)
  have hV_star_ge2 : 2 ≤ Module.finrank 𝔽 V_star := by
    by_contra hlt
    have hdim1 : Module.finrank 𝔽 V_star = 1 := by omega
    obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ V_star, u ≠ 0 := by
      by_contra h; push Not at h
      exact hV_star_ne_bot (le_bot_iff.mp fun x hx => h x hx)
    have hspan_le : Submodule.span 𝔽 {u} ≤ V_star :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
    have hspan_dim : Module.finrank 𝔽 (Submodule.span 𝔽 {u}) = 1 :=
      finrank_span_singleton hu_ne
    have hV_eq : V_star = Submodule.span 𝔽 {u} :=
      (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans hdim1.symm)).symm
    have hline_gt := hline u hu_ne
    rw [← hV_eq, hV_star_f, hdim1, Nat.cast_one, mul_one] at hline_gt
    linarith
  -- Step 2: `V_star` is invariant under every transposition `τ = Equiv.swap i j`
  have hV_star_transp : ∀ i j : Fin (r + 1),
      V_star.map (permAutE (Equiv.swap i j)).toLinearMap = V_star := by
    intro i j
    let τ := Equiv.swap i j
    let τV := V_star.map (permAutE τ).toLinearMap
    -- Fixed hyperplane `H_τ = {u ∈ E | u i = u j}` has codimension `≤ 1`
    let diffMap : zeroSumHyperplane 𝔽 (r + 1) →ₗ[𝔽] 𝔽 :=
      { toFun := fun u => u.1 i - u.1 j
        map_add' := fun u v => by change (u.1 i + v.1 i) - (u.1 j + v.1 j) = _; ring
        map_smul' := fun c u => by change c * u.1 i - c * u.1 j = c * (u.1 i - u.1 j); ring }
    let H_τ := LinearMap.ker diffMap
    have hH_le : V_star ⊓ H_τ ≤ V_star ⊓ τV := by
      intro u ⟨huV, huH⟩
      refine ⟨huV, Submodule.mem_map.mpr ⟨u, huV, ?_⟩⟩
      have hij : u.1 i = u.1 j := sub_eq_zero.mp huH
      apply Subtype.ext; funext k
      change u.1 (Equiv.swap i j k) = u.1 k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    -- `dim(V_star ⊓ H_τ) ≥ dim V_star - 1 ≥ 1` by Grassmann + rank-nullity on `diffMap`
    have hker_dim : Module.finrank 𝔽 V_star ≤ Module.finrank 𝔽 ↥(V_star ⊓ H_τ) + 1 := by
      have hgrassH := Submodule.finrank_sup_add_finrank_inf_eq V_star H_τ
      have hsup_le : Module.finrank 𝔽 ↥(V_star ⊔ H_τ) ≤ Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) :=
        Submodule.finrank_le _
      have hrn : Module.finrank 𝔽 (LinearMap.range diffMap) + Module.finrank 𝔽 H_τ =
          Module.finrank 𝔽 (zeroSumHyperplane 𝔽 (r + 1)) :=
        LinearMap.finrank_range_add_finrank_ker diffMap
      have hrange : Module.finrank 𝔽 (LinearMap.range diffMap) ≤ 1 := by
        calc _ ≤ Module.finrank 𝔽 𝔽 := Submodule.finrank_le _
          _ = 1 := Module.finrank_self 𝔽
      omega
    have hinf_dim_pos : 0 < Module.finrank 𝔽 ↥(V_star ⊓ τV) := by
      have hle := Submodule.finrank_mono hH_le
      omega
    have hinf_ne_bot : V_star ⊓ τV ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hinf_dim_pos; omega
    have hsup_ne_bot : V_star ⊔ τV ≠ ⊥ := by
      intro hbot; exact hV_star_ne_bot (le_bot_iff.mp (le_sup_left.trans hbot.le))
    -- Apply submodularity + permutation invariance + Grassmann
    have hsub := projEntropy_submodular hQ V_star τV
    have hinv : projEntropy Q τV = projEntropy Q V_star := projEntropy_perm_invariant hQ_inv τ V_star
    have hτV_dim : Module.finrank 𝔽 τV = Module.finrank 𝔽 V_star :=
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective
        { toFun := fun u : V_star => (⟨permAutE τ u.1, Submodule.mem_map_of_mem u.2⟩ : τV)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        ⟨fun a b h => Subtype.ext ((permAutE τ).injective (congr_arg Subtype.val h)),
         by rintro ⟨w, hw⟩; rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V_star τV
    rw [hτV_dim] at hgrass
    have hα_sup : α * (Module.finrank 𝔽 ↥(V_star ⊔ τV) : ℝ) ≤ projEntropy Q (V_star ⊔ τV) := by
      have hmem : V_star ⊔ τV ∈ NZ := mem_filter.mpr ⟨mem_univ _, hsup_ne_bot⟩
      have hdp : (0 : ℝ) < Module.finrank 𝔽 ↥(V_star ⊔ τV) := by
        have hpos : 0 < Module.finrank 𝔽 ↥(V_star ⊔ τV) := by
          by_contra h0; exact hsup_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
        exact_mod_cast hpos
      exact (le_div_iff₀ hdp).mp (hα_le _ hmem)
    have hα_inf : α * (Module.finrank 𝔽 ↥(V_star ⊓ τV) : ℝ) ≤ projEntropy Q (V_star ⊓ τV) := by
      have hmem : V_star ⊓ τV ∈ NZ := mem_filter.mpr ⟨mem_univ _, hinf_ne_bot⟩
      have hdp : (0 : ℝ) < Module.finrank 𝔽 ↥(V_star ⊓ τV) := by positivity
      exact (le_div_iff₀ hdp).mp (hα_le _ hmem)
    have hgrassR : (Module.finrank 𝔽 ↥(V_star ⊔ τV) : ℝ) + (Module.finrank 𝔽 ↥(V_star ⊓ τV) : ℝ) =
        2 * (Module.finrank 𝔽 V_star : ℝ) := by
      have : Module.finrank 𝔽 ↥(V_star ⊔ τV) + Module.finrank 𝔽 ↥(V_star ⊓ τV) =
          2 * Module.finrank 𝔽 V_star := by omega
      exact_mod_cast this
    have hinf_eq : projEntropy Q (V_star ⊓ τV) = α * (Module.finrank 𝔽 ↥(V_star ⊓ τV) : ℝ) := by
      have hmul_g : α * (Module.finrank 𝔽 ↥(V_star ⊔ τV) : ℝ) + α * (Module.finrank 𝔽 ↥(V_star ⊓ τV) : ℝ) =
          2 * (α * (Module.finrank 𝔽 V_star : ℝ)) := by linear_combination α * hgrassR
      linarith [hsub, hinv, hα_sup, hα_inf, hmul_g, hV_star_f]
    have hinf_Mins : V_star ⊓ τV ∈ Mins := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hinf_ne_bot⟩, ?_⟩
      have hdp : (0 : ℝ) < Module.finrank 𝔽 ↥(V_star ⊓ τV) := by positivity
      exact (div_eq_iff hdp.ne').mpr hinf_eq
    have hdim_ge : Module.finrank 𝔽 V_star ≤ Module.finrank 𝔽 ↥(V_star ⊓ τV) :=
      hV_star_min_dim (V_star ⊓ τV) hinf_Mins
    have hinf_eq_V : V_star ⊓ τV = V_star :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left
        (le_antisymm (Submodule.finrank_mono inf_le_left) hdim_ge)
    have hV_le_τV : V_star ≤ τV := by rw [← hinf_eq_V]; exact inf_le_right
    exact (Submodule.eq_of_le_of_finrank_eq hV_le_τV hτV_dim.symm).symm
  -- Step 3: Since `2 ≤ dim V_star`, `V_star` contains a nonconstant vector `v` with `v i ≠ v j`,
  -- hence `e_i - e_j ∈ V_star`, and by `S_{r+1}`-invariance `V_star = ⊤`!
  have hV_star_top : V_star = ⊤ := by
    have hex_nonconst : ∃ v ∈ V_star, ∃ i j : Fin (r + 1), v.1 i ≠ v.1 j := by
      by_contra hall
      push Not at hall
      -- Every `v ∈ V_star` is constant, so `V_star` embeds into `𝔽` (dim `≤ 1`), contradicting `2 ≤ dim V_star`!
      let ev0 : V_star →ₗ[𝔽] 𝔽 :=
        { toFun := fun v => v.1.1 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hev0_inj : Function.Injective ev0 := by
        intro v₁ v₂ h
        apply Subtype.ext; apply Subtype.ext; funext i
        rw [hall v₁.1 v₁.2 i 0, hall v₂.1 v₂.2 i 0]
        exact h
      have hle1 : Module.finrank 𝔽 V_star ≤ 1 := by
        calc Module.finrank 𝔽 V_star ≤ Module.finrank 𝔽 𝔽 := LinearMap.finrank_le_finrank_of_injective hev0_inj
          _ = 1 := Module.finrank_self 𝔽
      omega
    obtain ⟨v, hv, i₀, j₀, hv_ne⟩ := hex_nonconst
    -- Define `e_a - e_b ∈ E`
    let diffE : Fin (r + 1) → Fin (r + 1) → zeroSumHyperplane 𝔽 (r + 1) := fun a b =>
      ⟨Pi.single (M := fun _ => 𝔽) a 1 - Pi.single (M := fun _ => 𝔽) b 1, by
        change ∑ k : Fin (r + 1), (Pi.single (M := fun _ => 𝔽) a (1 : 𝔽) k -
            Pi.single (M := fun _ => 𝔽) b (1 : 𝔽) k) = 0
        rw [Finset.sum_sub_distrib]; simp⟩
    -- `v - τ(v) = (v i₀ - v j₀) • diffE i₀ j₀ ∈ V_star`
    have hdiff0 : diffE i₀ j₀ ∈ V_star := by
      have hτv : permAutE (Equiv.swap i₀ j₀) v ∈ V_star := by
        rw [← hV_star_transp i₀ j₀]; exact Submodule.mem_map_of_mem hv
      have hsub_mem : v - permAutE (Equiv.swap i₀ j₀) v ∈ V_star := V_star.sub_mem hv hτv
      have hsub_eq : v - permAutE (Equiv.swap i₀ j₀) v = (v.1 i₀ - v.1 j₀) • diffE i₀ j₀ := by
        apply Subtype.ext; funext k
        change v.1 k - v.1 (Equiv.swap i₀ j₀ k) =
          (v.1 i₀ - v.1 j₀) * (Pi.single (M := fun _ => 𝔽) i₀ (1 : 𝔽) k -
            Pi.single (M := fun _ => 𝔽) j₀ (1 : 𝔽) k)
        by_cases hki : k = i₀
        · subst hki
          have hne : k ≠ j₀ := fun h => hv_ne (congr_arg v.1 h)
          simp [Pi.single_eq_of_ne hne]
        · by_cases hkj : k = j₀
          · subst hkj; simp [Pi.single_eq_of_ne hki]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      rw [hsub_eq] at hsub_mem
      have hne0 : v.1 i₀ - v.1 j₀ ≠ 0 := sub_ne_zero.mpr hv_ne
      have := V_star.smul_mem (v.1 i₀ - v.1 j₀)⁻¹ hsub_mem
      rwa [inv_smul_smul₀ hne0] at this
    -- By transposition invariance, `diffE a b ∈ V_star` for ALL `a, b`!
    have hV_star_perm : ∀ π : Equiv.Perm (Fin (r + 1)), ∀ u ∈ V_star, permAutE π u ∈ V_star := by
      intro π
      induction π using Equiv.Perm.swap_induction_on with
      | one => intro u hu; exact hu
      | swap_mul f x y _ ih =>
        intro u hu
        have h1 := ih u hu
        have h2 : permAutE (Equiv.swap x y) (permAutE f u) ∈ V_star := by
          rw [← hV_star_transp x y]; exact Submodule.mem_map_of_mem h1
        have hcomp : permAutE (Equiv.swap x y * f) u = permAutE (Equiv.swap x y) (permAutE f u) := by
          apply Subtype.ext; funext k; rfl
        rwa [hcomp]
    have hall_diff : ∀ a b : Fin (r + 1), diffE a b ∈ V_star := by
      intro a b
      by_cases hab : a = b
      · subst hab
        have : diffE a a = 0 := by apply Subtype.ext; funext k; simp [diffE]
        rw [this]; exact V_star.zero_mem
      · -- Find a permutation `π` with `π i₀ = a` and `π j₀ = b`
        have hij0 : i₀ ≠ j₀ := fun h => hv_ne (congr_arg v.1 h)
        let π₁ := Equiv.swap i₀ a
        let π₂ := Equiv.swap (π₁ j₀) b
        let π := π₂ * π₁
        have hπ_i0 : π i₀ = a := by
          dsimp only [π, π₁, π₂]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
          have hne1 : a ≠ Equiv.swap i₀ a j₀ := fun h => by
            have h1 : Equiv.swap i₀ a i₀ = Equiv.swap i₀ a j₀ := by
              rw [Equiv.swap_apply_left]; exact h
            exact hij0 ((Equiv.swap i₀ a).injective h1)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hab
        have hπ_j0 : π j₀ = b := by
          dsimp only [π, π₂]; simp
        have hmap_diff : permAutE π (diffE i₀ j₀) = diffE a b := by
          apply Subtype.ext; funext k
          change Pi.single (M := fun _ => 𝔽) i₀ (1 : 𝔽) (π.symm k) -
              Pi.single (M := fun _ => 𝔽) j₀ (1 : 𝔽) (π.symm k) =
            Pi.single (M := fun _ => 𝔽) a (1 : 𝔽) k - Pi.single (M := fun _ => 𝔽) b (1 : 𝔽) k
          have h1 : (π.symm k = i₀) ↔ (k = a) := by
            rw [← hπ_i0]; exact Equiv.symm_apply_eq π
          have h2 : (π.symm k = j₀) ↔ (k = b) := by
            rw [← hπ_j0]; exact Equiv.symm_apply_eq π
          simp [Pi.single_apply, h1, h2]
        rw [← hmap_diff]
        exact hV_star_perm π _ hdiff0
    -- Every `u ∈ E` equals `∑ i : Fin (r + 1), u.1 i • diffE i 0 ∈ V_star`!
    rw [eq_top_iff]
    intro u _
    have hu_eq : u = ∑ i : Fin (r + 1), u.1 i • diffE i 0 := by
      apply Subtype.ext; funext k
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      change u.1 k = ∑ i : Fin (r + 1), u.1 i *
        (Pi.single (M := fun _ => 𝔽) i (1 : 𝔽) k - Pi.single (M := fun _ => 𝔽) 0 (1 : 𝔽) k)
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (r + 1), u.1 i * Pi.single (M := fun _ => 𝔽) i (1 : 𝔽) k = u.1 k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h0; exact absurd (mem_univ _) h0
      have h2 : ∑ i : Fin (r + 1), u.1 i * Pi.single (M := fun _ => 𝔽) 0 (1 : 𝔽) k = 0 := by
        rw [← Finset.sum_mul, u.2, zero_mul]
      rw [h1, h2, sub_zero]
    rw [hu_eq]
    exact Submodule.sum_mem V_star fun i _ => V_star.smul_mem (u.1 i) (hall_diff i 0)
  -- Step 4: Since `V_star = ⊤` is the UNIQUE minimum-dimension minimizer of `ratio`,
  -- every proper nonzero `V` has `ratio V > α = H / r`!
  have hα_eq : α = discEntropy (Fintype.card 𝔽) Q / (r : ℝ) := by
    have hdim : Module.finrank 𝔽 (⊤ : Submodule 𝔽 (zeroSumHyperplane 𝔽 (r + 1))) = r := by
      rw [finrank_top]; exact finrank_zeroSumHyperplane r
    rw [← hV_star_ratio, hV_star_top]
    simp [ratio, projEntropy_top, hdim]
  intro V hV_bot hV_top
  have hV_NZ : V ∈ NZ := mem_filter.mpr ⟨mem_univ _, hV_bot⟩
  have hV_dim_pos : (0 : ℝ) < Module.finrank 𝔽 V := by
    have hpos : 0 < Module.finrank 𝔽 V := by
      by_contra h0; exact hV_bot (Submodule.finrank_eq_zero.mp (by omega))
    exact_mod_cast hpos
  have hV_dim_lt : Module.finrank 𝔽 V < Module.finrank 𝔽 V_star := by
    rw [hV_star_top, finrank_top]
    exact Submodule.finrank_lt hV_top
  have hratio_gt : α < ratio V := by
    rcases lt_or_eq_of_le (hα_le V hV_NZ) with hlt | heq
    · exact hlt
    · exfalso
      have hV_Mins : V ∈ Mins := mem_filter.mpr ⟨hV_NZ, heq.symm⟩
      have hle := hV_star_min_dim V hV_Mins
      omega
  rw [hα_eq] at hratio_gt
  have hmul := (lt_div_iff₀ hV_dim_pos).mp hratio_gt
  rw [div_mul_eq_mul_div, mul_comm (discEntropy (Fintype.card 𝔽) Q), ← div_mul_eq_mul_div] at hmul
  exact hmul

/-- Convolution of two distributions on `U`: `(P₁ * P₂)(y) = ∑ x, P₁(x) P₂(y - x)`. -/
def convDist {b : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)} (P₁ P₂ : U → ℝ) (y : U) : ℝ :=
  ∑ x : U, P₁ x * P₂ (y - x)

/-- Strict entropy increase under self-convolution of `μ_{z_*}`:
`H_q(μ_{z_*} * μ_{z_*}) > F = H_q(μ_{z_*})`. -/
lemma self_conv_entropy_gt {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hd : 0 < Module.finrank 𝔽 U) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    discEntropy (Fintype.card 𝔽) (innerTilt U z) <
      discEntropy (Fintype.card 𝔽) (convDist (innerTilt U z) (innerTilt U z)) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
  apply div_lt_div_of_pos_right _ hlogq_pos
  have hμ := innerTilt_isProbDist U hz0
  have hApos := innerWeightEnum_pos U hz0
  have hμ_pos : ∀ x : U, 0 < innerTilt U z x := fun x => by unfold innerTilt; positivity
  -- Pick nonzero `u₀ ∈ U`
  have hex_nz : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : U = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun h0 => h0 ▸ U.zero_mem⟩
    rw [hbot, finrank_bot] at hd; omega
  obtain ⟨u₀, hu₀⟩ := hex_nz
  have hwt_u0 : 0 < hammingWt u₀.1 := by
    by_contra h0; have : hammingWt u₀.1 = 0 := by omega
    rw [hammingWt_eq_zero_iff] at this; exact hu₀ (Subtype.ext this)
  -- Express `convDist μ μ` as the mixture `∑ x, μ(x) * (fun y => μ(y - x))`
  let P_shift : U → U → ℝ := fun x y => innerTilt U z (y - x)
  have hP_shift_prob : ∀ x : U, IsProbDist (P_shift x) := by
    intro x
    refine ⟨fun y => hμ.1 (y - x), ?_⟩
    have := Equiv.sum_comp (Equiv.subRight x) (innerTilt U z)
    simpa [P_shift, hμ.2] using this
  have hP_shift_ent : ∀ x : U, natEntropy (P_shift x) = natEntropy (innerTilt U z) := by
    intro x; unfold natEntropy P_shift; congr 1
    exact Equiv.sum_comp (Equiv.subRight x) (fun y => innerTilt U z y * Real.log (innerTilt U z y))
  have hne : P_shift 0 ≠ P_shift u₀ := by
    intro heq
    have h0 := congr_fun heq 0
    simp only [P_shift, sub_zero, zero_sub, innerTilt] at h0
    have hpow : z ^ hammingWt (0 : U).1 = z ^ hammingWt (-u₀).1 := by
      field_simp [hApos.ne'] at h0; exact h0
    have hneg_wt : hammingWt (-u₀).1 = hammingWt u₀.1 := hammingWt_neg u₀.1
    rw [ZeroMemClass.coe_zero, hammingWt_zero, pow_zero, hneg_wt] at hpow
    have hlt : z ^ hammingWt u₀.1 < 1 := pow_lt_one₀ hz0.le hz1 hwt_u0.ne'
    linarith
  have hconv_pos : ∀ y : U, 0 < ∑ x : U, innerTilt U z x * P_shift x y := by
    intro y
    exact Finset.sum_pos (fun x _ => mul_pos (hμ_pos x) (hμ_pos (y - x))) ⟨0, mem_univ 0⟩
  have hstrict := natEntropy_strict_concave hμ hP_shift_prob (hμ_pos 0) (hμ_pos u₀) hne hconv_pos
  simp_rw [hP_shift_ent, ← Finset.sum_mul, hμ.2, one_mul] at hstrict
  exact hstrict

/-- Data processing inequality for total variation distance:
`tvDist (pushforward f P₁) (pushforward f P₂) ≤ tvDist P₁ P₂`. -/
lemma tvDist_pushforward_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P₁ P₂ : α → ℝ) :
    tvDist (pushforward f P₁) (pushforward f P₂) ≤ tvDist P₁ P₂ := by
  unfold tvDist pushforward
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ y : β, |∑ x ∈ univ.filter (fun x => f x = y), P₁ x - ∑ x ∈ univ.filter (fun x => f x = y), P₂ x|
      = ∑ y : β, |∑ x ∈ univ.filter (fun x => f x = y), (P₁ x - P₂ x)| := by
        apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_sub_distrib]
    _ ≤ ∑ y : β, ∑ x ∈ univ.filter (fun x => f x = y), |P₁ x - P₂ x| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |P₁ x - P₂ x| :=
        Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset β))
          (g := f) (f := fun x => |P₁ x - P₂ x|) (fun _ _ => mem_univ _)

/-- Convolution with any probability distribution cannot decrease discrete entropy. -/
lemma discEntropy_conv_ge {b : ℕ} {U : Submodule 𝔽 (Fin b → 𝔽)}
    {P₁ P₂ : U → ℝ} (hP₁ : IsProbDist P₁) (hP₂ : IsProbDist P₂) :
    discEntropy (Fintype.card 𝔽) P₁ ≤ discEntropy (Fintype.card 𝔽) (convDist P₁ P₂) := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
  apply div_le_div_of_nonneg_right _ hlogq_pos.le
  -- `convDist P₁ P₂ y = ∑ z, P₂ z * P₁ (y - z)` (by symmetry of convolution)
  have hcomm : convDist P₁ P₂ = fun y => ∑ z : U, P₂ z * P₁ (y - z) := by
    funext y; unfold convDist
    refine (Finset.sum_congr rfl fun x _ => by simp [mul_comm]).trans
      (Equiv.sum_comp (Equiv.subLeft y) (fun z => P₂ z * P₁ (y - z)))
  rw [hcomm]
  let P_shift : U → U → ℝ := fun z y => P₁ (y - z)
  have hP_shift : ∀ z : U, IsProbDist (P_shift z) := fun z =>
    ⟨fun y => hP₁.1 (y - z), by simpa [P_shift, hP₁.2] using Equiv.sum_comp (Equiv.subRight z) P₁⟩
  have hent : ∀ z : U, natEntropy (P_shift z) = natEntropy P₁ := fun z => by
    unfold natEntropy P_shift; congr 1
    exact Equiv.sum_comp (Equiv.subRight z) (fun y => P₁ y * Real.log (P₁ y))
  have hconc := natEntropy_concave hP₂ hP_shift
  simp_rw [hent, ← Finset.sum_mul, hP₂.2, one_mul] at hconc
  exact hconc

/-- **Lemma 3 (`lem:proj-gap`)**: Strict Projection Gap via Entropy Submodularity.
For every fixed `(q, U, p)` and every sufficiently large `L ≥ L_0(q, U, p)`, the unique saddle
distribution `Q = Q_{z_{L+1}}` satisfies `f(V) > (dim V / L) * H` for every proper nonzero
subspace `0 < V < E`. -/
theorem lem_proj_gap {b : ℕ} (U : Submodule 𝔽 (Fin b → 𝔽))
    (hU : FullSupport U) (hd : 0 < Module.finrank 𝔽 U)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 - 1 / (Fintype.card 𝔽 : ℝ)) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ z_t : ℝ, z_t ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∑ v : QuotD U (L + 1), minorityTilt U (L + 1) z_t v * (minorityCost v : ℝ)) =
          ((L + 1 : ℕ) : ℝ) * (b : ℝ) * p ∧
        ∀ V : Submodule 𝔽 (zeroSumHyperplane 𝔽 (L + 1)), V ≠ ⊥ → V ≠ ⊤ →
          ((Module.finrank 𝔽 V : ℝ) / (L : ℝ)) * saddleEntropy U (L + 1) p <
            projEntropy (minorityTilt U (L + 1) z_t) V := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := card_field_ge_two (𝔽 := 𝔽)
  have hlogq_pos : 0 < Real.log (Fintype.card 𝔽 : ℝ) := logq_pos_base hq2
  obtain ⟨z_star, t₀, c₃, C₃, hz_mem, hμ_star, ht0_ge, hc₃, hC₃, huniq, hasymp, hconv⟩ :=
    lem_Q_tilt_asymp U hU hd hp0 hp1
  -- Show `discEntropy q (innerTilt U z_star) = innerRateExp U p` via `lem_inner_unique_minimizer`
  obtain ⟨z₀, ⟨hz₀_mem, hμ₀, _, _, hF_pos, hF_ent, _⟩, huniq_inner⟩ :=
    lem_inner_unique_minimizer U hU hd hp0 hp1
  have hF_eq_zstar : innerRateExp U p = discEntropy (Fintype.card 𝔽) (innerTilt U z_star) := by
    -- By KL nonnegativity, `D_KL(μ_{z_star} ‖ μ_{z₀}) = ln q * (H_q(μ_{z₀}) - H_q(μ_{z_star})) ≥ 0`
    -- wait: `D_KL(μ_{z_star} ‖ μ_{z₀}) = ∑ μ_{z_star}(x) (wt(x) ln(z_star/z₀) - ln(A(z_star)/A(z₀)))`
    -- `= (b p ln z_star - ln A(z_star)) - (b p ln z₀ - ln A(z₀)) = ln q * (H_q(μ_{z₀}) - H_q(μ_{z_star}))`!
    -- Wait: the same holds symmetrically with `z_star` and `z₀` swapped, so `H_q(μ_{z_star}) = H_q(μ_{z₀}) = F`!
    have hswap : ∀ z₁ z₂ : ℝ, 0 < z₁ → 0 < z₂ →
        (∑ x : U, innerTilt U z₁ x * (hammingWt x.1 : ℝ)) = (b : ℝ) * p →
        (∑ x : U, innerTilt U z₂ x * (hammingWt x.1 : ℝ)) = (b : ℝ) * p →
        discEntropy (Fintype.card 𝔽) (innerTilt U z₁) ≤ discEntropy (Fintype.card 𝔽) (innerTilt U z₂) := by
      intro z₁ z₂ hz1 hz2 h1 h2
      have hA1 := innerWeightEnum_pos U hz1
      have hA2 := innerWeightEnum_pos U hz2
      have hP1 := innerTilt_isProbDist U hz1
      have hP2 := innerTilt_isProbDist U hz2
      have hKL := natKL_nonneg hP1 hP2 (fun x _ => by unfold innerTilt; positivity)
      have hent_form : ∀ z > (0 : ℝ),
          (∑ x : U, innerTilt U z x * (hammingWt x.1 : ℝ)) = (b : ℝ) * p →
          natEntropy (innerTilt U z) = Real.log (innerWeightEnum U z) - (b : ℝ) * p * Real.log z := by
        intro z hz hμz
        have hAz := innerWeightEnum_pos U hz
        have hPz := innerTilt_isProbDist U hz
        unfold natEntropy
        have hterm : ∀ x : U, innerTilt U z x * Real.log (innerTilt U z x) =
            innerTilt U z x * (hammingWt x.1 : ℝ) * Real.log z -
            innerTilt U z x * Real.log (innerWeightEnum U z) := by
          intro x; unfold innerTilt
          rw [Real.log_div (pow_pos hz _).ne' hAz.ne', Real.log_pow]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hPz.2, hμz]; ring
      have hKL_eq : natKL (innerTilt U z₁) (innerTilt U z₂) =
          natEntropy (innerTilt U z₂) - natEntropy (innerTilt U z₁) := by
        rw [hent_form z₁ hz1 h1, hent_form z₂ hz2 h2]
        unfold natKL
        have hterm : ∀ x : U, innerTilt U z₁ x * Real.log (innerTilt U z₁ x / innerTilt U z₂ x) =
            innerTilt U z₁ x * (hammingWt x.1 : ℝ) * (Real.log z₁ - Real.log z₂) +
            innerTilt U z₁ x * (Real.log (innerWeightEnum U z₂) - Real.log (innerWeightEnum U z₁)) := by
          intro x; unfold innerTilt
          rw [Real.log_div (div_pos (pow_pos hz1 _) hA1).ne' (div_pos (pow_pos hz2 _) hA2).ne',
              Real.log_div (pow_pos hz1 _).ne' hA1.ne', Real.log_div (pow_pos hz2 _).ne' hA2.ne',
              Real.log_pow, Real.log_pow]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hP1.2, h1]; ring
      rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
      apply div_le_div_of_nonneg_right _ hlogq_pos.le
      linarith
    rw [hF_ent]
    exact le_antisymm (hswap z₀ z_star hz₀_mem.1 hz_mem.1 hμ₀ hμ_star)
      (hswap z_star z₀ hz_mem.1 hz₀_mem.1 hμ_star hμ₀)
  -- Strict self-convolution gap `gap = H_q(μ_{z_*} * μ_{z_*}) - F > 0`
  let gap : ℝ := discEntropy (Fintype.card 𝔽) (convDist (innerTilt U z_star) (innerTilt U z_star)) -
    innerRateExp U p
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    rw [hF_eq_zstar]
    exact sub_pos.mpr (self_conv_entropy_gt U hd hz_mem.1 hz_mem.2)
  -- Uniform continuity of `discEntropy q` on `Δ(U)`
  obtain ⟨δ_ent, hδ_ent_pos, hδ_ent⟩ := discEntropy_uniformContinuous_simplex (α := U) hq2 (gap / 4) (by positivity)
  -- Continuity of `z ↦ convDist (innerTilt U z) (innerTilt U z)` at `z_star`
  have hcont_conv : ContinuousAt (fun z : ℝ => discEntropy (Fintype.card 𝔽) (convDist (innerTilt U z) (innerTilt U z))) z_star := by
    have hA_cont : ContinuousAt (fun z : ℝ => innerWeightEnum U z) z_star := by
      have hsum : ∀ s : Finset U, Continuous (fun z : ℝ => ∑ x ∈ s, z ^ hammingWt x.1) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert x s hx ih => simp_rw [Finset.sum_insert hx]; exact (continuous_pow _).add ih
      have heq : innerWeightEnum U = fun z : ℝ => ∑ x : U, z ^ hammingWt x.1 := funext (innerWeightEnum_eq U)
      exact (heq ▸ hsum univ : Continuous (innerWeightEnum U)).continuousAt
    have hμ_cont : ∀ x : U, ContinuousAt (fun z : ℝ => innerTilt U z x) z_star := fun x =>
      (continuous_pow _).continuousAt.div hA_cont (innerWeightEnum_pos U hz_mem.1).ne'
    have hc_cont : ∀ y : U, ContinuousAt (fun z : ℝ => convDist (innerTilt U z) (innerTilt U z) y) z_star := by
      intro y; unfold convDist
      have hsum : ∀ s : Finset U, ContinuousAt (fun z : ℝ => ∑ x ∈ s, innerTilt U z x * innerTilt U z (y - x)) z_star := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuousAt_const
        | insert x s hx ih => simp_rw [Finset.sum_insert hx]; exact ((hμ_cont x).mul (hμ_cont (y - x))).add ih
      exact hsum univ
    unfold discEntropy logq
    apply ContinuousAt.neg
    have hterm : ∀ y : U, ContinuousAt (fun z : ℝ =>
        convDist (innerTilt U z) (innerTilt U z) y *
          (Real.log (convDist (innerTilt U z) (innerTilt U z) y) / Real.log (Fintype.card 𝔽 : ℝ))) z_star := by
      intro y
      have heq : (fun z : ℝ => convDist (innerTilt U z) (innerTilt U z) y *
          (Real.log (convDist (innerTilt U z) (innerTilt U z) y) / Real.log (Fintype.card 𝔽 : ℝ))) =
          fun z : ℝ => (convDist (innerTilt U z) (innerTilt U z) y *
            Real.log (convDist (innerTilt U z) (innerTilt U z) y)) / Real.log (Fintype.card 𝔽 : ℝ) := by
        ext z; ring
      rw [heq]
      exact (Real.continuous_mul_log.continuousAt.comp (hc_cont y)).div_const _
    have hsum : ∀ s : Finset U, ContinuousAt (fun z : ℝ =>
        ∑ y ∈ s, convDist (innerTilt U z) (innerTilt U z) y *
          (Real.log (convDist (innerTilt U z) (innerTilt U z) y) / Real.log (Fintype.card 𝔽 : ℝ))) z_star := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuousAt_const
      | insert y s hy ih => simp_rw [Finset.sum_insert hy]; exact (hterm y).add ih
    exact hsum univ
  rw [Metric.continuousAt_iff] at hcont_conv
  obtain ⟨ε_z, hε_z_pos, hε_z⟩ := hcont_conv (gap / 4) (by positivity)
  -- Pick compact interval `[a, c] ⊂ (0, 1)` around `z_star` inside `(z_star - ε_z, z_star + ε_z)`
  let a : ℝ := max (z_star / 2) (z_star - ε_z / 2)
  let c : ℝ := min ((z_star + 1) / 2) (z_star + ε_z / 2)
  have ha : 0 < a := lt_of_lt_of_le (by linarith [hz_mem.1]) (le_max_left _ _)
  have haz : a < z_star := max_lt (by linarith [hz_mem.1]) (by linarith)
  have hzc : z_star < c := lt_min (by linarith [hz_mem.2]) (by linarith)
  have hc : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hz_mem.2])
  obtain ⟨c₁, c₂, _, _, C_tv, hc₁, hc₂, _, _, hC_tv, hsand⟩ :=
    lem_Q_tilt_sandwich U hU ha (haz.trans hzc).le hc
  obtain ⟨t₁, ht1_ge, ht1_conv⟩ := hconv (min (z_star - a) (c - z_star)) (lt_min (sub_pos.mpr haz) (sub_pos.mpr hzc))
  -- Pick `L₀` large enough that for all `L ≥ L₀` (`t = L + 1`):
  -- (1) `t ≥ t₁`, (2) `C_tv * exp(-min c₁ c₂ * t) ≤ δ_ent`, (3) `H / L < F + gap / 2`
  have hlim_tv : Filter.Tendsto (fun n : ℕ => C_tv * Real.exp (-min c₁ c₂ * (n : ℝ))) Filter.atTop (nhds 0) := by
    have hmin_pos : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    have h1 := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hmin_pos) tendsto_natCast_atTop_atTop)
    simpa using h1.const_mul C_tv
  rw [Metric.tendsto_atTop] at hlim_tv
  obtain ⟨N_tv, hN_tv⟩ := hlim_tv δ_ent hδ_ent_pos
  have hlim_H : Filter.Tendsto (fun n : ℕ => C₃ * Real.exp (-c₃ * (n : ℝ))) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hc₃) tendsto_natCast_atTop_atTop)
    simpa using h1.const_mul C₃
  rw [Metric.tendsto_atTop] at hlim_H
  obtain ⟨N_H, hN_H⟩ := hlim_H (gap / 4) (by positivity)
  let N_F : ℕ := Nat.ceil (4 * innerRateExp U p / gap) + 2
  let L₀ : ℕ := max 2 (max t₁ (max N_tv (max N_H N_F)))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro L hL
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have ht_ge_t1 : t₁ ≤ L + 1 := by
    have : t₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL; omega
  have ht_ge_t0 : t₀ ≤ L + 1 := le_trans ht1_ge ht_ge_t1
  obtain ⟨z_t, ⟨hzt_01, hμ_zt, _, hEnt_zt⟩, _⟩ := huniq (L + 1) ht_ge_t0
  refine ⟨z_t, hzt_01, hμ_zt, ?_⟩
  -- Check `z_t ∈ [a, c]` and `|z_t - z_star| < ε_z`
  have hzt_close := ht1_conv (L + 1) ht_ge_t1 z_t hzt_01 hμ_zt
  have hzt_Icc : z_t ∈ Set.Icc a c := by
    rw [abs_lt] at hzt_close
    constructor
    · have := min_le_left (z_star - a) (c - z_star); linarith
    · have := min_le_right (z_star - a) (c - z_star); linarith
  have hzt_dist : dist z_t z_star < ε_z := by
    rw [Real.dist_eq]
    have h1 : z_star - a ≤ ε_z / 2 := by have := le_max_right (z_star / 2) (z_star - ε_z / 2); linarith
    have h2 : c - z_star ≤ ε_z / 2 := by have := min_le_right ((z_star + 1) / 2) (z_star + ε_z / 2); linarith
    linarith [min_le_left (z_star - a) (c - z_star)]
  -- Show `H_q(μ_{z_t} * μ_{z_t}) ≥ F + 3 * gap / 4`
  have hconv_zt : innerRateExp U p + 3 * gap / 4 ≤
      discEntropy (Fintype.card 𝔽) (convDist (innerTilt U z_t) (innerTilt U z_t)) := by
    have hclose := hε_z hzt_dist
    rw [Real.dist_eq, abs_lt] at hclose
    dsimp only [gap] at hclose ⊢
    linarith
  -- Apply `proj_gap_of_line_gap`: we only need to verify every 1-dim line exceeds `H / L`!
  rw [← hEnt_zt]
  apply proj_gap_of_line_gap hL2 (minorityTilt_isProbDist U (L + 1) hzt_01.1)
    (minorityTilt_permAutD U z_t)
  intro u hu_ne
  rw [hEnt_zt]
  -- Step A: `H / L < F + gap / 2`
  have hH_div_lt : saddleEntropy U (L + 1) p / (L : ℝ) < innerRateExp U p + gap / 2 := by
    have happrox := (hasymp (L + 1) ht_ge_t0).1
    have hL_pos : (0 : ℝ) < L := by positivity
    have h1 : saddleEntropy U (L + 1) p ≤ ((L + 1 : ℕ) : ℝ) * innerRateExp U p +
        C₃ * Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ)) := by linarith [(abs_le.mp happrox).2]
    have hN_H_le : N_H ≤ L + 1 := by
      have : N_H ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL; omega
    have herr_lt : C₃ * Real.exp (-c₃ * ((L + 1 : ℕ) : ℝ)) < gap / 4 := by
      have h := hN_H (L + 1) hN_H_le
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hN_F_le : N_F ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
    have hF_div : innerRateExp U p / (L : ℝ) < gap / 4 := by
      rw [div_lt_iff₀ hL_pos]
      have hceil : 4 * innerRateExp U p / gap < (L : ℝ) := by
        have h1' : 4 * innerRateExp U p / gap ≤ (Nat.ceil (4 * innerRateExp U p / gap) : ℝ) := Nat.le_ceil _
        have h2' : (Nat.ceil (4 * innerRateExp U p / gap) : ℝ) + 1 < (N_F : ℝ) := by
          dsimp only [N_F]; push_cast; linarith
        have h3' : (N_F : ℝ) ≤ (L : ℝ) := by exact_mod_cast hN_F_le
        linarith
      have hmul := (div_lt_iff₀ hgap_pos).mp hceil
      linarith
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hF_lt : innerRateExp U p < (gap / 4) * (L : ℝ) := (div_lt_iff₀ hL_pos).mp hF_div
    have hgap_le : gap / 4 ≤ (gap / 4) * (L : ℝ) := le_mul_of_one_le_right (by positivity) hL1
    rw [div_lt_iff₀ hL_pos]
    push_cast at h1 herr_lt
    linarith
  -- Step B: `projEntropy Q_{z_t} (span {u}) = discEntropy q (pushforward (pairingEV u) Q_{z_t})`
  have hline_ent : projEntropy (minorityTilt U (L + 1) z_t) (Submodule.span 𝔽 {u}) =
      discEntropy (Fintype.card 𝔽) (pushforward (pairingEV u) (minorityTilt U (L + 1) z_t)) := by
    apply discEntropy_pushforward_eq_of_fiber_iff
    intro v₁ v₂
    constructor
    · intro h; exact congr_fun h ⟨u, Submodule.subset_span (Set.mem_singleton u)⟩
    · intro h; funext ⟨w, hw⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      change pairingEV (c • u) v₁ = pairingEV (c • u) v₂
      have hsm : ∀ v : QuotD U (L + 1), pairingEV (c • u) v = c • pairingEV u v := by
        intro v; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        change ∑ i : Fin (L + 1), (c * u.1 i) • x i = c • ∑ i : Fin (L + 1), u.1 i • x i
        rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _; rw [smul_smul]
      rw [hsm v₁, hsm v₂, h]
  -- Step C: Under `X ~ μ_{z_t}^{⊗ (L+1)}`, `H_q(u · [X]) ≥ H_q(μ_{z_t} * μ_{z_t}) ≥ F + 3 * gap / 4`
  let prodLaw : (Fin (L + 1) → U) → ℝ := fun x => ∏ i : Fin (L + 1), innerTilt U z_t (x i)
  have hprodLaw : IsProbDist prodLaw := by
    refine ⟨fun x => Finset.prod_nonneg fun i _ => (innerTilt_isProbDist U hzt_01.1).1 _, ?_⟩
    have := Fintype.prod_sum (fun (_ : Fin (L + 1)) (x : U) => innerTilt U z_t x)
    rw [← this]; simp [(innerTilt_isProbDist U hzt_01.1).2]
  let LawX : QuotD U (L + 1) → ℝ := pushforward (Submodule.mkQ (diagSubmodule U (L + 1))) prodLaw
  have hLawX_ent : discEntropy (Fintype.card 𝔽) (convDist (innerTilt U z_t) (innerTilt U z_t)) ≤
      discEntropy (Fintype.card 𝔽) (pushforward (pairingEV u) LawX) := by
    -- Find two distinct coordinates `i₁ ≠ i₂` where `u.1 i₁ ≠ 0` and `u.1 i₂ ≠ 0`
    have hex1 : ∃ i₁ : Fin (L + 1), u.1 i₁ ≠ 0 := by
      by_contra h; push Not at h; exact hu_ne (Subtype.ext (funext h))
    obtain ⟨i₁, hi₁⟩ := hex1
    have hex2 : ∃ i₂ : Fin (L + 1), i₂ ≠ i₁ ∧ u.1 i₂ ≠ 0 := by
      by_contra h; push Not at h
      have hsum : ∑ i : Fin (L + 1), u.1 i = 0 := u.2
      rw [Finset.sum_eq_single i₁] at hsum
      · exact hi₁ hsum
      · intro i _ hne; exact h i hne
      · intro h0; exact absurd (mem_univ _) h0
    obtain ⟨i₂, hi₂_ne, hi₂⟩ := hex2
    -- Express `pushforward (pairingEV u) LawX` as `convDist (convDist μ_{z_t} μ_{z_t}) P_rest`!
    let restLaw : U → ℝ := pushforward
      (fun x : ({i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U) => ∑ i, u.1 i.1 • x i)
      (fun x => ∏ i, innerTilt U z_t (x i))
    have hrest_prob : IsProbDist restLaw := by
      apply pushforward_isProbDist
      refine ⟨fun x => Finset.prod_nonneg fun i _ => (innerTilt_isProbDist U hzt_01.1).1 _, ?_⟩
      have := Fintype.prod_sum (fun (_ : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂}) (w : U) => innerTilt U z_t w)
      rw [← this]; simp [(innerTilt_isProbDist U hzt_01.1).2]
    have hconv_prob : IsProbDist (convDist (innerTilt U z_t) (innerTilt U z_t)) := by
      have hμ := innerTilt_isProbDist U hzt_01.1
      refine ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hμ.1 (y - x)), ?_⟩
      unfold convDist
      rw [Finset.sum_comm]
      have h1 : ∀ x : U, ∑ y : U, innerTilt U z_t x * innerTilt U z_t (y - x) = innerTilt U z_t x := by
        intro x; rw [← Finset.mul_sum]
        have := Equiv.sum_comp (Equiv.subRight x) (innerTilt U z_t)
        simpa [hμ.2] using congr_arg (innerTilt U z_t x * ·) this
      simp_rw [h1, hμ.2]
    have hpf_eq : pushforward (pairingEV u) LawX =
        convDist (convDist (innerTilt U z_t) (innerTilt U z_t)) restLaw := by
      -- First collapse `pushforward (pairingEV u) (pushforward mkQ prodLaw)` to
      -- `pushforward (fun x : Fin (L+1) → U => ∑ i, u.1 i • x i) prodLaw`
      have hcomp : pushforward (pairingEV u) LawX =
          pushforward (fun x : Fin (L + 1) → U => ∑ i : Fin (L + 1), u.1 i • x i) prodLaw := by
        funext y; unfold LawX pushforward
        rw [← Finset.sum_biUnion]
        · congr 1; ext x
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hv
          · intro hx; exact ⟨(diagSubmodule U (L + 1)).mkQ x, hx, rfl⟩
        · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro x h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hcomp]
      -- Split `Fin (L + 1) → U` into `(x i₁, x i₂, x_rest)` via bijection
      let splitE : (Fin (L + 1) → U) ≃ U × U × ({i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U) :=
        { toFun := fun x => (u.1 i₁ • x i₁, u.1 i₂ • x i₂, fun i => x i.1)
          invFun := fun p i =>
            if h1 : i = i₁ then (u.1 i₁)⁻¹ • p.1
            else if h2 : i = i₂ then (u.1 i₂)⁻¹ • p.2.1
            else p.2.2 ⟨i, h1, h2⟩
          left_inv := fun x => by
            funext i; by_cases h1 : i = i₁
            · subst h1; simp [smul_smul, inv_mul_cancel₀ hi₁]
            · by_cases h2 : i = i₂
              · subst h2; simp [h1, smul_smul, inv_mul_cancel₀ hi₂]
              · simp [h1, h2]
          right_inv := fun ⟨a, b, r⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp [smul_smul, mul_inv_cancel₀ hi₁]
            · simp [hi₂_ne, smul_smul, mul_inv_cancel₀ hi₂]
            · funext ⟨i, h1, h2⟩; simp [h1, h2] }
      have hwt_scale : ∀ (c : 𝔽), c ≠ 0 → ∀ w : U, innerTilt U z_t (c • w) = innerTilt U z_t w := by
        intro c hc w; unfold innerTilt
        rw [show (c • w).1 = c • w.1 from rfl, hammingWt_smul hc]
      funext y
      unfold pushforward convDist restLaw
      -- Rewrite LHS via `splitE`
      have hlhs : ∑ x ∈ univ.filter (fun x : Fin (L + 1) → U => ∑ i : Fin (L + 1), u.1 i • x i = y), prodLaw x =
          ∑ p ∈ univ.filter (fun p : U × U × ({i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U) =>
              p.1 + p.2.1 + ∑ i, u.1 i.1 • p.2.2 i = y),
            innerTilt U z_t p.1 * innerTilt U z_t p.2.1 * ∏ i, innerTilt U z_t (p.2.2 i) := by
        refine Finset.sum_nbij splitE ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [← hx]
          have h1 := Finset.add_sum_erase (univ : Finset (Fin (L + 1))) (fun i => u.1 i • x i) (mem_univ i₁)
          have h2 := Finset.add_sum_erase (univ.erase i₁) (fun i => u.1 i • x i)
            (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩)
          rw [← h1, ← h2, ← add_assoc]
          congr 1
          refine Finset.sum_nbij (fun i : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_coe.mpr (mem_erase.mpr ⟨i.2.2, mem_erase.mpr ⟨i.2.1, mem_univ i.1⟩⟩)
          · intro a _ b _ h; exact Subtype.ext h
          · intro i hi
            have hi' := Finset.mem_coe.mp hi
            have hi2 := (mem_erase.mp hi').1
            have hi1 := (mem_erase.mp (mem_erase.mp hi').2).1
            exact ⟨⟨i, hi1, hi2⟩, Finset.mem_coe.mpr (mem_univ _), rfl⟩
          · intro _ _; rfl
        · intro x₁ _ x₂ _ h; exact splitE.injective h
        · intro p hp
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hp
          refine ⟨splitE.symm p, ?_, splitE.apply_symm_apply p⟩
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
          have hx := splitE.apply_symm_apply p
          have h1 := Finset.add_sum_erase (univ : Finset (Fin (L + 1)))
            (fun i => u.1 i • splitE.symm p i) (mem_univ i₁)
          have h2 := Finset.add_sum_erase (univ.erase i₁)
            (fun i => u.1 i • splitE.symm p i) (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩)
          rw [← h1, ← h2, ← add_assoc]
          have he1 : u.1 i₁ • splitE.symm p i₁ = p.1 := congr_arg Prod.fst hx
          have he2 : u.1 i₂ • splitE.symm p i₂ = p.2.1 := congr_arg (fun q => q.2.1) hx
          have her : ∑ i ∈ (univ.erase i₁).erase i₂, u.1 i • splitE.symm p i =
              ∑ i : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂}, u.1 i.1 • p.2.2 i := by
            symm
            refine Finset.sum_nbij (fun i : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} => i.1) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_coe.mpr (mem_erase.mpr ⟨i.2.2, mem_erase.mpr ⟨i.2.1, mem_univ i.1⟩⟩)
            · intro a _ b _ h; exact Subtype.ext h
            · intro i hi
              have hi' := Finset.mem_coe.mp hi
              have hi2 := (mem_erase.mp hi').1
              have hi1 := (mem_erase.mp (mem_erase.mp hi').2).1
              exact ⟨⟨i, hi1, hi2⟩, Finset.mem_coe.mpr (mem_univ _), rfl⟩
            · intro i _
              have hti : splitE.symm p i.1 = p.2.2 i := congr_fun (congr_arg (fun q => q.2.2) hx) i
              rw [hti]
          rw [he1, he2, her, hp]
        · intro x _
          change ∏ i : Fin (L + 1), innerTilt U z_t (x i) =
            innerTilt U z_t (u.1 i₁ • x i₁) * innerTilt U z_t (u.1 i₂ • x i₂) *
            ∏ i : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂}, innerTilt U z_t (x i.1)
          rw [hwt_scale (u.1 i₁) hi₁ (x i₁), hwt_scale (u.1 i₂) hi₂ (x i₂)]
          have h1 := Finset.mul_prod_erase (univ : Finset (Fin (L + 1))) (fun i => innerTilt U z_t (x i)) (mem_univ i₁)
          have h2 := Finset.mul_prod_erase (univ.erase i₁) (fun i => innerTilt U z_t (x i))
            (mem_erase.mpr ⟨hi₂_ne, mem_univ i₂⟩)
          rw [← h1, ← h2, ← mul_assoc]
          congr 1
          symm
          refine Finset.prod_nbij (fun i : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} => i.1) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_coe.mpr (mem_erase.mpr ⟨i.2.2, mem_erase.mpr ⟨i.2.1, mem_univ i.1⟩⟩)
          · intro a _ b _ h; exact Subtype.ext h
          · intro i hi
            have hi' := Finset.mem_coe.mp hi
            have hi2 := (mem_erase.mp hi').1
            have hi1 := (mem_erase.mp (mem_erase.mp hi').2).1
            exact ⟨⟨i, hi1, hi2⟩, Finset.mem_coe.mpr (mem_univ _), rfl⟩
          · intro _ _; rfl
      rw [hlhs]
      -- Expand RHS `∑ s, (∑ a, μ(a) μ(s - a)) * (∑ r with ∑ u_i r_i = y - s, ∏ μ(r_i))`
      conv_rhs => arg 2; ext s; rw [Finset.sum_mul]; arg 2; ext a; unfold pushforward; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrhs : ∑ a : U, ∑ s : U,
            ∑ r ∈ univ.filter (fun r : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U =>
              ∑ i, u.1 i.1 • r i = y - s),
            innerTilt U z_t a * innerTilt U z_t (s - a) * ∏ i, innerTilt U z_t (r i) =
          ∑ p ∈ univ.filter (fun p : U × U × ({i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U) =>
              p.1 + p.2.1 + ∑ i, u.1 i.1 • p.2.2 i = y),
            innerTilt U z_t p.1 * innerTilt U z_t p.2.1 * ∏ i, innerTilt U z_t (p.2.2 i) := by
        -- Rewrite the RHS sum over `(a, b, r)` by setting `b = s - a` (so `s = a + b`)
        have hstep1 : ∀ a : U, ∑ s : U,
              ∑ r ∈ univ.filter (fun r : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U =>
                ∑ i, u.1 i.1 • r i = y - s),
              innerTilt U z_t a * innerTilt U z_t (s - a) * ∏ i, innerTilt U z_t (r i) =
            ∑ b : U, ∑ r : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U,
              if a + b + ∑ i, u.1 i.1 • r i = y then
                innerTilt U z_t a * innerTilt U z_t b * ∏ i, innerTilt U z_t (r i)
              else 0 := by
          intro a
          refine (Equiv.sum_comp (Equiv.addLeft a) (fun s =>
            ∑ r ∈ univ.filter (fun r : {i : Fin (L + 1) // i ≠ i₁ ∧ i ≠ i₂} → U =>
              ∑ i, u.1 i.1 • r i = y - s),
            innerTilt U z_t a * innerTilt U z_t (s - a) * ∏ i, innerTilt U z_t (r i))).symm.trans ?_
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_filter]
          simp only [Equiv.coe_addLeft, add_sub_cancel_left]
          apply Finset.sum_congr rfl
          intro r _
          have hiff : (∑ i, u.1 i.1 • r i = y - (a + b)) ↔ (a + b + ∑ i, u.1 i.1 • r i = y) :=
            ⟨fun h => by rw [h, add_sub_cancel], fun h => eq_sub_of_add_eq' h⟩
          simp [hiff]
        simp_rw [hstep1]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [Fintype.sum_prod_type]
      exact hrhs.symm
    rw [hpf_eq]
    exact discEntropy_conv_ge hconv_prob hrest_prob
  -- Step D: Compare `pushforward (pairingEV u) Q_{z_t}` and `pushforward (pairingEV u) LawX` via TV!
  have hTV_line : tvDist (pushforward (pairingEV u) (minorityTilt U (L + 1) z_t))
      (pushforward (pairingEV u) LawX) ≤ δ_ent := by
    have hdp := tvDist_pushforward_le (pairingEV u) (minorityTilt U (L + 1) z_t) LawX
    have htv_Q := (hsand z_t hzt_Icc (L + 1) (by omega)).2.2.2
    have hN_tv_le : N_tv ≤ L + 1 := by
      have : N_tv ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL; omega
    have hlt := hN_tv (L + 1) hN_tv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact (hdp.trans htv_Q).trans hlt.le
  have hent_close := hδ_ent
    (pushforward (pairingEV u) (minorityTilt U (L + 1) z_t))
    (pushforward (pairingEV u) LawX)
    (pushforward_isProbDist _ (minorityTilt_isProbDist U (L + 1) hzt_01.1))
    (pushforward_isProbDist _ (pushforward_isProbDist _ hprodLaw))
    hTV_line
  rw [hline_ent]
  have h1 := (abs_le.mp hent_close).1
  linarith

end ProjGap

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
