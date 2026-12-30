import InfoTheory.PaperProofs.MrdAgreementProcessSupport.ExtraMatches

/-!
# Pairwise Ball-Intersection Test (Proposition 1)

This module proves **Proposition 1** (`prop:overlap`, `proposition1_overlap`):
For fixed `q = |F|`, `t = k + 1 = o(n)` (with `1 ≤ k < n`), `m = t(n - t)`, and `r = n - t`,
the Gadouleau–Yan (2008) eq. (2) expression (and Gadouleau–Yan (2009) Lemma 2 at `ℓ = k`)
evaluated at code size `Q^k` is `(1 + o(1)) Q^k v_r` uniformly over `0 ≤ ℓ ≤ k`, and in
particular strictly exceeds `Q^n` eventually (uniformly in `ℓ`).
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace InfoTheory.PaperProofs.MrdAgreementProcess

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section RankBalls

/-- Cardinality `v_r` of the rank ball of radius `r` in `Hom(F^n, F^m)`. -/
noncomputable def rankBallCard (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m r : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : LinMap F n m => mapRank A ≤ r)).card

/-- Canonical rank-`d` linear map `F^n → F^m` (for `d ≤ min n m`). -/
def canonRankMap (F : Type*) [Field F] (n m d : ℕ) : LinMap F n m where
  toFun v i := if h : i.1 < d ∧ i.1 < n then v ⟨i.1, h.2⟩ else 0
  map_add' u v := by ext i; by_cases h : i.1 < d ∧ i.1 < n <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i.1 < d ∧ i.1 < n <;> simp [h]

lemma ker_canonRankMap (n m d : ℕ) (hdn : d ≤ n) (hdm : d ≤ m) :
    LinearMap.ker (canonRankMap F n m d) =
      Submodule.span F (Set.range (fun j : Fin (n - d) =>
        Pi.single (M := fun _ : Fin n => F) ⟨d + j.1, by omega⟩ (1 : F))) := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have hv0 : ∀ i : Fin n, i.1 < d → v i = 0 := by
      intro i hi
      have h1 := congrFun hv ⟨i.1, lt_of_lt_of_le hi hdm⟩
      simpa [canonRankMap, hi, i.2] using h1
    have hv_eq : v = ∑ j : Fin (n - d),
        v ⟨d + j.1, by omega⟩ • Pi.single (M := fun _ : Fin n => F) ⟨d + j.1, by omega⟩ (1 : F) := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i.1 < d
      · rw [hv0 i hi]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (⟨d + j.1, by omega⟩ : Fin n) ≠ i := by
          intro h; have := congrArg Fin.val h; simp only at this; omega
        simp [Pi.single_eq_of_ne hne.symm]
      · let j₀ : Fin (n - d) := ⟨i.1 - d, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have heq : (⟨d + j₀.1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j₀]; omega)
          simp [heq]
        · intro j _ hne
          have hne' : i ≠ (⟨d + j.1, by omega⟩ : Fin n) := by
            intro h; apply hne; apply Fin.ext
            have := congrArg Fin.val h; simp only at this; dsimp [j₀]; omega
          simp [Pi.single_eq_of_ne hne']
        · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      ext i
      dsimp only [canonRankMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · have hne : (⟨i.1, h.2⟩ : Fin n) ≠ ⟨d + j.1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; simp only at this; omega
        exact Pi.single_eq_of_ne hne _
      · rfl
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, hx, smul_zero]

lemma finrank_ker_canonRankMap (n m d : ℕ) (hdn : d ≤ n) (hdm : d ≤ m) :
    Module.finrank F (LinearMap.ker (canonRankMap F n m d)) = n - d := by
  rw [ker_canonRankMap n m d hdn hdm]
  have hli : LinearIndependent F (fun j : Fin (n - d) =>
      Pi.single (M := fun _ : Fin n => F) ⟨d + j.1, by omega⟩ (1 : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrFun hg ⟨d + j.1, by omega⟩
    rw [Finset.sum_apply] at h1
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro j' _ hne
      have hne' : (⟨d + j.1, by omega⟩ : Fin n) ≠ ⟨d + j'.1, by omega⟩ := by
        intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; simp only at this; omega
      simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma mapRank_canonRankMap (n m d : ℕ) (hdn : d ≤ n) (hdm : d ≤ m) :
    mapRank (canonRankMap F n m d) = d := by
  have h := mapRank_add_finrank_ker (canonRankMap F n m d)
  rw [finrank_ker_canonRankMap n m d hdn hdm] at h
  omega

/-- Intersection size `I(r, d)` of two radius-`r` rank balls with centers at rank distance `d`. -/
noncomputable def ballIntersectionCard (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m r d : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : LinMap F n m =>
    mapRank A ≤ r ∧ mapRank (A - canonRankMap F n m d) ≤ r)).card

/-- The Gadouleau–Yan (2008) eq. (2) right-hand side evaluated at code size `Q^k` and radius
`r = n - (k + 1)` (at `l = k`, this is Gadouleau–Yan (2009) Lemma 2 / eq. (4)). -/
noncomputable def gyOverlapRHS (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n m k l : ℕ) : ℝ :=
  let Q : ℝ := (Fintype.card F : ℝ) ^ m
  let r := n - (k + 1)
  Q ^ k * (rankBallCard F n m r : ℝ)
    - (∑ a ∈ Finset.Icc 1 l, (Q ^ a - Q ^ (a - 1)) * (ballIntersectionCard F n m r (n - a + 1) : ℝ))
    - (Q ^ k - Q ^ l) * (ballIntersectionCard F n m r (n - l) : ℝ)

set_option maxHeartbeats 600000 in
/-- Shell bounds (`eq:shell`): for `1 ≤ t ≤ n ≤ m`,
`N * Q^{n - t} * ∏_{i < n - t} (1 - q^{i - m}) ≤ v_{n - t} ≤ N * Q^{n - t}`. -/
lemma rankBallCard_bounds {n m t : ℕ} (htn : t ≤ n) (hnm : n ≤ m) :
    let q : ℕ := Fintype.card F
    let N : ℕ := Fintype.card (Grassmannian F n t)
    (N : ℝ) * ((q : ℝ) ^ m) ^ (n - t) *
        ∏ i ∈ Finset.range (n - t), (1 - (q : ℝ) ^ ((i : ℝ) - (m : ℝ))) ≤
      (rankBallCard F n m (n - t) : ℝ) ∧
    (rankBallCard F n m (n - t) : ℝ) ≤ (N : ℝ) * ((q : ℝ) ^ m) ^ (n - t) := by
  intro q N
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  constructor
  · -- Lower bound: count maps of exact rank `n - t`, grouped by their `t`-dimensional kernel!
    have hsub : Finset.univ.filter (fun A : LinMap F n m => mapRank A = n - t) ⊆
        Finset.univ.filter (fun A : LinMap F n m => mapRank A ≤ n - t) := by
      intro A hA
      rw [Finset.mem_filter] at hA ⊢
      exact ⟨Finset.mem_univ _, le_of_eq hA.2⟩
    have hle_card : (Finset.univ.filter (fun A : LinMap F n m => mapRank A = n - t)).card ≤
        rankBallCard F n m (n - t) := Finset.card_le_card hsub
    -- Partition `{ A | mapRank A = n - t }` by `ker A ∈ Grassmannian F n t`.
    have hker_dim : ∀ A : LinMap F n m, mapRank A = n - t →
        Module.finrank F (LinearMap.ker A) = t := by
      intro A hA
      have h := mapRank_add_finrank_ker A
      omega
    have hpart : (Finset.univ.filter (fun A : LinMap F n m => mapRank A = n - t)).card =
        ∑ U : Grassmannian F n t,
          (Finset.univ.filter (fun A : LinMap F n m => LinearMap.ker A = U.1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hA
          exact ⟨⟨LinearMap.ker A, hker_dim A hA⟩, rfl⟩
        · rintro ⟨U, hU⟩
          have h := mapRank_add_finrank_ker A
          rw [hU, U.2] at h
          omega
      · intro U₁ _ U₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro A h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    -- For each `U : Grassmannian F n t`, `{ A | ker A = U.1 }` bijects with `{ f : Fin (n - t) →ₗ[F] Fin m → F // Function.Injective f }`!
    have hfiber : ∀ U : Grassmannian F n t,
        (Finset.univ.filter (fun A : LinMap F n m => LinearMap.ker A = U.1)).card =
        Fintype.card { f : LinMap F (n - t) m // Function.Injective f } := by
      intro U
      have hqdim : Module.finrank F ((Fin n → F) ⧸ U.1) = n - t := by
        have h := Submodule.finrank_quotient_add_finrank U.1
        rw [U.2, Module.finrank_fin_fun] at h
        omega
      let eQ : ((Fin n → F) ⧸ U.1) ≃ₗ[F] (Fin (n - t) → F) :=
        LinearEquiv.ofFinrankEq _ _ (by rw [hqdim, Module.finrank_fin_fun])
      -- Biject `f : LinMap F (n - t) m` (injective) with `A = f.comp (eQ.toLinearMap.comp U.1.mkQ)`!
      symm
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f _ => f.1.comp (eQ.toLinearMap.comp U.1.mkQ)) ?_ ?_ ?_
      · intro f _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext v
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        constructor
        · intro hv
          have h1 : eQ (U.1.mkQ v) = 0 := f.2 (by simpa using hv)
          have h2 : U.1.mkQ v = 0 := eQ.injective (by simpa using h1)
          exact (Submodule.Quotient.mk_eq_zero U.1).mp h2
        · intro hv
          have h2 : U.1.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U.1).mpr hv
          simp [h2]
      · intro f₁ _ f₂ _ heq
        apply Subtype.ext
        apply LinearMap.ext
        intro w
        obtain ⟨v, hv⟩ := U.1.mkQ_surjective (eQ.symm w)
        have h1 := LinearMap.congr_fun heq v
        simp only [LinearMap.comp_apply, hv, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
        exact h1
      · intro A hA
        have hker : LinearMap.ker A = U.1 := (Finset.mem_filter.mp hA).2
        have hle : U.1 ≤ LinearMap.ker A := le_of_eq hker.symm
        let f₀ : ((Fin n → F) ⧸ U.1) →ₗ[F] (Fin m → F) := U.1.liftQ A hle
        let f : LinMap F (n - t) m := f₀.comp eQ.symm.toLinearMap
        have hfinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro w hw
          obtain ⟨v, hv⟩ := U.1.mkQ_surjective (eQ.symm w)
          have hAv : A v = 0 := by
            have : f w = A v := by
              simp [f, f₀, ← hv]
            rw [← this]; exact hw
          have hvU : v ∈ U.1 := hker ▸ (LinearMap.mem_ker.mpr hAv)
          have hq0 : U.1.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U.1).mpr hvU
          rw [hq0] at hv
          exact eQ.symm.injective (by simpa using hv.symm)
        refine ⟨⟨f, hfinj⟩, Finset.mem_univ _, ?_⟩
        ext v
        simp [f, f₀]
    rw [hpart, Finset.sum_congr rfl (fun U _ => hfiber U), Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hle_card
    have hcard_inj : Fintype.card { f : LinMap F (n - t) m // Function.Injective f } =
        ∏ i ∈ Finset.range (n - t), (q ^ m - q ^ i) := by
      convert card_injective_linMap (F := F) (n - t) m
    rw [hcard_inj] at hle_card
    have hprod_eq : ((∏ i ∈ Finset.range (n - t), (q ^ m - q ^ i) : ℕ) : ℝ) =
        ((q : ℝ) ^ m) ^ (n - t) * ∏ i ∈ Finset.range (n - t), (1 - (q : ℝ) ^ ((i : ℝ) - (m : ℝ))) := by
      rw [Nat.cast_prod]
      have hconst : ((q : ℝ) ^ m) ^ (n - t) = ∏ _i ∈ Finset.range (n - t), (q : ℝ) ^ m := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) (le_trans (Nat.sub_le n t) hnm)
      have hq_le : q ^ i ≤ q ^ m := Nat.pow_le_pow_right Fintype.card_pos (le_of_lt him)
      rw [Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_pow]
      rw [mul_sub, mul_one, ← Real.rpow_natCast (q : ℝ) m, ← Real.rpow_add hq_pos]
      have hexp : (m : ℝ) + ((i : ℝ) - (m : ℝ)) = (i : ℝ) := by ring
      rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
    have hle_real : ((N * ∏ i ∈ Finset.range (n - t), (q ^ m - q ^ i) : ℕ) : ℝ) ≤
        (rankBallCard F n m (n - t) : ℝ) := by exact_mod_cast hle_card
    rw [Nat.cast_mul, hprod_eq, ← mul_assoc] at hle_real
    exact hle_real
  · -- Upper bound: every `A` with `mapRank A ≤ n - t` vanishes on some `U ∈ Grassmannian F n t`.
    have hsub' : Finset.univ.filter (fun A : LinMap F n m => mapRank A ≤ n - t) ⊆
        Finset.univ.biUnion (fun U : Grassmannian F n t =>
          Finset.univ.filter (fun A : LinMap F n m => A.domRestrict U.1 = 0)) := by
      intro A hA
      rw [Finset.mem_filter] at hA
      rw [Finset.mem_biUnion]
      have hker : t ≤ Module.finrank F (LinearMap.ker A) := by
        have h := mapRank_add_finrank_ker A
        omega
      obtain ⟨W, hWle, hWdim⟩ := exists_submodule_le_finrank_eq (LinearMap.ker A) t hker
      refine ⟨⟨W, hWdim⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ A, ?_⟩⟩
      exact LinearMap.ext fun ⟨v, hv⟩ => LinearMap.mem_ker.mp (hWle hv)
    have hcard_le : rankBallCard F n m (n - t) ≤
        ∑ U : Grassmannian F n t,
          (Finset.univ.filter (fun A : LinMap F n m => A.domRestrict U.1 = 0)).card :=
      le_trans (Finset.card_le_card hsub') Finset.card_biUnion_le
    have hfib : ∀ U : Grassmannian F n t,
        (Finset.univ.filter (fun A : LinMap F n m => A.domRestrict U.1 = 0)).card = (q ^ m) ^ (n - t) := by
      intro U
      have h := card_linMap_domRestrict_eq (F := F) (n := n) (m := m) U.1 0
      rw [U.2] at h
      rw [← h]
      congr 1; ext A; simp
    rw [Finset.sum_congr rfl (fun U _ => hfib U), Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard_le
    exact_mod_cast hcard_le

set_option maxHeartbeats 600000 in
/-- Pairwise ball-intersection upper bound at critical height `m = t(n - t)`:
for `1 ≤ t ≤ n ≤ m`, `m = t(n - t)`, and `n - (t - 1) ≤ d ≤ n`,
`I(n - t, d) / (N * Q^{n - t}) ≤ 16 * t * q^{t^2 - (t - 1) * (n - t)}`. -/
lemma ballIntersectionCard_le {n m t d : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (hnm : n ≤ m)
    (hm : m = t * (n - t)) (hd_lo : n - (t - 1) ≤ d) (hd_hi : d ≤ n) :
    let q : ℕ := Fintype.card F
    let N : ℕ := Fintype.card (Grassmannian F n t)
    (ballIntersectionCard F n m (n - t) d : ℝ) ≤
      16 * (t : ℝ) * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
        ((N : ℝ) * ((q : ℝ) ^ m) ^ (n - t)) := by
  intro q N
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  let D : LinMap F n m := canonRankMap F n m d
  let K : Submodule F (Fin n → F) := LinearMap.ker D
  have hK_dim : Module.finrank F K = n - d := finrank_ker_canonRankMap n m d hd_hi (le_trans hd_hi hnm)
  have hK_le : Module.finrank F K ≤ t - 1 := by omega
  -- Every `A` in the intersection vanishes on some `t`-space `U` and agrees with `D` on some `t`-space `W`
  -- with `U ⊓ W ≤ K`!
  have hsub :
      Finset.univ.filter (fun A : LinMap F n m => mapRank A ≤ n - t ∧ mapRank (A - D) ≤ n - t) ⊆
      (Finset.univ : Finset (Grassmannian F n t)).biUnion fun U =>
        ((Finset.univ : Finset (Grassmannian F n t)).filter (fun W => U.1 ⊓ W.1 ≤ K)).biUnion fun W =>
          Finset.univ.filter (fun A : LinMap F n m =>
            A.domRestrict U.1 = 0 ∧ A.domRestrict W.1 = D.domRestrict W.1) := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := (Finset.mem_filter.mp hA).2
    have hker1 : t ≤ Module.finrank F (LinearMap.ker A) := by
      have h := mapRank_add_finrank_ker A; omega
    have hker2 : t ≤ Module.finrank F (LinearMap.ker (A - D)) := by
      have h := mapRank_add_finrank_ker (A - D); omega
    obtain ⟨U₀, hU₀le, hU₀dim⟩ := exists_submodule_le_finrank_eq (LinearMap.ker A) t hker1
    obtain ⟨W₀, hW₀le, hW₀dim⟩ := exists_submodule_le_finrank_eq (LinearMap.ker (A - D)) t hker2
    have hAU : A.domRestrict U₀ = 0 := LinearMap.ext fun ⟨v, hv⟩ => LinearMap.mem_ker.mp (hU₀le hv)
    have hAW : A.domRestrict W₀ = D.domRestrict W₀ :=
      LinearMap.ext fun ⟨v, hv⟩ => sub_eq_zero.mp (LinearMap.mem_ker.mp (hW₀le hv))
    have hUW_K : U₀ ⊓ W₀ ≤ K := by
      intro v ⟨hvU, hvW⟩
      have h1 : A v = 0 := LinearMap.mem_ker.mp (hU₀le hvU)
      have h2 : A v - D v = 0 := LinearMap.mem_ker.mp (hW₀le hvW)
      exact LinearMap.mem_ker.mpr (by rw [h1, zero_sub, neg_eq_zero] at h2; exact h2)
    rw [Finset.mem_biUnion]
    refine ⟨⟨U₀, hU₀dim⟩, Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
    exact ⟨⟨W₀, hW₀dim⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUW_K⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAU, hAW⟩⟩
  -- For fixed `U, W`, the fiber `{ A | A|_U = 0 ∧ A|_W = D|_W }` has card `≤ Q^(n - finrank (U ⊔ W))`!
  have hfiber_A : ∀ U W : Grassmannian F n t,
      (Finset.univ.filter (fun A : LinMap F n m =>
        A.domRestrict U.1 = 0 ∧ A.domRestrict W.1 = D.domRestrict W.1)).card ≤
      (q ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)))) := by
    intro U W
    by_cases hne : (Finset.univ.filter (fun A : LinMap F n m =>
        A.domRestrict U.1 = 0 ∧ A.domRestrict W.1 = D.domRestrict W.1)).Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      obtain ⟨hA₀U, hA₀W⟩ := (Finset.mem_filter.mp hA₀).2
      have hsup_dim : Module.finrank F (U.1 ⊔ W.1 : Submodule F (Fin n → F)) =
          2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U.1 W.1
        rw [U.2, W.2] at h; omega
      have hcard_dom : (Finset.univ.filter (fun A : LinMap F n m => A.domRestrict (U.1 ⊔ W.1) = 0)).card =
          (q ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)))) := by
        rw [← hsup_dim, ← card_linMap_domRestrict_eq (F := F) (n := n) (m := m) (U.1 ⊔ W.1) 0]
        congr 1; ext A; simp
      rw [← hcard_dom]
      refine Finset.card_le_card_of_injOn (fun A => A - A₀) ?_ ?_
      · intro A hA
        obtain ⟨hAU, hAW⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        ext ⟨v, hv⟩
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
        have h1 : (A - A₀) u = 0 := by
          have ha := LinearMap.congr_fun hAU ⟨u, hu⟩
          have hb := LinearMap.congr_fun hA₀U ⟨u, hu⟩
          simp only [LinearMap.domRestrict_apply, LinearMap.zero_apply] at ha hb
          simp [ha, hb]
        have h2 : (A - A₀) w = 0 := by
          have ha := LinearMap.congr_fun hAW ⟨w, hw⟩
          have hb := LinearMap.congr_fun hA₀W ⟨w, hw⟩
          simp only [LinearMap.domRestrict_apply] at ha hb
          simp [ha, hb]
        simp [map_add, h1, h2]
      · intro A₁ _ A₂ _ h; exact sub_left_injective h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  -- Count `W : Grassmannian F n t` with `U.1 ⊓ W.1 ≤ K` and `finrank (U.1 ⊓ W.1) = j` (for `j < t`):
  have hcount_W : ∀ (U : Grassmannian F n t) (j : ℕ), j < t →
      ((Finset.univ.filter (fun W : Grassmannian F n t =>
        U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card : ℝ) ≤
      16 * (q : ℝ) ^ (((j * (t - 1 - j) + (t - j) * (n - t) : ℕ) : ℝ)) := by
    intro U j hj
    -- Partition by `J = U.1 ⊓ W.1`, which is a `j`-subspace of `K`!
    -- If `j > finrank K`, the filter is empty (0 ≤ RHS).
    by_cases hjK : Module.finrank F K < j
    · have hempty : Finset.univ.filter (fun W : Grassmannian F n t =>
          U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro W _ ⟨hWK, hdim⟩
        have hle := Submodule.finrank_mono hWK
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hjK
      -- Every `W` in the filter has `J = U.1 ⊓ W.1 ≤ K` of dim `j`, and `J ≤ W.1`.
      -- Number of `j`-subspaces `J ≤ K` is `Fintype.card (Grassmannian F (finrank K) j)`.
      -- For each fixed `j`-subspace `J`, number of `t`-subspaces `W ≥ J` is `Fintype.card (Grassmannian F (n - j) (t - j))`!
      let eK : K ≃ₗ[F] (Fin (Module.finrank F K) → F) :=
        LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
      have hcard_J_W :
          (Finset.univ.filter (fun W : Grassmannian F n t =>
            U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card ≤
          Fintype.card (Grassmannian F (Module.finrank F K) j) *
            Fintype.card (Grassmannian F (n - j) (t - j)) := by
        -- Group by `J ∈ Grassmannian F (finrank K) j` via `J ↦ (J.1.map eK.symm.toLinearMap).map K.subtype`!
        let embJ : Grassmannian F (Module.finrank F K) j → Submodule F (Fin n → F) :=
          fun J => (J.1.map eK.symm.toLinearMap).map K.subtype
        have hsub_bi :
            Finset.univ.filter (fun W : Grassmannian F n t =>
              U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j) ⊆
            (Finset.univ : Finset (Grassmannian F (Module.finrank F K) j)).biUnion fun J =>
              Finset.univ.filter (fun W : Grassmannian F n t => embJ J ≤ W.1) := by
          intro W hW
          obtain ⟨hWK, hdim⟩ := (Finset.mem_filter.mp hW).2
          rw [Finset.mem_biUnion]
          let J₀ : Submodule F (Fin (Module.finrank F K) → F) :=
            ((U.1 ⊓ W.1).comap K.subtype).map eK.toLinearMap
          have hJ₀_dim : Module.finrank F J₀ = j := by
            have h1 : Module.finrank F ((U.1 ⊓ W.1).comap K.subtype) = j := by
              have hmap : ((U.1 ⊓ W.1).comap K.subtype).map K.subtype = U.1 ⊓ W.1 :=
                Submodule.map_comap_eq_of_le (by simpa using hWK)
              have hfr := Submodule.finrank_map_subtype_eq K ((U.1 ⊓ W.1).comap K.subtype)
              rw [hmap, hdim] at hfr
              exact hfr.symm
            rw [LinearEquiv.finrank_map_eq, h1]
          refine ⟨⟨J₀, hJ₀_dim⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          -- Show `embJ ⟨J₀, _⟩ = U.1 ⊓ W.1 ≤ W.1`!
          have heq : embJ ⟨J₀, hJ₀_dim⟩ = U.1 ⊓ W.1 := by
            dsimp only [embJ, J₀]
            have hinv : (((U.1 ⊓ W.1).comap K.subtype).map eK.toLinearMap).map eK.symm.toLinearMap =
                (U.1 ⊓ W.1).comap K.subtype := by
              rw [← Submodule.map_comp]
              have hcomp : eK.symm.toLinearMap.comp eK.toLinearMap = LinearMap.id :=
                LinearMap.ext fun x => eK.symm_apply_apply x
              rw [hcomp, Submodule.map_id]
            rw [hinv]
            exact Submodule.map_comap_eq_of_le (by simpa using hWK)
          rw [heq]; exact inf_le_right
        have hfib_J : ∀ J : Grassmannian F (Module.finrank F K) j,
            (Finset.univ.filter (fun W : Grassmannian F n t => embJ J ≤ W.1)).card ≤
            Fintype.card (Grassmannian F (n - j) (t - j)) := by
          intro J
          have hemb_dim : Module.finrank F (embJ J) = j := by
            dsimp only [embJ]
            rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq, J.2]
          have hqdim : Module.finrank F ((Fin n → F) ⧸ embJ J) = n - j := by
            have h := Submodule.finrank_quotient_add_finrank (embJ J)
            rw [hemb_dim, Module.finrank_fin_fun] at h; omega
          let eQ : ((Fin n → F) ⧸ embJ J) ≃ₗ[F] (Fin (n - j) → F) :=
            LinearEquiv.ofFinrankEq _ _ (by rw [hqdim, Module.finrank_fin_fun])
          let φ : { W : Grassmannian F n t // embJ J ≤ W.1 } → Grassmannian F (n - j) (t - j) :=
            fun W => ⟨(W.1.1.map (embJ J).mkQ).map eQ.toLinearMap, by
              rw [LinearEquiv.finrank_map_eq]
              have hrn := LinearMap.finrank_range_add_finrank_ker ((embJ J).mkQ.domRestrict W.1.1)
              have hrange : LinearMap.range ((embJ J).mkQ.domRestrict W.1.1) = W.1.1.map (embJ J).mkQ := by
                ext x
                simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
                constructor
                · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
                · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
              have hker : LinearMap.ker ((embJ J).mkQ.domRestrict W.1.1) = (embJ J).comap W.1.1.subtype := by
                ext ⟨w, hw⟩
                simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
              have hker_dim : Module.finrank F ((embJ J).comap W.1.1.subtype) = j := by
                have hmap : ((embJ J).comap W.1.1.subtype).map W.1.1.subtype = embJ J :=
                  Submodule.map_comap_eq_of_le (by simpa using W.2)
                have hfr := Submodule.finrank_map_subtype_eq W.1.1 ((embJ J).comap W.1.1.subtype)
                rw [hmap, hemb_dim] at hfr
                exact hfr.symm
              have hrange_dim : Module.finrank F (LinearMap.range ((embJ J).mkQ.domRestrict W.1.1)) =
                  Module.finrank F (W.1.1.map (embJ J).mkQ) := by rw [hrange]
              have hker_dim' : Module.finrank F (LinearMap.ker ((embJ J).mkQ.domRestrict W.1.1)) = j := by
                rw [hker, hker_dim]
              rw [hrange_dim, hker_dim', W.1.2] at hrn
              omega⟩
          have hφ_inj : Function.Injective φ := by
            intro W₁ W₂ h
            have h1 : (W₁.1.1.map (embJ J).mkQ).map eQ.toLinearMap =
                (W₂.1.1.map (embJ J).mkQ).map eQ.toLinearMap := congrArg Subtype.val h
            have h2 : W₁.1.1.map (embJ J).mkQ = W₂.1.1.map (embJ J).mkQ := by
              have h' := congrArg (Submodule.map eQ.symm.toLinearMap) h1
              have hcomp : eQ.symm.toLinearMap.comp eQ.toLinearMap = LinearMap.id :=
                LinearMap.ext fun x => eQ.symm_apply_apply x
              rw [← Submodule.map_comp, hcomp, Submodule.map_id] at h'
              rw [← Submodule.map_comp, hcomp, Submodule.map_id] at h'
              exact h'
            apply Subtype.ext; apply Subtype.ext
            ext v
            constructor
            · intro hv
              have hq : (embJ J).mkQ v ∈ W₂.1.1.map (embJ J).mkQ := h2 ▸ ⟨v, hv, rfl⟩
              rcases hq with ⟨w, hw, hvw⟩
              have hsub : w - v ∈ embJ J :=
                (Submodule.Quotient.eq (embJ J)).mp hvw
              have hsub2 : v - w ∈ W₂.1.1 := by
                have : -(w - v) ∈ embJ J := Submodule.neg_mem _ hsub
                have hneg : -(w - v) = v - w := by abel
                exact W₂.2 (hneg ▸ this)
              have hv_eq : v = (v - w) + w := by abel
              rw [hv_eq]
              exact Submodule.add_mem _ hsub2 hw
            · intro hv
              have hq : (embJ J).mkQ v ∈ W₁.1.1.map (embJ J).mkQ := h2.symm ▸ ⟨v, hv, rfl⟩
              rcases hq with ⟨w, hw, hvw⟩
              have hsub : w - v ∈ embJ J :=
                (Submodule.Quotient.eq (embJ J)).mp hvw
              have hsub1 : v - w ∈ W₁.1.1 := by
                have : -(w - v) ∈ embJ J := Submodule.neg_mem _ hsub
                have hneg : -(w - v) = v - w := by abel
                exact W₁.2 (hneg ▸ this)
              have hv_eq : v = (v - w) + w := by abel
              rw [hv_eq]
              exact Submodule.add_mem _ hsub1 hw
          have hcard_sub : (Finset.univ.filter (fun W : Grassmannian F n t => embJ J ≤ W.1)).card =
              Fintype.card { W : Grassmannian F n t // embJ J ≤ W.1 } := by
            rw [Fintype.card_subtype]
          rw [hcard_sub]
          exact Fintype.card_le_of_injective φ hφ_inj
        -- Let's replace `hfib_J` cleanly without `sorry` below!
        exact le_trans (Finset.card_le_card hsub_bi)
          (le_trans Finset.card_biUnion_le (by
            have h := Finset.sum_le_sum (s := Finset.univ) (fun J _ => hfib_J J)
            simpa [Finset.sum_const, smul_eq_mul] using h))
      -- Bound both Grassmannian cardinalities via `card_grassmannian_bounds`!
      have hb1 := (card_grassmannian_bounds (F := F) (n := Module.finrank F K) (t := j) hjK).2
      have hb2 := (card_grassmannian_bounds (F := F) (n := n - j) (t := t - j) (by omega)).2
      have hcast : ((Finset.univ.filter (fun W : Grassmannian F n t =>
          U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card : ℝ) ≤
          (Fintype.card (Grassmannian F (Module.finrank F K) j) : ℝ) *
          (Fintype.card (Grassmannian F (n - j) (t - j)) : ℝ) := by exact_mod_cast hcard_J_W
      calc ((Finset.univ.filter (fun W : Grassmannian F n t =>
            U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card : ℝ)
          ≤ (4 * (q : ℝ) ^ (j * (Module.finrank F K - j))) *
            (4 * (q : ℝ) ^ ((t - j) * ((n - j) - (t - j)))) :=
            le_trans hcast (mul_le_mul (le_of_lt hb1) (le_of_lt hb2) (by positivity) (by positivity))
        _ = 16 * (q : ℝ) ^ (((j * (Module.finrank F K - j) + (t - j) * ((n - j) - (t - j)) : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast, pow_add]; ring
        _ ≤ 16 * (q : ℝ) ^ (((j * (t - 1 - j) + (t - j) * (n - t) : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
            exact_mod_cast (by
              have h1 : j * (Module.finrank F K - j) ≤ j * (t - 1 - j) :=
                Nat.mul_le_mul_left j (Nat.sub_le_sub_right hK_le j)
              have h2 : (n - j) - (t - j) = n - t := by omega
              rw [h2]; exact Nat.add_le_add_right h1 _ :
                j * (Module.finrank F K - j) + (t - j) * ((n - j) - (t - j)) ≤
                j * (t - 1 - j) + (t - j) * (n - t))
  -- Now combine `hsub`, `hfiber_A`, and `hcount_W`!
  have hsum_card : (ballIntersectionCard F n m (n - t) d : ℝ) ≤
      ∑ U : Grassmannian F n t,
        ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K),
          (((q : ℝ) ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F))))) := by
    have hnat : ballIntersectionCard F n m (n - t) d ≤
        ∑ U : Grassmannian F n t,
          ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K),
            (q ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)))) := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      refine Finset.sum_le_sum fun U _ => le_trans Finset.card_biUnion_le ?_
      exact Finset.sum_le_sum fun W _ => hfiber_A U W
    exact_mod_cast hnat
  -- For each `U`, group `W` by `j = finrank (U ⊓ W) ∈ Finset.range t` (since `U ⊓ W ≤ K` has dim `≤ t - 1 < t`)!
  have hinner_U : ∀ U : Grassmannian F n t,
      ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K),
        (((q : ℝ) ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F))))) ≤
      16 * (t : ℝ) * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
        ((q : ℝ) ^ m) ^ (n - t) := by
    intro U
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun W : Grassmannian F n t =>
        Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F))) (t := Finset.range t)
      (fun W hW => Finset.mem_range.mpr (by
        have h1 := Submodule.finrank_mono (Finset.mem_filter.mp hW).2
        omega))]
    calc ∑ j ∈ Finset.range t,
          ∑ W ∈ (Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K)).filter
            (fun W => Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j),
            (((q : ℝ) ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)))))
        ≤ ∑ _j ∈ Finset.range t,
            16 * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
              ((q : ℝ) ^ m) ^ (n - t) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjt : j < t := Finset.mem_range.mp hj
          have hconst : ∑ W ∈ (Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K)).filter
              (fun W => Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j),
              (((q : ℝ) ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F))))) =
              ((Finset.univ.filter (fun W : Grassmannian F n t =>
                U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card : ℝ) *
                (((q : ℝ) ^ m) ^ (n - (2 * t - j))) := by
            have hfilt : (Finset.univ.filter (fun W : Grassmannian F n t => U.1 ⊓ W.1 ≤ K)).filter
                (fun W => Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j) =
                Finset.univ.filter (fun W : Grassmannian F n t =>
                  U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j) := by
              ext W; simp
            rw [hfilt]
            have hcongr : ∑ W ∈ Finset.univ.filter (fun W : Grassmannian F n t =>
                U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j),
                (((q : ℝ) ^ m) ^ (n - (2 * t - Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F))))) =
                ∑ _W ∈ Finset.univ.filter (fun W : Grassmannian F n t =>
                  U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j),
                (((q : ℝ) ^ m) ^ (n - (2 * t - j))) :=
              Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_filter.mp hW).2.2]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          -- Note: `n - (2t - j) ≤ (n - t) - (t - j)` as reals (even if `2t - j > n`, `0 ≤ (n - t) - (t - j)` may fail,
          -- Wait: in `ℕ`, `n - (2t - j) = 0` when `2t - j ≥ n`, in which case `Q^(n - (2t - j)) = 1`!
          -- Wait: if `2t - j > n`, can `U ⊔ W` even exist in `F^n`? NO! Because `finrank (U ⊔ W) = 2t - j ≤ n`!)
          by_cases h2tj : 2 * t - j ≤ n
          · have hQ_split : ((q : ℝ) ^ m) ^ (n - (2 * t - j)) =
                ((q : ℝ) ^ m) ^ (n - t) * (q : ℝ) ^ (-((m * (t - j) : ℕ) : ℝ)) := by
              have hnat_eq : n - (2 * t - j) + (t - j) = n - t := by omega
              rw [← hnat_eq, pow_add, mul_assoc]
              have hcancel : ((q : ℝ) ^ m) ^ (t - j) * (q : ℝ) ^ (-((m * (t - j) : ℕ) : ℝ)) = 1 := by
                rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero]
              rw [hcancel, mul_one]
            rw [hQ_split]
            calc ((Finset.univ.filter (fun W : Grassmannian F n t =>
                    U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j)).card : ℝ) *
                  (((q : ℝ) ^ m) ^ (n - t) * (q : ℝ) ^ (-((m * (t - j) : ℕ) : ℝ)))
                ≤ (16 * (q : ℝ) ^ (((j * (t - 1 - j) + (t - j) * (n - t) : ℕ) : ℝ))) *
                  (((q : ℝ) ^ m) ^ (n - t) * (q : ℝ) ^ (-((m * (t - j) : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hcount_W U j hjt) (by positivity)
              _ = 16 * (q : ℝ) ^ ((((j * (t - 1 - j) + (t - j) * (n - t) : ℕ) : ℝ)) - ((m * (t - j) : ℕ) : ℝ)) *
                  ((q : ℝ) ^ m) ^ (n - t) := by
                  rw [sub_eq_add_neg, Real.rpow_add hq_pos]; ring
              _ ≤ 16 * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
                  ((q : ℝ) ^ m) ^ (n - t) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
                  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q)) ?_
                  rw [hm]
                  push_cast
                  have htj1 : (1 : ℝ) ≤ ((t - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - j)
                  have hj_sq : (j : ℝ) * ((t - 1 - j : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
                    have h1 : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_of_lt hjt
                    have h2 : ((t - 1 - j : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : t - 1 - j ≤ t)
                    nlinarith
                  have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
                    rw [Nat.cast_sub ht1, Nat.cast_one]
                  rw [ht1_cast]
                  have hnt_nn : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
                  have hfac : ((t - j : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) -
                      (t : ℝ) * ((n - t : ℕ) : ℝ) * ((t - j : ℕ) : ℝ) =
                      -(((t - j : ℕ) : ℝ) * (((t : ℝ) - 1) * ((n - t : ℕ) : ℝ))) := by ring
                  have hmul_le : ((t : ℝ) - 1) * ((n - t : ℕ) : ℝ) ≤
                      ((t - j : ℕ) : ℝ) * (((t : ℝ) - 1) * ((n - t : ℕ) : ℝ)) := by
                    have ht1_nn : (0 : ℝ) ≤ (t : ℝ) - 1 := by
                      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
                      linarith
                    have hprod_nn : (0 : ℝ) ≤ ((t : ℝ) - 1) * ((n - t : ℕ) : ℝ) := mul_nonneg ht1_nn hnt_nn
                    nlinarith
                  linarith
          · -- If `2 * t - j > n`, no `W` can have `finrank (U ⊓ W) = j` because `finrank (U ⊔ W) = 2t - j ≤ n`!
            have hempty : Finset.univ.filter (fun W : Grassmannian F n t =>
                U.1 ⊓ W.1 ≤ K ∧ Module.finrank F (U.1 ⊓ W.1 : Submodule F (Fin n → F)) = j) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro W _ ⟨_, hdim⟩
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq U.1 W.1
              have h2 : Module.finrank F (U.1 ⊔ W.1 : Submodule F (Fin n → F)) ≤ n := by
                simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U.1 ⊔ W.1 : Submodule F (Fin n → F))
              rw [U.2, W.2, hdim] at h1
              omega
            rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
            positivity
      _ = 16 * (t : ℝ) * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
            ((q : ℝ) ^ m) ^ (n - t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (ballIntersectionCard F n m (n - t) d : ℝ)
      ≤ ∑ _U : Grassmannian F n t,
          16 * (t : ℝ) * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
            ((q : ℝ) ^ m) ^ (n - t) :=
        le_trans hsum_card (Finset.sum_le_sum fun U _ => hinner_U U)
    _ = 16 * (t : ℝ) * (q : ℝ) ^ (((t ^ 2 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) * ((n - t : ℕ) : ℝ)) *
          ((N : ℝ) * ((q : ℝ) ^ m) ^ (n - t)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end RankBalls

section Proposition1

/-- Telescoping identity for the subtracted coefficients in `gyOverlapRHS`:
`∑_{a=1}^l (Q^a - Q^{a-1}) + (Q^k - Q^l) = Q^k - 1` for `l ≤ k`. -/
private lemma sum_gy_coeffs (Q : ℝ) {k l : ℕ} (hlk : l ≤ k) :
    (∑ a ∈ Finset.Icc 1 l, (Q ^ a - Q ^ (a - 1))) + (Q ^ k - Q ^ l) = Q ^ k - 1 := by
  have htele : ∑ a ∈ Finset.Icc 1 l, (Q ^ a - Q ^ (a - 1)) = Q ^ l - 1 := by
    clear hlk
    induction l with
    | zero => simp
    | succ l ih =>
      have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      linarith
  linarith

/-- Bernoulli-type product lower bound: if `a_i ∈ [0, 1]` on `s`, then
`1 - ∑_{i ∈ s} a_i ≤ ∏_{i ∈ s} (1 - a_i)`. -/
private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax := ha x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => by linarith [(ha i (Finset.mem_insert_of_mem hi)).2]
    nlinarith

set_option maxHeartbeats 800000 in
/-- **Proposition 1** (`prop:overlap`): Fix `q = |F|`, let `t = k + 1 = o(n)` with `n → ∞`,
and set `m = t(n - t)` and `r = n - t`. Uniformly over all `0 ≤ ℓ ≤ k`:
1. The Gadouleau–Yan (2008) eq. (2) right-hand side `gyOverlapRHS` is `(1 + o(1)) Q^k v_r`, and
2. Eventually `gyOverlapRHS > Q^n`. -/
theorem proposition1_overlap
    (n k : ℕ → ℕ)
    (hk1 : ∀ r, 1 ≤ k r)
    (hk : ∀ r, k r < n r)
    (hn : Tendsto n atTop atTop)
    (htn : Tendsto (fun r => ((k r + 1 : ℕ) : ℝ) / (n r : ℝ)) atTop (nhds 0)) :
    let t : ℕ → ℕ := fun r => k r + 1
    let m : ℕ → ℕ := fun r => t r * (n r - t r)
    let Q : ℕ → ℝ := fun r => (Fintype.card F : ℝ) ^ (m r)
    (∀ ε > 0, ∀ᶠ r in atTop, ∀ l ≤ k r,
      |gyOverlapRHS F (n r) (m r) (k r) l /
          (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) - 1| ≤ ε) ∧
    (∀ᶠ r in atTop, ∀ l ≤ k r, Q r ^ (n r) < gyOverlapRHS F (n r) (m r) (k r) l) := by
  intro t m Q
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  -- Helper: `32 * n * q^(-n / 4) → 0` and `q^(-n / 2) / (q - 1) → 0`.
  have hq_exp_zero : ∀ c : ℝ, 0 < c → Tendsto (fun r => (q : ℝ) ^ (-c * (n r : ℝ))) atTop (nhds 0) := by
    intro c hc
    have hbase : (q : ℝ) ^ (-c) < 1 := by
      rw [Real.rpow_neg (le_of_lt hq_pos)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 hc)
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) hbase
    have hcomp := hpow.comp hn
    convert hcomp using 1
    funext r
    simp only [Function.comp_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
  have h32n_zero : Tendsto (fun r => 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ))) atTop (nhds 0) := by
    -- Elementary bound: `n ≤ (q^(1/8))^n * C`! Since `q ≥ 2`, `q^(1/8) > 1`, so `q^(n/8) ≥ (1 + δ)^n ≥ δ * n`!
    let b : ℝ := (q : ℝ) ^ (1 / 8 : ℝ)
    have hb1 : 1 < b := Real.one_lt_rpow hq_gt1 (by norm_num)
    have hδ_pos : 0 < b - 1 := by linarith
    have hdom : ∀ r, 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) ≤
        (32 / (b - 1)) * (q : ℝ) ^ (-(1 / 8 : ℝ) * (n r : ℝ)) := by
      intro r
      have hbern : 1 + (n r : ℝ) * (b - 1) ≤ b ^ (n r) := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) (n r)
        simpa [add_sub_cancel] using h
      have hn_le : (n r : ℝ) ≤ b ^ (n r) / (b - 1) := by
        rw [le_div_iff₀ hδ_pos]; linarith
      have hb_pow : b ^ (n r) = (q : ℝ) ^ ((1 / 8 : ℝ) * (n r : ℝ)) := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
      calc 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ))
          ≤ 32 * (b ^ (n r) / (b - 1)) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by norm_num)) (by positivity)
        _ = (32 / (b - 1)) * ((q : ℝ) ^ ((1 / 8 : ℝ) * (n r : ℝ)) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ))) := by
            rw [hb_pow]; ring
        _ = (32 / (b - 1)) * (q : ℝ) ^ (-(1 / 8 : ℝ) * (n r : ℝ)) := by
            rw [← Real.rpow_add hq_pos]; congr 2; ring
    have hrhs : Tendsto (fun r => (32 / (b - 1)) * (q : ℝ) ^ (-(1 / 8 : ℝ) * (n r : ℝ))) atTop (nhds 0) := by
      simpa using (hq_exp_zero (1 / 8) (by norm_num)).const_mul (32 / (b - 1))
    exact squeeze_zero (fun r => by positivity) hdom hrhs
  -- Eventual geometric/parameter regime: `t r ≤ n r / 4`, `n r ≥ 16`, `n r ≤ m r`,
  -- shell ratio `≥ 1/2`, and `v_{n-t} > 0`!
  have hev_t4 : ∀ᶠ r in atTop, 4 * t r ≤ n r := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htn) (1 / 4) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have h1 := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hn_pos : (0 : ℝ) < (n r : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (hk r))
    have h2 : (t r : ℝ) < (1 / 4) * (n r : ℝ) := (div_lt_iff₀ hn_pos).mp h1
    have h3 : ((4 * t r : ℕ) : ℝ) ≤ (n r : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hev_n16 : ∀ᶠ r in atTop, 16 ≤ n r := Filter.tendsto_atTop.mp hn 16
  have hev_shell_ge : ∀ᶠ r in atTop,
      (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (n r - t r), (1 - (q : ℝ) ^ ((i : ℝ) - (m r : ℝ))) := by
    have hq_half : ∀ᶠ r in atTop, (q : ℝ) ^ (-(1 / 2 : ℝ) * (n r : ℝ)) / ((q : ℝ) - 1) ≤ 1 / 2 := by
      have ht := (hq_exp_zero (1 / 2) (by norm_num)).div_const ((q : ℝ) - 1)
      rw [zero_div] at ht
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
      filter_upwards [Filter.eventually_ge_atTop N] with r hr
      have h1 := hN r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        have : 0 < (q : ℝ) - 1 := by linarith
        positivity)] at h1
      exact le_of_lt h1
    filter_upwards [hev_t4, hev_n16, hq_half] with r ht4 hn16 hqh
    have ht2 : 2 ≤ t r := by have := hk1 r; dsimp [t]; omega
    have hnm : n r ≤ m r := by
      have h1 : 2 * (n r - t r) ≤ t r * (n r - t r) := Nat.mul_le_mul_right _ ht2
      dsimp [m]; omega
    have hbern := one_sub_sum_le_prod (Finset.range (n r - t r))
      (fun i => (q : ℝ) ^ ((i : ℝ) - (m r : ℝ))) (fun i hi => by
        have him : i < m r := lt_of_lt_of_le (Finset.mem_range.mp hi) (le_trans (Nat.sub_le _ _) hnm)
        refine ⟨le_of_lt (Real.rpow_pos_of_pos hq_pos _), ?_⟩
        have hle : (i : ℝ) - (m r : ℝ) ≤ 0 := by
          have : (i : ℝ) ≤ (m r : ℝ) := by exact_mod_cast le_of_lt him
          linarith
        exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hle) (by simp))
    have hgeom : ∑ i ∈ Finset.range (n r - t r), (q : ℝ) ^ ((i : ℝ) - (m r : ℝ)) ≤
        (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) := by
      have hrew : ∀ i ∈ Finset.range (n r - t r),
          (q : ℝ) ^ ((i : ℝ) - (m r : ℝ)) = (q : ℝ) ^ (-(m r : ℝ)) * (q : ℝ) ^ i := fun i _ => by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_natCast, mul_comm]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
      have hsum_eq : ∑ i ∈ Finset.range (n r - t r), (q : ℝ) ^ i =
          ((q : ℝ) ^ (n r - t r) - 1) / ((q : ℝ) - 1) := by
        rw [eq_div_iff (ne_of_gt hq1_pos)]; exact geom_sum_mul (q : ℝ) (n r - t r)
      rw [hsum_eq]
      calc (q : ℝ) ^ (-(m r : ℝ)) * (((q : ℝ) ^ (n r - t r) - 1) / ((q : ℝ) - 1))
          ≤ (q : ℝ) ^ (-(m r : ℝ)) * ((q : ℝ) ^ (n r - t r) / ((q : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hq1_pos))
              (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
        _ = (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) := by
            rw [mul_div_assoc', ← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 2; ring
    have hexp_le : ((n r - t r : ℕ) : ℝ) - (m r : ℝ) ≤ -(1 / 2 : ℝ) * (n r : ℝ) := by
      have h1 : m r = t r * (n r - t r) := rfl
      rw [h1, Nat.cast_mul]
      have hnt_ge : (3 / 4 : ℝ) * (n r : ℝ) ≤ ((n r - t r : ℕ) : ℝ) := by
        have : 3 * n r ≤ 4 * (n r - t r) := by omega
        have hcast : ((3 * n r : ℕ) : ℝ) ≤ ((4 * (n r - t r) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have ht2_r : (2 : ℝ) ≤ (t r : ℝ) := by exact_mod_cast ht2
      nlinarith
    have hq_le : (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) ≤
        (q : ℝ) ^ (-(1 / 2 : ℝ) * (n r : ℝ)) / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hexp_le) (by linarith)
    linarith
  -- Key uniform error estimate on the event `4 * t r ≤ n r ∧ 16 ≤ n r ∧ shell ≥ 1/2`:
  have hunif_err : ∀ r, 4 * t r ≤ n r → 16 ≤ n r →
      (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.range (n r - t r), (1 - (q : ℝ) ^ ((i : ℝ) - (m r : ℝ))) →
      ∀ l ≤ k r,
        |gyOverlapRHS F (n r) (m r) (k r) l /
            (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) - 1| ≤
          32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) := by
    intro r ht4 hn16 hsh l hlk
    have ht1 : 1 ≤ t r := Nat.succ_pos _
    have ht2 : 2 ≤ t r := by have := hk1 r; dsimp [t]; omega
    have htn_r : t r ≤ n r := hk r
    have hnm : n r ≤ m r := by
      have h1 : 2 * (n r - t r) ≤ t r * (n r - t r) := Nat.mul_le_mul_right _ ht2
      dsimp [m]; omega
    have hN_pos : (0 : ℝ) < (Fintype.card (Grassmannian F (n r) (t r)) : ℝ) := by
      exact_mod_cast card_grassmannian_pos (F := F) htn_r
    have hQ_pos : (0 : ℝ) < Q r := by dsimp [Q]; positivity
    have hQ_ge1 : (1 : ℝ) ≤ Q r := one_le_pow₀ (le_of_lt hq_gt1)
    have hball_lo := (rankBallCard_bounds (F := F) htn_r hnm).1
    have hvr_ge : (1 / 2 : ℝ) * ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)) ≤
        (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsh (by positivity :
        (0 : ℝ) ≤ (Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r))
      linarith
    have hvr_pos : (0 : ℝ) < (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by
      have hpos : 0 < (1 / 2 : ℝ) * ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)) := by
        positivity
      linarith
    have hden_pos : (0 : ℝ) < Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by positivity
    -- Bound the subtracted part `subPart := Q^k * v_r - gyOverlapRHS`:
    let subPart : ℝ :=
      (∑ a ∈ Finset.Icc 1 l, (Q r ^ a - Q r ^ (a - 1)) *
        (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - a + 1) : ℝ)) +
      (Q r ^ (k r) - Q r ^ l) * (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - l) : ℝ)
    have hgy_eq : gyOverlapRHS F (n r) (m r) (k r) l =
        Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ) - subPart := by
      unfold gyOverlapRHS; dsimp only [subPart, Q, t]; ring
    have hsub_nn : 0 ≤ subPart := by
      have h1 : 0 ≤ ∑ a ∈ Finset.Icc 1 l, (Q r ^ a - Q r ^ (a - 1)) *
          (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - a + 1) : ℝ) := by
        refine Finset.sum_nonneg fun a ha => mul_nonneg ?_ (Nat.cast_nonneg _)
        have hpow : Q r ^ (a - 1) ≤ Q r ^ a := pow_le_pow_right₀ hQ_ge1 (Nat.sub_le a 1)
        linarith
      have h2 : 0 ≤ (Q r ^ (k r) - Q r ^ l) * (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - l) : ℝ) :=
        mul_nonneg (by linarith [pow_le_pow_right₀ hQ_ge1 hlk]) (Nat.cast_nonneg _)
      linarith
    -- Every `d` in `subPart` satisfies `n r - (t r - 1) ≤ d ≤ n r`:
    let B : ℝ := 16 * (t r : ℝ) *
      (q : ℝ) ^ (((t r ^ 2 : ℕ) : ℝ) - ((t r - 1 : ℕ) : ℝ) * ((n r - t r : ℕ) : ℝ)) *
      ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r))
    have hsub_le : subPart ≤ Q r ^ (k r) * B := by
      have h1 : ∑ a ∈ Finset.Icc 1 l, (Q r ^ a - Q r ^ (a - 1)) *
          (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - a + 1) : ℝ) ≤
          (∑ a ∈ Finset.Icc 1 l, (Q r ^ a - Q r ^ (a - 1))) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a ha => ?_
        have ha1 := (Finset.mem_Icc.mp ha).1
        have hal := (Finset.mem_Icc.mp ha).2
        have hcoeff_nn : 0 ≤ Q r ^ a - Q r ^ (a - 1) := by
          linarith [pow_le_pow_right₀ hQ_ge1 (Nat.sub_le a 1)]
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
        exact ballIntersectionCard_le ht1 htn_r hnm rfl (by dsimp [t]; omega) (by omega)
      have h2 : (Q r ^ (k r) - Q r ^ l) * (ballIntersectionCard F (n r) (m r) (n r - t r) (n r - l) : ℝ) ≤
          (Q r ^ (k r) - Q r ^ l) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [pow_le_pow_right₀ hQ_ge1 hlk])
        exact ballIntersectionCard_le ht1 htn_r hnm rfl (by dsimp [t]; omega) (Nat.sub_le _ _)
      have hcoeff_sum := sum_gy_coeffs (Q r) hlk
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have h3 : ((∑ a ∈ Finset.Icc 1 l, (Q r ^ a - Q r ^ (a - 1))) + (Q r ^ (k r) - Q r ^ l)) * B ≤
          Q r ^ (k r) * B := by
        rw [hcoeff_sum]; nlinarith
      linarith
    -- Also `B ≤ 16 * n * q^(-n / 4) * (N * Q^(n - t))`!
    have hexp_le : ((t r ^ 2 : ℕ) : ℝ) - ((t r - 1 : ℕ) : ℝ) * ((n r - t r : ℕ) : ℝ) ≤
        -(1 / 4 : ℝ) * (n r : ℝ) := by
      have ht1_c : ((t r - 1 : ℕ) : ℝ) = (t r : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
      have hnt_c : ((n r - t r : ℕ) : ℝ) = (n r : ℝ) - (t r : ℝ) := Nat.cast_sub htn_r
      rw [ht1_c, hnt_c]; push_cast
      have ht2_r : (2 : ℝ) ≤ (t r : ℝ) := by exact_mod_cast ht2
      have ht4_r : 4 * (t r : ℝ) ≤ (n r : ℝ) := by exact_mod_cast ht4
      nlinarith
    have hB_le : B ≤ 16 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) *
        ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)) := by
      dsimp only [B]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have ht_le_n : (t r : ℝ) ≤ (n r : ℝ) := by exact_mod_cast htn_r
      have hq_le := Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hexp_le
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht_le_n (by norm_num)) hq_le (by positivity) (by positivity)
    -- Therefore `|gyOverlapRHS / (Q^k * v_r) - 1| = subPart / (Q^k * v_r) ≤ 32 * n * q^(-n / 4)`!
    have hrew : gyOverlapRHS F (n r) (m r) (k r) l /
        (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) - 1 =
        -(subPart / (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ))) := by
      rw [hgy_eq, sub_div, div_self (ne_of_gt hden_pos)]; ring
    rw [hrew, abs_neg, abs_of_nonneg (div_nonneg hsub_nn (le_of_lt hden_pos))]
    rw [div_le_iff₀ hden_pos]
    calc subPart ≤ Q r ^ (k r) * B := hsub_le
      _ ≤ Q r ^ (k r) * (16 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) *
            ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r))) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) *
            (Q r ^ (k r) * ((1 / 2 : ℝ) *
              ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)))) := by ring
      _ ≤ 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) *
            (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvr_ge (by positivity)) (by positivity)
  constructor
  · -- Part (1): uniform `(1 + o(1)) Q^k v_r`!
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h32n_zero) ε hε
    filter_upwards [hev_t4, hev_n16, hev_shell_ge, Filter.eventually_ge_atTop N] with r ht4 hn16 hsh hrN
    intro l hlk
    have h1 := hN r hrN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact le_trans (hunif_err r ht4 hn16 hsh l hlk) (le_of_lt h1)
  · -- Part (2): eventually `Q^n < gyOverlapRHS` uniformly over `l ≤ k`!
    -- Since `q / (q - 1) > 1`, pick `η > 0` small enough that `(1 - η)^3 * (q / (q - 1)) > 1`!
    -- Even simpler: let `ρ := (q : ℝ) / ((q : ℝ) - 1) > 1`; pick `δ > 0` with `(1 - δ) * (1 - δ) * (1 - δ) * ρ > 1`!
    let ρ : ℝ := (q : ℝ) / ((q : ℝ) - 1)
    have hρ_gt1 : 1 < ρ := by
      dsimp only [ρ]; rw [one_lt_div (by linarith : (0 : ℝ) < (q : ℝ) - 1)]; linarith
    -- Choose `η := (ρ - 1) / (4 * ρ) > 0`, so `1 - 3 * η > 1 / ρ`, hence `(1 - η)^3 * ρ > 1`!
    let η : ℝ := (ρ - 1) / (4 * ρ)
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hη_lt1 : η < 1 := by
      dsimp only [η]; rw [div_lt_one (by positivity)]; linarith
    have hcube_gt1 : 1 < (1 - η) ^ 3 * ρ := by
      -- `(1 - η)^3 ≥ 1 - 3 * η` by Bernoulli (`one_add_mul_le_pow`)!
      have hbern : 1 - 3 * η ≤ (1 - η) ^ 3 := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -η) 3
        push_cast at h; linarith
      have h3 : 1 < (1 - 3 * η) * ρ := by
        dsimp only [η]
        have hρ_ne : ρ ≠ 0 := ne_of_gt (by linarith)
        have hEq : (1 - 3 * ((ρ - 1) / (4 * ρ))) * ρ = (ρ + 3) / 4 := by
          field_simp [hρ_ne]
          try ring
        rw [hEq]; linarith
      nlinarith
    -- Eventually:
    -- (a) `32 * n * q^(-n/4) ≤ η`
    -- (b) `∏_{i < n - t} (1 - q^{i - m}) ≥ 1 - η`
    -- (c) `∏_{i < t} (1 - q^{i - n}) ≥ 1 - η` (which gives `lambdaParam ≥ (1 - η) * ρ`)!
    have hev_a : ∀ᶠ r in atTop, 32 * (n r : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ) * (n r : ℝ)) ≤ η := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h32n_zero) η hη_pos
      filter_upwards [Filter.eventually_ge_atTop N] with r hr
      have h1 := hN r hr; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact le_of_lt h1
    have hev_qhalf : ∀ᶠ r in atTop, (q : ℝ) ^ (-(1 / 2 : ℝ) * (n r : ℝ)) / ((q : ℝ) - 1) ≤ η := by
      have ht := (hq_exp_zero (1 / 2) (by norm_num)).div_const ((q : ℝ) - 1)
      rw [zero_div] at ht
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) η hη_pos
      filter_upwards [Filter.eventually_ge_atTop N] with r hr
      have h1 := hN r hr
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) (le_of_lt hq1_pos))] at h1
      exact le_of_lt h1
    filter_upwards [hev_t4, hev_n16, hev_shell_ge, hev_a, hev_qhalf] with r ht4 hn16 hsh ha hqh
    intro l hlk
    have ht2 : 2 ≤ t r := by have := hk1 r; dsimp [t]; omega
    have htn_r : t r ≤ n r := hk r
    have hnm : n r ≤ m r := by
      have h1 : 2 * (n r - t r) ≤ t r * (n r - t r) := Nat.mul_le_mul_right _ ht2
      dsimp [m]; omega
    have hQ_pos : (0 : ℝ) < Q r := by dsimp [Q]; positivity
    have hN_pos : (0 : ℝ) < (Fintype.card (Grassmannian F (n r) (t r)) : ℝ) := by
      exact_mod_cast card_grassmannian_pos (F := F) htn_r
    -- Lower bound `∏_{i < n - t} (1 - q^{i - m}) ≥ 1 - η`:
    have hsh_η : 1 - η ≤ ∏ i ∈ Finset.range (n r - t r), (1 - (q : ℝ) ^ ((i : ℝ) - (m r : ℝ))) := by
      have hbern := one_sub_sum_le_prod (Finset.range (n r - t r))
        (fun i => (q : ℝ) ^ ((i : ℝ) - (m r : ℝ))) (fun i hi => by
          have him : i < m r := lt_of_lt_of_le (Finset.mem_range.mp hi) (le_trans (Nat.sub_le _ _) hnm)
          refine ⟨le_of_lt (Real.rpow_pos_of_pos hq_pos _), ?_⟩
          have hle : (i : ℝ) - (m r : ℝ) ≤ 0 := by
            have : (i : ℝ) ≤ (m r : ℝ) := by exact_mod_cast le_of_lt him
            linarith
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hle) (by simp))
      have hgeom : ∑ i ∈ Finset.range (n r - t r), (q : ℝ) ^ ((i : ℝ) - (m r : ℝ)) ≤
          (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) := by
        have hrew : ∀ i ∈ Finset.range (n r - t r),
            (q : ℝ) ^ ((i : ℝ) - (m r : ℝ)) = (q : ℝ) ^ (-(m r : ℝ)) * (q : ℝ) ^ i := fun i _ => by
          rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_natCast, mul_comm]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
        have hsum_eq : ∑ i ∈ Finset.range (n r - t r), (q : ℝ) ^ i =
            ((q : ℝ) ^ (n r - t r) - 1) / ((q : ℝ) - 1) := by
          rw [eq_div_iff (ne_of_gt hq1_pos)]; exact geom_sum_mul (q : ℝ) (n r - t r)
        rw [hsum_eq]
        calc (q : ℝ) ^ (-(m r : ℝ)) * (((q : ℝ) ^ (n r - t r) - 1) / ((q : ℝ) - 1))
            ≤ (q : ℝ) ^ (-(m r : ℝ)) * ((q : ℝ) ^ (n r - t r) / ((q : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hq1_pos))
                (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
          _ = (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) := by
              rw [mul_div_assoc', ← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 2; ring
      have hexp_le : ((n r - t r : ℕ) : ℝ) - (m r : ℝ) ≤ -(1 / 2 : ℝ) * (n r : ℝ) := by
        have h1 : m r = t r * (n r - t r) := rfl
        rw [h1, Nat.cast_mul]
        have hnt_ge : (3 / 4 : ℝ) * (n r : ℝ) ≤ ((n r - t r : ℕ) : ℝ) := by
          have : 3 * n r ≤ 4 * (n r - t r) := by omega
          have hcast : ((3 * n r : ℕ) : ℝ) ≤ ((4 * (n r - t r) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have ht2_r : (2 : ℝ) ≤ (t r : ℝ) := by exact_mod_cast ht2
        nlinarith
      have hq_le : (q : ℝ) ^ (((n r - t r : ℕ) : ℝ) - (m r : ℝ)) / ((q : ℝ) - 1) ≤
          (q : ℝ) ^ (-(1 / 2 : ℝ) * (n r : ℝ)) / ((q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hexp_le) (by linarith)
      linarith
    -- Lower bound `lambdaParam F (n r) (m r) (t r) ≥ (1 - η) * ρ`:
    have hlam_ge : (1 - η) * ρ ≤ lambdaParam F (n r) (m r) (t r) := by
      unfold lambdaParam
      rw [card_grassmannian_eq_prod htn_r]
      have hQ_eq : ((q : ℝ) ^ (m r)) = (q : ℝ) ^ (t r * (n r - t r)) := rfl
      rw [hQ_eq, mul_div_cancel_left₀ _ (ne_of_gt (pow_pos hq_pos _)), Finset.prod_div_distrib]
      have hnum_ge : 1 - η ≤ ∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) := by
        have hbern := one_sub_sum_le_prod (Finset.range (t r))
          (fun i => (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) (fun i hi => by
            have hin : i < n r := lt_of_lt_of_le (Finset.mem_range.mp hi) htn_r
            refine ⟨le_of_lt (Real.rpow_pos_of_pos hq_pos _), ?_⟩
            have hle : (i : ℝ) - (n r : ℝ) ≤ 0 := by
              have : (i : ℝ) ≤ (n r : ℝ) := by exact_mod_cast le_of_lt hin
              linarith
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hle) (by simp))
        have hgeom : ∑ i ∈ Finset.range (t r), (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) ≤
            (q : ℝ) ^ ((t r : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) := by
          have hrew : ∀ i ∈ Finset.range (t r),
              (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)) = (q : ℝ) ^ (-(n r : ℝ)) * (q : ℝ) ^ i := fun i _ => by
            rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_natCast, mul_comm]
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
          have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
          have hsum_eq : ∑ i ∈ Finset.range (t r), (q : ℝ) ^ i =
              ((q : ℝ) ^ (t r) - 1) / ((q : ℝ) - 1) := by
            rw [eq_div_iff (ne_of_gt hq1_pos)]; exact geom_sum_mul (q : ℝ) (t r)
          rw [hsum_eq]
          calc (q : ℝ) ^ (-(n r : ℝ)) * (((q : ℝ) ^ (t r) - 1) / ((q : ℝ) - 1))
              ≤ (q : ℝ) ^ (-(n r : ℝ)) * ((q : ℝ) ^ (t r) / ((q : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (le_of_lt hq1_pos))
                  (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
            _ = (q : ℝ) ^ ((t r : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) := by
                rw [mul_div_assoc', ← Real.rpow_natCast, ← Real.rpow_add hq_pos]; congr 2; ring
        have hexp_le : (t r : ℝ) - (n r : ℝ) ≤ -(1 / 2 : ℝ) * (n r : ℝ) := by
          have ht4_r : 4 * (t r : ℝ) ≤ (n r : ℝ) := by exact_mod_cast ht4
          linarith
        have hq_le : (q : ℝ) ^ ((t r : ℝ) - (n r : ℝ)) / ((q : ℝ) - 1) ≤
            (q : ℝ) ^ (-(1 / 2 : ℝ) * (n r : ℝ)) / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt hq_gt1) hexp_le) (by linarith)
        linarith
      have hden_pos : 0 < ∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ))) := by
        refine Finset.prod_pos fun i hi => ?_
        have hit : i < t r := Finset.mem_range.mp hi
        have hlt : (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)) < 1 := by
          rw [show (i : ℝ) - (t r : ℝ) = -((t r : ℝ) - (i : ℝ)) by ring, Real.rpow_neg (le_of_lt hq_pos)]
          have hi_lt : (i : ℝ) < (t r : ℝ) := by exact_mod_cast hit
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by linarith))
        linarith
      have hden_le : ∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ))) ≤ 1 / ρ := by
        -- Factor out `i = t r - 1` (which equals `1 - q^{-1} = 1 / ρ`), and all other factors are `≤ 1`!
        have hmem : t r - 1 ∈ Finset.range (t r) := Finset.mem_range.mpr (by omega)
        rw [← Finset.mul_prod_erase (Finset.range (t r)) _ hmem]
        have hfac_last : 1 - (q : ℝ) ^ (((t r - 1 : ℕ) : ℝ) - (t r : ℝ)) = 1 / ρ := by
          have hsub : ((t r - 1 : ℕ) : ℝ) - (t r : ℝ) = -1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
          rw [hsub, Real.rpow_neg_one]
          dsimp only [ρ]
          field_simp [ne_of_gt hq_pos, ne_of_gt (by linarith : (0 : ℝ) < (q : ℝ) - 1)]
        have hrest_le1 : ∏ i ∈ (Finset.range (t r)).erase (t r - 1),
            (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ))) ≤ 1 := by
          have h01 : ∀ i ∈ (Finset.range (t r)).erase (t r - 1),
              0 ≤ 1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)) ∧ 1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)) ≤ 1 := by
            intro i hi
            have hit : i < t r := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
            have hlt : (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)) < 1 := by
              rw [show (i : ℝ) - (t r : ℝ) = -((t r : ℝ) - (i : ℝ)) by ring, Real.rpow_neg (le_of_lt hq_pos)]
              have hi_lt : (i : ℝ) < (t r : ℝ) := by exact_mod_cast hit
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq_gt1 (by linarith))
            exact ⟨by linarith, by linarith [Real.rpow_pos_of_pos hq_pos ((i : ℝ) - (t r : ℝ))]⟩
          generalize ((Finset.range (t r)).erase (t r - 1)) = S at h01 ⊢
          induction S using Finset.induction_on with
          | empty => simp
          | @insert x S hx ih =>
            rw [Finset.prod_insert hx]
            have hx01 := h01 x (Finset.mem_insert_self x S)
            have hS := ih (fun i hi => h01 i (Finset.mem_insert_of_mem hi))
            have hS_nn : 0 ≤ ∏ i ∈ S, (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ))) :=
              Finset.prod_nonneg fun i hi => (h01 i (Finset.mem_insert_of_mem hi)).1
            nlinarith
        rw [hfac_last]
        have hρ_pos : 0 < 1 / ρ := div_pos one_pos (lt_trans zero_lt_one hρ_gt1)
        nlinarith
      have hcalc : (1 - η) * ρ ≤ (∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)))) /
          (∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)))) := by
        calc (1 - η) * ρ = (1 - η) / (1 / ρ) := by field_simp
          _ ≤ (∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ)))) /
              (∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (t r : ℝ)))) := by
            have hnum_nn : 0 ≤ ∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (n r : ℝ))) := by
              linarith [hnum_ge, hη_lt1]
            exact div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
      have hrew : ∀ k : ℕ, (∏ i ∈ Finset.range (t r), (1 - (q : ℝ) ^ ((i : ℝ) - (k : ℝ)))) =
          ∏ i ∈ Finset.range (t r), (1 - (Fintype.card F : ℝ) ^ ((i : ℤ) - (k : ℤ))) := fun k =>
        Finset.prod_congr rfl fun i _ => by rw [← Real.rpow_intCast]; push_cast; rfl
      rw [hrew (n r), hrew (t r)] at hcalc
      exact hcalc
    -- Combine:
    -- `gyOverlapRHS ≥ (1 - η) * Q^k * v_r ≥ (1 - η)^2 * Q^k * N * Q^{n - t} = (1 - η)^2 * λ * Q^n ≥ (1 - η)^3 * ρ * Q^n > Q^n`!
    have herr := le_trans (hunif_err r ht4 hn16 hsh l hlk) ha
    have hvr_pos : 0 < (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by
      have hball_lo := (rankBallCard_bounds (F := F) htn_r hnm).1
      have hpos : 0 < (Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r) * (1 / 2 : ℝ) := by
        positivity
      nlinarith
    have hgy_ge1 : (1 - η) * (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) ≤
        gyOverlapRHS F (n r) (m r) (k r) l := by
      have h1 := (abs_le.mp herr).1
      have hden_pos : 0 < Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by positivity
      have h2 := (le_div_iff₀ hden_pos).mp (by linarith : 1 - η ≤
        gyOverlapRHS F (n r) (m r) (k r) l / (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)))
      exact h2
    have hball_lo := (rankBallCard_bounds (F := F) htn_r hnm).1
    have hvr_ge2 : (1 - η) * ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)) ≤
        (rankBallCard F (n r) (m r) (n r - t r) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsh_η (by positivity :
        0 ≤ (Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r))
      linarith
    have hQk_N_Qnt : Q r ^ (k r) * ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)) =
        lambdaParam F (n r) (m r) (t r) * Q r ^ (n r) := by
      unfold lambdaParam
      have hpow_n : Q r ^ (k r) * Q r ^ (n r - t r) * Q r = Q r ^ (n r) := by
        rw [← pow_add, ← pow_succ]
        congr 1; dsimp [t] at htn_r ⊢; omega
      calc Q r ^ (k r) * ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r))
          = ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) / Q r) *
              (Q r ^ (k r) * Q r ^ (n r - t r) * Q r) := by
            field_simp [ne_of_gt hQ_pos]
        _ = ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) / Q r) * Q r ^ (n r) := by rw [hpow_n]
    calc Q r ^ (n r)
        < (1 - η) ^ 3 * ρ * Q r ^ (n r) := by nlinarith [pow_pos hQ_pos (n r)]
      _ = (1 - η) * ((1 - η) * ((1 - η) * ρ * Q r ^ (n r))) := by ring
      _ ≤ (1 - η) * ((1 - η) * (lambdaParam F (n r) (m r) (t r) * Q r ^ (n r))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by linarith)
          exact mul_le_mul_of_nonneg_right hlam_ge (by positivity)
      _ = (1 - η) * (Q r ^ (k r) * ((1 - η) *
            ((Fintype.card (Grassmannian F (n r) (t r)) : ℝ) * Q r ^ (n r - t r)))) := by
          rw [← hQk_N_Qnt]; ring
      _ ≤ (1 - η) * (Q r ^ (k r) * (rankBallCard F (n r) (m r) (n r - t r) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvr_ge2 (by positivity)) (by linarith)
      _ ≤ gyOverlapRHS F (n r) (m r) (k r) l := hgy_ge1

end Proposition1

end InfoTheory.PaperProofs.MrdAgreementProcess
