import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.Defs

/-!
# Lemma 2 (`lem:rank-nullity`): Exact Rank-Nullity Identity and Support Lower Bound

Formalizes Lemma 2 of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
- For any finite set `S` in a vector space `V` over an arbitrary field `F` and subspace `K ≤ V`:
  - `im(Φ_K) ≤ K`, `ker(Φ_K) = R_K(S)`,
  - `Δ_∞(S mod K) = dim(im(Φ_K)) + dim(R_K(S)) ≤ dim(K) + dim(R_K(S))`,
- For any nonzero `c ∈ R_K(S)` with support `T = supp(c)` and `U(c) = span(T - T)`:
  - `dim(K ∩ U(c)) ≥ ⌈|T| / 2⌉ - dim(R_K(T))`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module

section FiberRankCore

variable {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Aggregation map summing coefficients on each occupied coset `j : κ`. -/
def aggregate (F : Type*) [Field F] {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (z : ι → κ) : (ι → F) →ₗ[F] (κ → F) where
  toFun c j := ∑ i with z i = j, c i
  map_add' := by intro x y; ext j; simp [sum_add_distrib]
  map_smul' := by intro a x; ext j; simp [mul_sum]

abbrev Balanced (F : Type*) [Field F] {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (z : ι → κ) := LinearMap.ker (aggregate F z)

omit [Fintype κ] in
theorem fiber_zero {z : ι → κ} (c : Balanced F z) (j : κ) :
    ∑ i with z i = j, c.val i = 0 :=
  congrFun (LinearMap.mem_ker.mp c.property) j

omit [Fintype κ] in
theorem aggregate_surjective (F : Type*) [Field F] {z : ι → κ}
    (hz : Function.Surjective z) : Function.Surjective (aggregate F z) := by
  classical
  choose u hu using hz
  intro y
  refine ⟨fun i => if u (z i) = i then y (z i) else 0, ?_⟩
  funext j
  change (∑ i with z i = j, if u (z i) = i then y (z i) else 0) = y j
  have h : u j ∈ univ.filter (fun i => z i = j) := by simp [hu]
  rw [sum_eq_single_of_mem (u j) h]
  · simp [hu]
  · intro i hi hn
    simp [(mem_filter.mp hi).2, Ne.symm hn]

theorem dim_balanced (F : Type*) [Field F] {z : ι → κ} (hz : Function.Surjective z) :
    finrank F (Balanced F z) = Fintype.card ι - Fintype.card κ := by
  have h := (aggregate F z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (aggregate_surjective F hz), finrank_top,
      finrank_pi, finrank_pi] at h
  unfold Balanced
  omega

/-- Evaluation map `Φ_K(c) = ∑_i c_i • p_i` on balanced vectors. -/
def phi {F V ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] [DecidableEq κ] (p : ι → V) (z : ι → κ) : Balanced F z →ₗ[F] V where
  toFun c := ∑ i, c.val i • p i
  map_add' := by intro x y; simp [add_smul, sum_add_distrib]
  map_smul' := by intro a x; simp [smul_sum, mul_smul]

abbrev Relations (F : Type*) [Field F] {V ι κ : Type*} [AddCommGroup V] [Module F V]
    [Fintype ι] [DecidableEq κ] (p : ι → V) (z : ι → κ) :=
  LinearMap.ker (phi (F := F) p z)

theorem rank_identity (p : ι → V) {z : ι → κ} (hz : Function.Surjective z) :
    Fintype.card ι - Fintype.card κ =
      finrank F (LinearMap.range (phi (F := F) p z)) + finrank F (Relations F p z) := by
  rw [← dim_balanced F hz]
  exact (phi (F := F) p z).finrank_range_add_finrank_ker.symm

theorem image_le (p : ι → V) {z : ι → κ} (hz : Function.Surjective z)
    (K : Submodule F V) (hk : ∀ i j, z i = z j → p i - p j ∈ K) :
    LinearMap.range (phi (F := F) p z) ≤ K := by
  choose u hu using hz
  rintro _ ⟨c, rfl⟩
  change (∑ i, c.val i • p i) ∈ K
  rw [← sum_fiberwise_of_maps_to (g := z) (t := univ) (fun i _ => mem_univ _)]
  apply Submodule.sum_mem
  intro j _
  have h : (∑ i with z i = j, c.val i • (p i - p (u j))) ∈ K := by
    apply Submodule.sum_mem
    intro i hi
    exact K.smul_mem _ (hk i (u j) ((mem_filter.mp hi).2.trans (hu j).symm))
  simpa only [smul_sub, sum_sub_distrib, ← sum_smul, fiber_zero, zero_smul, sub_zero] using h

theorem rank_bound [FiniteDimensional F V] (p : ι → V) {z : ι → κ} (hz : Function.Surjective z)
    (K : Submodule F V) (hk : ∀ i j, z i = z j → p i - p j ∈ K) :
    Fintype.card ι - Fintype.card κ ≤ finrank F K + finrank F (Relations F p z) := by
  rw [rank_identity (F := F) p hz]
  exact Nat.add_le_add_right (Submodule.finrank_mono (image_le p hz K hk)) _

theorem twice_fibers {z : ι → κ} (hz : Function.Surjective z)
    (c : Balanced F z) (hc : ∀ i, c.val i ≠ 0) : 2 * Fintype.card κ ≤ Fintype.card ι := by
  have h (j : κ) : 2 ≤ (univ.filter fun i => z i = j).card := by
    obtain ⟨a, ha⟩ := hz j
    have hm : a ∈ univ.filter (fun i => z i = j) := by simp [ha]
    by_cases hex : ∃ b, z b = j ∧ a ≠ b
    · obtain ⟨b, hb, hne⟩ := hex
      exact one_lt_card.mpr ⟨a, hm, b, by simp [hb], hne⟩
    · have h0 := fiber_zero c j
      rw [sum_eq_single_of_mem a hm] at h0
      · exact (hc a h0).elim
      · intro i hi hi'
        exact (hex ⟨i, (mem_filter.mp hi).2, Ne.symm hi'⟩).elim
  have he := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := z)
    (fun {_} _ => mem_univ _)
  have hl := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← he, card_univ, sum_const, card_univ, smul_eq_mul, Nat.mul_comm] at hl
  exact hl

theorem support_bound [FiniteDimensional F V] (p : ι → V) {z : ι → κ} (hz : Function.Surjective z)
    (K : Submodule F V) (hk : ∀ i j, z i = z j → p i - p j ∈ K)
    (c : Balanced F z) (hc : ∀ i, c.val i ≠ 0) :
    (Fintype.card ι + 1) / 2 - finrank F (Relations F p z) ≤
      finrank F ↥(K ⊓ Submodule.span F {v | ∃ i j, v = p i - p j}) := by
  let U := Submodule.span F {v | ∃ i j, v = p i - p j}
  have h := rank_bound p hz (K ⊓ U) (fun i j hij =>
    ⟨hk i j hij, Submodule.subset_span ⟨i, j, rfl⟩⟩)
  have ht := twice_fibers hz c hc
  change _ ≤ finrank F ↥(K ⊓ U)
  omega

end FiberRankCore

/-! ### Quotient-Map Packaging for Lemma 2 (`lem:rank-nullity`) -/

section Lemma2Packaging

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The occupied `K`-cosets of `S` as a subtype. -/
abbrev OccupiedCosets (S : Finset V) (K : Submodule F V) :=
  letI := Classical.decEq (V ⧸ K)
  {q : V ⧸ K // q ∈ S.image K.mkQ}

/-- Surjective quotient map from `S` onto its occupied `K`-cosets. -/
def cosetMap (S : Finset V) (K : Submodule F V) : S → OccupiedCosets S K :=
  fun x => ⟨K.mkQ x.val, by
    classical
    exact Finset.mem_image_of_mem K.mkQ x.property⟩

lemma cosetMap_surjective (S : Finset V) (K : Submodule F V) :
    Function.Surjective (cosetMap S K) := by
  classical
  rintro ⟨q, hq⟩
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

lemma cosetMap_sub_mem (S : Finset V) (K : Submodule F V) (i j : S)
    (h : cosetMap S K i = cosetMap S K j) : i.val - j.val ∈ K := by
  have hq : K.mkQ i.val = K.mkQ j.val := congrArg Subtype.val h
  rw [← sub_eq_zero, ← map_sub] at hq
  exact (Submodule.Quotient.mk_eq_zero K).mp hq

/-- The `K`-balanced affine-relation space `R_K(S)`. -/
abbrev affRelK (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) (K : Submodule F V) :=
  letI := Classical.decEq (V ⧸ K)
  Relations F (fun x : S => x.val) (cosetMap S K)

/-- The full affine-relation space `R(S) = R_⊤(S)`. -/
abbrev affRel (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) :=
  affRelK F S ⊤

/-- The evaluation map `Φ_K : F_0^S(K) → V`. -/
abbrev phiK (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) (K : Submodule F V) :=
  letI := Classical.decEq (V ⧸ K)
  phi (F := F) (fun x : S => x.val) (cosetMap S K)

/-- **Lemma 2 (`lem:rank-nullity`), Part 1**:
For any finite `S ⊆ V` over an arbitrary field `F` and subspace `K ≤ V`:
1. `im(Φ_K) ≤ K`,
2. `Δ_∞(S mod K) = dim(im(Φ_K)) + dim(R_K(S))`,
3. `Δ_∞(S mod K) ≤ dim(K) + dim(R_K(S))`. -/
theorem lemma_rank_nullity_identity [FiniteDimensional F V]
    (S : Finset V) (K : Submodule F V) :
    LinearMap.range (phiK F S K) ≤ K ∧
    deltaInf S K = finrank F (LinearMap.range (phiK F S K)) + finrank F (affRelK F S K) ∧
    deltaInf S K ≤ finrank F K + finrank F (affRelK F S K) := by
  classical
  have hsurj := cosetMap_surjective S K
  have him : LinearMap.range (phiK F S K) ≤ K :=
    image_le (F := F) (fun x : S => x.val) hsurj K (cosetMap_sub_mem S K)
  have hid := rank_identity (F := F) (fun x : S => x.val) hsurj
  have hcard : Fintype.card S - Fintype.card (OccupiedCosets S K) = deltaInf S K := by
    simp [deltaInf, Fintype.card_coe]
  rw [hcard] at hid
  refine ⟨him, hid, ?_⟩
  rw [hid]
  exact Nat.add_le_add_right (Submodule.finrank_mono him) _

/-- **Lemma 2 (`lem:rank-nullity`), Part 2 (Support Lower Bound)**:
For any `c ∈ R_K(S)` with support `T = {p ∈ S : c_p ≠ 0}` and `U(c) = span(T - T)`,
`⌈|T| / 2⌉ - dim(R_K(T)) ≤ dim(K ∩ U(c))`. -/
theorem lemma_rank_nullity_support_bound [FiniteDimensional F V]
    (S : Finset V) (K : Submodule F V) (c : affRelK F S K) :
    letI := Classical.decEq F
    letI := Classical.decEq V
    let T : Finset V := (S.attach.filter fun x => c.val.val x ≠ 0).image Subtype.val
    (T.card + 1) / 2 - finrank F (affRelK F T K) ≤
      finrank F ↥(K ⊓ affDiffSpan F T) := by
  classical
  intro T
  have hT_mem : ∀ p, p ∈ T ↔ ∃ hp : p ∈ S, c.val.val ⟨p, hp⟩ ≠ 0 := by
    intro p
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hne, rfl⟩; exact ⟨ha, hne⟩
    · rintro ⟨hp, hne⟩; exact ⟨p, hp, hne, rfl⟩
  let cT_fun : T → F := fun x =>
    c.val.val ⟨x.val, ((hT_mem x.val).mp x.property).1⟩
  have hcT_nz : ∀ x : T, cT_fun x ≠ 0 := fun x =>
    ((hT_mem x.val).mp x.property).2
  have hcT_bal : cT_fun ∈ Balanced F (cosetMap T K) := by
    rw [LinearMap.mem_ker]
    ext ⟨q, hq⟩
    change (∑ x : T with cosetMap T K x = ⟨q, hq⟩, cT_fun x) = 0
    have hqS : q ∈ S.image K.mkQ := by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.mem_image_of_mem K.mkQ ((hT_mem p).mp hp).1
    have h0 := fiber_zero (F := F) c.val ⟨q, hqS⟩
    rw [← h0]
    have hfilt_eq :
        (∑ y : S with cosetMap S K y = ⟨q, hqS⟩, c.val.val y) =
        ∑ y ∈ (Finset.univ.filter fun y : S => cosetMap S K y = ⟨q, hqS⟩).filter
          (fun y : S => c.val.val y ≠ 0), c.val.val y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hny
      by_contra hne
      exact hny (Finset.mem_filter.mpr ⟨hy, hne⟩)
    rw [hfilt_eq]
    refine Finset.sum_bij (fun (x : T) _ => ⟨x.val, ((hT_mem x.val).mp x.property).1⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨Subtype.ext (congrArg Subtype.val hx : K.mkQ x.val = q), hcT_nz x⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨⟨y.val, (hT_mem y.val).mpr ⟨y.property, hy.2⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subtype.ext (congrArg Subtype.val hy.1 : K.mkQ y.val = q)
    · intro x _; rfl
  have hsb := support_bound (F := F) (fun x : T => x.val) (cosetMap_surjective T K)
    K (cosetMap_sub_mem T K) ⟨cT_fun, hcT_bal⟩ hcT_nz
  have hspan : Submodule.span F {v : V | ∃ i j : T, v = i.val - j.val} = affDiffSpan F T := by
    unfold affDiffSpan
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨p, hp, q, hq, rfl⟩
    · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨p, hp, q, hq, rfl⟩
  rw [hspan, Fintype.card_coe] at hsb
  exact hsb

end Lemma2Packaging

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
