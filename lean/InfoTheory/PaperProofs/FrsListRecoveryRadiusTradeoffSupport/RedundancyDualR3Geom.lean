import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualCore

/-!
# Lemma 5 (`lem:bad-lines`) and Theorem 3(1) for `r = 3, |S_R| ≤ 9`

Formalizes Appendix A of `paper/frs-list-recovery-radius-tradeoff/main.tex`:
- Shared coset/support reduction to `S_R` and `W = span(S_R - S_R)`.
- **Lemma 5 (`lem:bad-lines`)**: Distinct 1D bad lines span a bad plane.
- **Theorem 3(1) for `r = 3, |S_R| ≤ 9`**: `CBLInf F S ≤ d_0 + 6` for `d_W ∈ {1, 2, 3, 4, 5}`
  using Lemma 5 and Lemma 6 (`lemma_proj_helly`).
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module
open scoped Classical

section R3Geometry

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Helper: prove membership in `Balanced F (cosetMap S K)` from coset-wise vanishing. -/
private lemma mem_balanced_cosetMap {S : Finset V} {K : Submodule F V} {f : S → F}
    (h : ∀ y : V ⧸ K, ∑ x : S with Submodule.Quotient.mk (p := K) x.val = y, f x = 0) :
    f ∈ Balanced F (cosetMap S K) := by
  rw [LinearMap.mem_ker]
  ext ⟨y, hy⟩
  change ∑ x : S with cosetMap S K x = ⟨y, hy⟩, f x = 0
  have hfilt : (Finset.univ.filter fun x : S => cosetMap S K x = ⟨y, hy⟩) =
      (Finset.univ.filter fun x : S => Submodule.Quotient.mk (p := K) x.val = y) := by
    ext x; simp [cosetMap, Subtype.ext_iff]
  rw [hfilt]; exact h y

/-- Helper: extract coset-wise vanishing from `c : Balanced F (cosetMap S K)`. -/
private lemma balanced_coset_sum_zero {S : Finset V} {K : Submodule F V}
    (c : Balanced F (cosetMap S K)) (y : V ⧸ K) :
    ∑ x : S with Submodule.Quotient.mk (p := K) x.val = y, c.val x = 0 := by
  by_cases hy : y ∈ S.image K.mkQ
  · have h := fiber_zero c ⟨y, hy⟩
    have hfilt : (Finset.univ.filter fun x : S => cosetMap S K x = ⟨y, hy⟩) =
        (Finset.univ.filter fun x : S => Submodule.Quotient.mk (p := K) x.val = y) := by
      ext x; simp [cosetMap, Subtype.ext_iff]
    rwa [hfilt] at h
  · refine Finset.sum_eq_zero fun x hx => ?_
    exfalso; exact hy (Finset.mem_image.mpr ⟨x.val, x.property, (Finset.mem_filter.mp hx).2⟩)

/-- The union of supports of all affine relations of `S`:
`S_R := ⋃_{c ∈ R(S)} supp(c)`. -/
def relSupportUnion (S : Finset V) : Finset V :=
  S.filter fun p => ∃ c : affRel F S, p ∈ relSupport c

lemma relSupportUnion_subset (S : Finset V) : relSupportUnion (F := F) S ⊆ S :=
  Finset.filter_subset _ _

omit [FiniteDimensional F V] in
lemma relSupport_subset_relSupportUnion {S : Finset V} (c : affRel F S) :
    relSupport c ⊆ relSupportUnion (F := F) S := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨relSupport_subset c hp, ⟨c, hp⟩⟩

/-- Every point in `relSupport c` for `c ∈ affRelK F S K` shares its `K`-coset with at least
one other point of `S`. -/
lemma two_le_fiber_of_mem_relSupport {S : Finset V} {K : Submodule F V}
    (c : affRelK F S K) {p : V} (hp : p ∈ relSupport (affRelK_mono_map S le_top c)) :
    2 ≤ (S.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p).card := by
  rcases (mem_relSupport_iff (affRelK_mono_map S le_top c) p).mp hp with ⟨hpS, hcp⟩
  let fib := S.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p
  have hp_fib : p ∈ fib := Finset.mem_filter.mpr ⟨hpS, rfl⟩
  by_contra hlt
  push Not at hlt
  have hcard1 : fib.card = 1 := by
    have hge : 1 ≤ fib.card := Finset.card_pos.mpr ⟨p, hp_fib⟩
    have hlt' : fib.card < 2 := hlt
    omega
  have hfib_eq : fib = {p} := Finset.card_eq_one.mp hcard1 |>.elim fun q hq => by
    have hpq : p = q := Finset.mem_singleton.mp (hq ▸ hp_fib)
    rw [hpq]; exact hq
  have hbal := balanced_coset_sum_zero c.val (Submodule.Quotient.mk (p := K) p)
  have hsum : ∑ x : S with Submodule.Quotient.mk (p := K) x.val = Submodule.Quotient.mk (p := K) p,
      c.val.val x = c.val.val ⟨p, hpS⟩ := by
    rw [Finset.sum_eq_single ⟨p, hpS⟩]
    · intro x hx hne
      exfalso
      have hxfib : x.val ∈ fib := Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
      rw [hfib_eq, Finset.mem_singleton] at hxfib
      exact hne (Subtype.ext hxfib)
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have h0 : c.val.val ⟨p, hpS⟩ = 0 := by rw [← hsum]; exact hbal
  exact hcp h0

/-- If `affRelK F (relSupportUnion S) K` has full dimension `finrank F (affRel F (relSupportUnion S))`,
then EVERY `K`-coset meeting `relSupportUnion S` has size at least `2`. -/
lemma all_fibers_ge_two_of_full_affRelK {S : Finset V} {K : Submodule F V}
    (hfull : finrank F (affRelK F (relSupportUnion (F := F) S) K) =
      finrank F (affRel F (relSupportUnion (F := F) S))) :
    ∀ p ∈ relSupportUnion (F := F) S,
      2 ≤ ((relSupportUnion (F := F) S).filter fun q =>
        Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p).card := by
  let SR := relSupportUnion (F := F) S
  have hsurj := affRelK_mono_surjective_of_finrank_eq SR hfull
  intro p hp
  rcases (Finset.mem_filter.mp hp).2 with ⟨c, hpc⟩
  have hc_sub : relSupport c ⊆ SR := relSupport_subset_relSupportUnion c
  let cSR_fn : SR → F := fun x => c.val.val ⟨x.val, relSupportUnion_subset S x.property⟩
  have hsum0 : ∑ x : SR, cSR_fn x = 0 := by
    rw [← (affRelK_sum_zero c).1]
    have hfilt : ∑ x : S, c.val.val x = ∑ x : S with x.val ∈ SR, c.val.val x := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hnot; by_contra hnz
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sub ((mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩)⟩)
    rw [hfilt]; symm
    refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro y _; exact ⟨⟨y.val, relSupportUnion_subset S y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
    · intro _ _; rfl
  have hvec0 : ∑ x : SR, cSR_fn x • x.val = 0 := by
    rw [← (affRelK_sum_zero c).2]
    have hfilt : ∑ x : S, c.val.val x • x.val = ∑ x : S with x.val ∈ SR, c.val.val x • x.val := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hnot
      have hcz : c.val.val x = 0 := by
        by_contra hnz
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sub ((mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩)⟩)
      simp [hcz]
    rw [hfilt]; symm
    refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro y _; exact ⟨⟨y.val, relSupportUnion_subset S y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
    · intro _ _; rfl
  let cSR : affRel F SR := ⟨⟨cSR_fn, mem_balanced_top (F := F) SR cSR_fn hsum0⟩, hvec0⟩
  obtain ⟨cK, hcK⟩ := hsurj cSR
  have hpcK : p ∈ relSupport (affRelK_mono_map SR le_top cK) := by
    rw [hcK]
    exact (mem_relSupport_iff cSR p).mpr ⟨hp, ((mem_relSupport_iff c p).mp hpc).2⟩
  exact two_le_fiber_of_mem_relSupport cK hpcK

/-- Cardinality of `S mod K` when every `K`-coset meeting `S` has size `≥ 2` is at most `|S| / 2`. -/
lemma image_mkQ_card_le_half {S : Finset V} {K : Submodule F V}
    (hge2 : ∀ p ∈ S, 2 ≤ (S.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p).card) :
    2 * (S.image (Submodule.Quotient.mk (p := K))).card ≤ S.card := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := S.image (Submodule.Quotient.mk (p := K)))
    (f := Submodule.Quotient.mk (p := K)) (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  rw [hfib]
  calc 2 * (S.image (Submodule.Quotient.mk (p := K))).card
      = ∑ _y ∈ S.image (Submodule.Quotient.mk (p := K)), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ y ∈ S.image (Submodule.Quotient.mk (p := K)),
          (S.filter fun q => Submodule.Quotient.mk (p := K) q = y).card := by
        refine Finset.sum_le_sum fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        exact hge2 p hp

/-- If `K₁ ⊓ K₂ = ⊥`, then any `K₁`-coset and `K₂`-coset intersect in at most 1 point. -/
lemma coset_inter_card_le_one {S : Finset V} {K₁ K₂ : Submodule F V} (hdisj : K₁ ⊓ K₂ = ⊥)
    (y₁ : V ⧸ K₁) (y₂ : V ⧸ K₂) :
    (S.filter fun p => Submodule.Quotient.mk (p := K₁) p = y₁ ∧
      Submodule.Quotient.mk (p := K₂) p = y₂).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
  have h1 := (Finset.mem_filter.mp hp₁).2
  have h2 := (Finset.mem_filter.mp hp₂).2
  have hd1 : p₁ - p₂ ∈ K₁ := (Submodule.Quotient.eq K₁).mp (h1.1.trans h2.1.symm)
  have hd2 : p₁ - p₂ ∈ K₂ := (Submodule.Quotient.eq K₂).mp (h1.2.trans h2.2.symm)
  have hmem : p₁ - p₂ ∈ K₁ ⊓ K₂ := ⟨hd1, hd2⟩
  rw [hdisj, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Consequently, when `K₁ ⊓ K₂ = ⊥`, `|S| ≤ |S mod K₁| * |S mod K₂|`. -/
lemma card_le_mul_image_mkQ_of_disjoint {S : Finset V} {K₁ K₂ : Submodule F V} (hdisj : K₁ ⊓ K₂ = ⊥) :
    S.card ≤ (S.image (Submodule.Quotient.mk (p := K₁))).card *
      (S.image (Submodule.Quotient.mk (p := K₂))).card := by
  classical
  let f : V → (V ⧸ K₁) × (V ⧸ K₂) := fun p =>
    (Submodule.Quotient.mk (p := K₁) p, Submodule.Quotient.mk (p := K₂) p)
  have hf_inj : Set.InjOn f (S : Set V) := fun p₁ hp₁ p₂ hp₂ h => by
    have h1 : p₁ - p₂ ∈ K₁ := (Submodule.Quotient.eq K₁).mp (congrArg Prod.fst h)
    have h2 : p₁ - p₂ ∈ K₂ := (Submodule.Quotient.eq K₂).mp (congrArg Prod.snd h)
    have hmem : p₁ - p₂ ∈ K₁ ⊓ K₂ := ⟨h1, h2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ ≤ ((S.image (Submodule.Quotient.mk (p := K₁))) ×ˢ (S.image (Submodule.Quotient.mk (p := K₂)))).card := by
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    _ = _ := Finset.card_product _ _

/-- Quotient lower bound: for any nonempty `S` and subspace `K`,
`|S mod K| ≥ finrank(affDiffSpan F S) - finrank(K ⊓ affDiffSpan F S) + 1`. -/
lemma image_mkQ_card_ge_affDim_sub {S : Finset V} (hSne : S.Nonempty) (K : Submodule F V) :
    finrank F (affDiffSpan F S) - finrank F ↥(K ⊓ affDiffSpan F S) + 1 ≤
      (S.image (Submodule.Quotient.mk (p := K))).card := by
  classical
  obtain ⟨p₀, hp₀⟩ := hSne
  let W := affDiffSpan F S
  let f : W →ₗ[F] V ⧸ K := (Submodule.mkQ K).comp W.subtype
  have hker : LinearMap.ker f = (K ⊓ W).comap W.subtype := by
    ext ⟨v, hv⟩; simp [f, Submodule.mem_comap, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  have hker_dim : finrank F (LinearMap.ker f) = finrank F ↥(K ⊓ W) := by
    rw [hker]
    have hle : K ⊓ W ≤ W := inf_le_right
    have heq : Submodule.map W.subtype ((K ⊓ W).comap W.subtype) = K ⊓ W :=
      Submodule.map_comap_eq_self (by simp [hle])
    let e := LinearEquiv.ofInjective (W.subtype.comp ((K ⊓ W).comap W.subtype).subtype)
      (fun x y h => Subtype.ext (Subtype.ext (by exact h)))
    have hrange : LinearMap.range (W.subtype.comp ((K ⊓ W).comap W.subtype).subtype) =
        Submodule.map W.subtype ((K ⊓ W).comap W.subtype) := by
      ext v; simp [and_comm]
    calc finrank F ↥(Submodule.comap W.subtype (K ⊓ W))
        = finrank F ↥(LinearMap.range (W.subtype.comp ((K ⊓ W).comap W.subtype).subtype)) := e.finrank_eq
      _ = finrank F ↥(Submodule.map W.subtype ((K ⊓ W).comap W.subtype)) := by rw [hrange]
      _ = finrank F ↥(K ⊓ W) := by rw [heq]
  have hrn := f.finrank_range_add_finrank_ker
  rw [hker_dim] at hrn
  -- The range of f is spanned by {(q mod K) - (p₀ mod K) | q ∈ S, q mod K ≠ p₀ mod K}!
  let T : Finset (V ⧸ K) := (S.image (Submodule.Quotient.mk (p := K))).erase (Submodule.Quotient.mk (p := K) p₀)
  let U : Finset (V ⧸ K) := T.image (· - Submodule.Quotient.mk (p := K) p₀)
  have hrange_le : LinearMap.range f ≤ Submodule.span F (U : Set (V ⧸ K)) := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change Submodule.mkQ K v ∈ Submodule.span F (U : Set (V ⧸ K))
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨p, hp, q, hq, rfl⟩
      rw [map_sub]
      have hmem : ∀ r ∈ S, Submodule.mkQ K r - Submodule.mkQ K p₀ ∈ Submodule.span F (U : Set (V ⧸ K)) := by
        intro r hr
        by_cases hEq : Submodule.Quotient.mk (p := K) r = Submodule.Quotient.mk (p := K) p₀
        · have : Submodule.mkQ K r - Submodule.mkQ K p₀ = 0 := sub_eq_zero.mpr hEq
          rw [this]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
            (Finset.mem_erase.mpr ⟨hEq, Finset.mem_image_of_mem _ hr⟩)))
      have hrew : Submodule.mkQ K p - Submodule.mkQ K q =
          (Submodule.mkQ K p - Submodule.mkQ K p₀) - (Submodule.mkQ K q - Submodule.mkQ K p₀) := by abel
      rw [hrew]; exact Submodule.sub_mem _ (hmem p hp) (hmem q hq)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hdim_le : finrank F (LinearMap.range f) ≤ (S.image (Submodule.Quotient.mk (p := K))).card - 1 := by
    calc finrank F (LinearMap.range f)
        ≤ finrank F (Submodule.span F (U : Set (V ⧸ K))) := Submodule.finrank_mono hrange_le
      _ ≤ U.card := by simpa [Fintype.card_coe] using finrank_span_le_card (R := F) (U : Set (V ⧸ K))
      _ ≤ T.card := Finset.card_image_le
      _ = (S.image (Submodule.Quotient.mk (p := K))).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hp₀)
  have hpos : 1 ≤ (S.image (Submodule.Quotient.mk (p := K))).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hp₀⟩
  have hrn' : finrank F (LinearMap.range f) + finrank F ↥(K ⊓ affDiffSpan F S) = finrank F (affDiffSpan F S) := hrn
  omega

/-- Reduction of `affRelK F S K` to `S_R = relSupportUnion S` and `K ⊓ W` where `W = affDiffSpan F S_R`:
`finrank F (affRelK F S K) = finrank F (affRelK F S_R (K ⊓ W))`. -/
lemma finrank_affRelK_eq_supportUnion (S : Finset V) (K : Submodule F V) :
    let SR := relSupportUnion (F := F) S
    let W := affDiffSpan F SR
    finrank F (affRelK F S K) = finrank F (affRelK F SR (K ⊓ W)) := by
  classical
  intro SR W
  -- Build a linear equivalence affRelK F S K ≃ₗ[F] affRelK F SR (K ⊓ W)!
  -- Forward map: restrict c : S → F to SR.
  -- Notice that for p, q ∈ SR, p - q ∈ W automatically, so (p - q ∈ K ↔ p - q ∈ K ⊓ W)!
  have hiff_K : ∀ p ∈ SR, ∀ q ∈ SR,
      (Submodule.Quotient.mk (p := K) p = Submodule.Quotient.mk (p := K) q ↔
       Submodule.Quotient.mk (p := K ⊓ W) p = Submodule.Quotient.mk (p := K ⊓ W) q) := by
    intro p hp q hq
    rw [Submodule.Quotient.eq K, Submodule.Quotient.eq (K ⊓ W), Submodule.mem_inf]
    exact ⟨fun h => ⟨h, Submodule.subset_span ⟨p, hp, q, hq, rfl⟩⟩, fun h => h.1⟩
  let toFun : affRelK F S K → affRelK F SR (K ⊓ W) := fun c =>
    ⟨⟨fun x => c.val.val ⟨x.val, relSupportUnion_subset S x.property⟩, mem_balanced_cosetMap fun y => by
      by_cases hy : ∃ p ∈ SR, Submodule.Quotient.mk (p := K ⊓ W) p = y
      · rcases hy with ⟨p, hp, rfl⟩
        have hbal := balanced_coset_sum_zero c.val (Submodule.Quotient.mk (p := K) p)
        rw [← hbal]
        have hfilt : ∑ x : S with Submodule.Quotient.mk (p := K) x.val = Submodule.Quotient.mk (p := K) p, c.val.val x =
            ∑ x : S with Submodule.Quotient.mk (p := K) x.val = Submodule.Quotient.mk (p := K) p ∧ x.val ∈ SR, c.val.val x := by
          symm; apply Finset.sum_subset (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨_, h1, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          intro x hx hnot
          by_contra hnz
          have hxSR : x.val ∈ SR := relSupport_subset_relSupportUnion (affRelK_mono_map S le_top c)
            ((mem_relSupport_iff (affRelK_mono_map S le_top c) x.val).mpr ⟨x.property, hnz⟩)
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxSR⟩)
        rw [hfilt]
        refine Finset.sum_bij (fun x _ => ⟨x.val, relSupportUnion_subset S x.property⟩) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hiff_K x.val x.property p hp).mpr (Finset.mem_filter.mp hx).2, x.property⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
          exact ⟨⟨x.val, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_K x.val h2 p hp).mp h1⟩, rfl⟩
        · intro _ _; rfl
      · push Not at hy
        exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.mp hx).2 (hy x.val x.property)⟩,
     by
      change ∑ x : SR, c.val.val ⟨x.val, relSupportUnion_subset S x.property⟩ • x.val = 0
      rw [← (affRelK_sum_zero c).2]
      have hfilt : ∑ x : S, c.val.val x • x.val = ∑ x : S with x.val ∈ SR, c.val.val x • x.val := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hnot
        have hcz : c.val.val x = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            relSupport_subset_relSupportUnion (affRelK_mono_map S le_top c)
              ((mem_relSupport_iff (affRelK_mono_map S le_top c) x.val).mpr ⟨x.property, hnz⟩)⟩)
        simp [hcz]
      rw [hfilt]
      refine Finset.sum_bij (fun x _ => ⟨x.val, relSupportUnion_subset S x.property⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro x hx; exact ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl⟩
  let invFun : affRelK F SR (K ⊓ W) → affRelK F S K := fun c =>
    affRelK_mono_map S inf_le_left (affRelK_extend (relSupportUnion_subset S) (K ⊓ W) c)
  let e : affRelK F S K ≃ₗ[F] affRelK F SR (K ⊓ W) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun c => by
        apply Subtype.ext; apply Subtype.ext; funext x
        change (if h : x.val ∈ SR then c.val.val ⟨x.val, relSupportUnion_subset S h⟩ else 0) = c.val.val x
        split_ifs with h
        · rfl
        · by_contra hnz
          exact h (relSupport_subset_relSupportUnion (affRelK_mono_map S le_top c)
            ((mem_relSupport_iff (affRelK_mono_map S le_top c) x.val).mpr ⟨x.property, Ne.symm hnz⟩))
      right_inv := fun c => by
        apply Subtype.ext; apply Subtype.ext; funext x
        change (if h : x.val ∈ SR then c.val.val ⟨x.val, h⟩ else 0) = c.val.val x
        rw [dif_pos x.property] }
  exact e.finrank_eq

/-- For `S_R = relSupportUnion S`: `finrank F (affRel F S_R) = finrank F (affRel F S)`, and
when `S_R` is nonempty, `finrank F (affDiffSpan F S_R) + finrank F (affRel F S) = S_R.card - 1`. -/
lemma affDim_supportUnion_add_redundancy (S : Finset V) (hSR : (relSupportUnion (F := F) S).Nonempty) :
    finrank F (affDiffSpan F (relSupportUnion (F := F) S)) + finrank F (affRel F S) =
      (relSupportUnion (F := F) S).card - 1 := by
  have h1 := finrank_affRelK_eq_supportUnion S (⊤ : Submodule F V)
  have h2 : finrank F (affRel F (relSupportUnion (F := F) S)) =
      finrank F (affRelK F (relSupportUnion (F := F) S) (⊤ ⊓ affDiffSpan F (relSupportUnion (F := F) S))) := by
    have := finrank_affRelK_eq_supportUnion (relSupportUnion (F := F) S) (⊤ : Submodule F V)
    -- Direct: every difference of SR lies in W, so (⊤ ⊓ W)-cosets on SR are trivial!
    rw [top_inf_eq]
    have hiff : ∀ p ∈ relSupportUnion (F := F) S, ∀ q ∈ relSupportUnion (F := F) S,
        Submodule.Quotient.mk (p := affDiffSpan F (relSupportUnion (F := F) S)) p =
        Submodule.Quotient.mk (p := affDiffSpan F (relSupportUnion (F := F) S)) q := fun p hp q hq =>
      (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩)
    -- affRelK F SR W ≃ₗ affRel F SR
    have hsurj : Function.Surjective (affRelK_mono_map (F := F) (relSupportUnion (F := F) S) (K₁ := affDiffSpan F (relSupportUnion (F := F) S)) (K₂ := ⊤) le_top) := by
      intro c
      refine ⟨⟨⟨c.val.val, mem_balanced_cosetMap fun y => ?_⟩, c.property⟩, rfl⟩
      by_cases hy : ∃ p ∈ relSupportUnion (F := F) S, Submodule.Quotient.mk (p := affDiffSpan F (relSupportUnion (F := F) S)) p = y
      · rcases hy with ⟨p, hp, rfl⟩
        have hall : (Finset.univ.filter fun x : relSupportUnion (F := F) S =>
            Submodule.Quotient.mk (p := affDiffSpan F (relSupportUnion (F := F) S)) x.val =
            Submodule.Quotient.mk (p := affDiffSpan F (relSupportUnion (F := F) S)) p) = Finset.univ := by
          ext x; simp [hiff x.val x.property p hp]
        rw [hall]; exact (affRelK_sum_zero c).1
      · push Not at hy
        exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.mp hx).2 (hy x.val x.property)
    have hinj : Function.Injective (affRelK_mono_map (F := F) (relSupportUnion (F := F) S) (K₁ := affDiffSpan F (relSupportUnion (F := F) S)) (K₂ := ⊤) le_top) :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
    exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq.symm
  have h3 := finrank_affRel_eq_redundancy (F := F) hSR
  unfold affRedundancy affDim at h3
  have hle : finrank F (affDiffSpan F (relSupportUnion (F := F) S)) ≤ (relSupportUnion (F := F) S).card - 1 := by
    obtain ⟨p₀, hp₀⟩ := hSR
    have h4 := image_mkQ_card_ge_affDim_sub ⟨p₀, hp₀⟩ (⊥ : Submodule F V)
    have hbot : finrank F ↥((⊥ : Submodule F V) ⊓ affDiffSpan F (relSupportUnion (F := F) S)) = 0 := by
      rw [bot_inf_eq, finrank_bot]
    have himg : ((relSupportUnion (F := F) S).image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card =
        (relSupportUnion (F := F) S).card :=
      Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
    rw [hbot, Nat.sub_zero, himg] at h4
    omega
  have h1' : finrank F (affRel F S) = finrank F (affRelK F (relSupportUnion (F := F) S) (⊤ ⊓ affDiffSpan F (relSupportUnion (F := F) S))) := h1
  omega

/-- Helper: if `S` is nonempty and `W := affDiffSpan F (relSupportUnion S)` admits a finite weighted
family of subspaces `(U_j, μ_j)` (`μ_j ≥ 0`) with `∑ μ_j * finrank(U_j) ≤ B` and
`∀ K' ≤ W, finrank(affRelK F S_R K') ≤ ∑ μ_j * finrank(K' ⊓ U_j)`, then
`CBLInf F S ≤ finrank(affDiffSpan F S) + B`. -/
lemma cblInf_le_of_weights_on_W (S : Finset V) (hSne : S.Nonempty) (B : ℝ)
    (J : ℕ) (U : Fin J → Submodule F V) (μ : Fin J → ℝ)
    (hU_le : ∀ j, U j ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hμ_nn : ∀ j, 0 ≤ μ j)
    (hcost : ∑ j : Fin J, μ j * (finrank F (U j) : ℝ) ≤ B)
    (hcov : ∀ K' : Submodule F V, K' ≤ affDiffSpan F (relSupportUnion (F := F) S) →
      (finrank F (affRelK F (relSupportUnion (F := F) S) K') : ℝ) ≤
        ∑ j : Fin J, μ j * (finrank F ↥(K' ⊓ U j) : ℝ)) :
    CBLInf (F := F) S ≤ (finrank F (affDiffSpan F S) : ℝ) + B := by
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  let V₀ := affDiffSpan F S
  let cert : DualCertInf F S := {
    J := J + 1
    U := fun j => if hj : j.val < J then U ⟨j.val, hj⟩ else V₀
    lam := fun j => if hj : j.val < J then μ ⟨j.val, hj⟩ else 1
    hlam_nonneg := fun j => by split_ifs; exact hμ_nn _; exact zero_le_one
    hcover := fun K => by
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin J, (if hj : j.castSucc.val < J then μ ⟨j.castSucc.val, hj⟩ else 1) *
          (finrank F ↥(K ⊓ if hj : j.castSucc.val < J then U ⟨j.castSucc.val, hj⟩ else V₀) : ℝ) =
          μ j * (finrank F ↥(K ⊓ U j) : ℝ) := fun j => by
        have hlt : j.castSucc.val < J := j.isLt
        rw [dif_pos hlt, dif_pos hlt]; rfl
      have hlast : (if hj : (Fin.last J).val < J then μ ⟨(Fin.last J).val, hj⟩ else 1) *
          (finrank F ↥(K ⊓ if hj : (Fin.last J).val < J then U ⟨(Fin.last J).val, hj⟩ else V₀) : ℝ) =
          (finrank F ↥(K ⊓ V₀) : ℝ) := by
        have hnot : ¬ (Fin.last J).val < J := Nat.lt_irrefl J
        rw [dif_neg hnot, dif_neg hnot, one_mul]
      simp_rw [hcast, hlast]
      obtain ⟨h1_im, h1_id, _⟩ := lemma_rank_nullity_identity (F := F) S K
      have h2 := finrank_affRelK_eq_supportUnion S K
      have h3 := hcov (K ⊓ W) inf_le_right
      have h4 : ∑ j : Fin J, μ j * (finrank F ↥((K ⊓ W) ⊓ U j) : ℝ) =
          ∑ j : Fin J, μ j * (finrank F ↥(K ⊓ U j) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inf_assoc, inf_eq_right.mpr (hU_le j)]
      have hK_le : finrank F ↥(K ⊓ V₀) ≥ finrank F (LinearMap.range (phiK F S K)) := by
        have hsub : LinearMap.range (phiK F S K) ≤ K ⊓ V₀ := by
          rintro v ⟨c, rfl⟩
          refine ⟨h1_im ⟨c, rfl⟩, ?_⟩
          obtain ⟨p₀, hp₀⟩ := hSne
          have hsum0 : ∑ x : S, c.val x = 0 := balanced_sum_eq_zero (cosetMap S K) c
          have heq : ∑ x : S, c.val x • x.val = ∑ x : S, c.val x • (x.val - p₀) := by
            simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum0, zero_smul, sub_zero]
          change ∑ x : S, c.val x • x.val ∈ V₀
          rw [heq]
          exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
            (Submodule.subset_span ⟨x.val, x.property, p₀, hp₀, rfl⟩)
        exact Submodule.finrank_mono hsub
      have hcast' : (deltaInf S K : ℝ) =
          (finrank F (LinearMap.range (phiK F S K)) : ℝ) + (finrank F (affRelK F S K) : ℝ) := by
        exact_mod_cast h1_id
      have hK_r : (finrank F (LinearMap.range (phiK F S K)) : ℝ) ≤ (finrank F ↥(K ⊓ V₀) : ℝ) := by
        exact_mod_cast hK_le
      have h2_r : (finrank F (affRelK F S K) : ℝ) = (finrank F (affRelK F SR (K ⊓ W)) : ℝ) := by
        exact_mod_cast h2
      linarith
  }
  have hwd := cblInf_le_of_dual (F := F) cert
  refine le_trans hwd ?_
  dsimp only [DualCertInf.cost, cert]
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ j : Fin J, (if hj : j.castSucc.val < J then μ ⟨j.castSucc.val, hj⟩ else 1) *
      (finrank F ↥(if hj : j.castSucc.val < J then U ⟨j.castSucc.val, hj⟩ else V₀) : ℝ) =
      μ j * (finrank F (U j) : ℝ) := fun j => by
    have hlt : j.castSucc.val < J := j.isLt
    rw [dif_pos hlt, dif_pos hlt]; rfl
  have hlast : (if hj : (Fin.last J).val < J then μ ⟨(Fin.last J).val, hj⟩ else 1) *
      (finrank F ↥(if hj : (Fin.last J).val < J then U ⟨(Fin.last J).val, hj⟩ else V₀) : ℝ) =
      (finrank F V₀ : ℝ) := by
    have hnot : ¬ (Fin.last J).val < J := Nat.lt_irrefl J
    rw [dif_neg hnot, dif_neg hnot, one_mul]
  simp_rw [hcast, hlast]
  linarith

private lemma affRelK_extend_surjective_of_finrank_ge {F : Type} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {SP SR : Finset V} (hSP_sub : SP ⊆ SR)
    (hge : finrank F ↥(affRelK F SR ⊤) ≤ finrank F ↥(affRelK F SP ⊤)) :
    Function.Surjective (affRelK_extend hSP_sub (⊤ : Submodule F V)) := by
  haveI : FiniteDimensional F ↥(affRelK F SP ⊤) := instFiniteDimensionalAffRelK SP ⊤
  haveI : FiniteDimensional F ↥(affRelK F SR ⊤) := instFiniteDimensionalAffRelK SR ⊤
  have hle : finrank F ↥(affRelK F SP ⊤) ≤ finrank F ↥(affRelK F SR ⊤) :=
    finrank_affRelK_subset_le hSP_sub ⊤
  have hinj : Function.Injective (affRelK_extend hSP_sub (⊤ : Submodule F V)) := by
    intro a b h; apply Subtype.ext; apply Subtype.ext; funext x
    have hx := congrFun (congrArg (fun z => z.val.val) h) ⟨x.val, hSP_sub x.property⟩
    change (if hmem : x.val ∈ SP then a.val.val ⟨x.val, hmem⟩ else 0) =
      (if hmem : x.val ∈ SP then b.val.val ⟨x.val, hmem⟩ else 0) at hx
    simpa [x.property] using hx
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq (K := F) (V := ↥(affRelK F SR ⊤))
  rw [LinearMap.finrank_range_of_inj hinj]
  exact le_antisymm hle hge

private lemma finrank_sup_gt_of_ne {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {R1 R2 : Submodule K W}
    (hne : R1 ≠ R2) (h1 : finrank K R1 = 2) (h2 : finrank K R2 = 2) :
    2 < finrank K ↥(R1 ⊔ R2) := by
  have hlt : R1 < R1 ⊔ R2 := lt_of_le_of_ne le_sup_left fun h => by
    have hle21 : R2 ≤ R1 := h ▸ le_sup_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hle21 (h2.trans h1.symm)).symm
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-! ### Lemma 5 (`lem:bad-lines`): Distinct 1D Bad Lines Span a Bad Plane -/

set_option maxHeartbeats 600000 in
/-- **Lemma 5 (`lem:bad-lines`)**:
Let `S` have affine redundancy `r = 3`, `S_R = relSupportUnion S`, and `W = affDiffSpan F S_R`
with `d_W = finrank F W ≥ 3`. If `L₁ ≠ L₂` are 1D subspaces of `W` with
`finrank F (affRelK F S_R L₁) = 2` and `finrank F (affRelK F S_R L₂) = 2`, then
the images of `affRelK F S_R L₁` and `affRelK F S_R L₂` in `affRel F S_R` are distinct,
and hence `finrank F (affRelK F S_R (L₁ ⊔ L₂)) = 3`. -/
theorem lemma_bad_lines (S : Finset V)
    (hr : finrank F (affRel F S) = 3)
    (hdW : 3 ≤ finrank F (affDiffSpan F (relSupportUnion (F := F) S)))
    (L₁ L₂ : Submodule F V)
    (hL₁_le : L₁ ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hL₂_le : L₂ ≤ affDiffSpan F (relSupportUnion (F := F) S))
    (hL₁_dim : finrank F L₁ = 1) (hL₂_dim : finrank F L₂ = 1) (hL_ne : L₁ ≠ L₂)
    (hR₁ : finrank F (affRelK F (relSupportUnion (F := F) S) L₁) = 2)
    (hR₂ : finrank F (affRelK F (relSupportUnion (F := F) S) L₂) = 2) :
    LinearMap.range (affRelK_mono_map (relSupportUnion (F := F) S) (K₁ := L₁) (K₂ := ⊤) le_top) ≠
      LinearMap.range (affRelK_mono_map (relSupportUnion (F := F) S) (K₁ := L₂) (K₂ := ⊤) le_top) ∧
    finrank F (affRelK F (relSupportUnion (F := F) S) (L₁ ⊔ L₂)) = 3 := by
  classical
  let SR := relSupportUnion (F := F) S
  let W := affDiffSpan F SR
  haveI : FiniteDimensional F ↥(affRel F SR) := instFiniteDimensionalAffRelK SR ⊤
  haveI : FiniteDimensional F ↥(affRelK F SR L₁) := instFiniteDimensionalAffRelK SR L₁
  haveI : FiniteDimensional F ↥(affRelK F SR L₂) := instFiniteDimensionalAffRelK SR L₂
  haveI : FiniteDimensional F ↥(affRelK F SR (L₁ ⊔ L₂)) := instFiniteDimensionalAffRelK SR (L₁ ⊔ L₂)
  have hL_disj : L₁ ⊓ L₂ = ⊥ := by
    by_contra hne
    have hpos : 1 ≤ finrank F ↥(L₁ ⊓ L₂) := by
      have : 0 < finrank F ↥(L₁ ⊓ L₂) := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      omega
    have hle1 := Submodule.finrank_mono (inf_le_left : L₁ ⊓ L₂ ≤ L₁)
    have hle2 := Submodule.finrank_mono (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
    have heq1 : L₁ ⊓ L₂ = L₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    have heq2 : L₁ ⊓ L₂ = L₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    exact hL_ne (heq1.symm.trans heq2)
  have hSR_ne : SR.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hW0 : finrank F W = 0 := by
      have : W = ⊥ := by dsimp only [W]; rw [h]; simp [affDiffSpan]
      rw [this, finrank_bot]
    have hdW' : 3 ≤ finrank F W := hdW
    omega
  have hR_SR : finrank F (affRel F SR) = 3 := by
    have h1 : finrank F (affDiffSpan F SR) + finrank F (affRel F S) = SR.card - 1 :=
      affDim_supportUnion_add_redundancy S hSR_ne
    have h2 := finrank_affRel_eq_redundancy (F := F) hSR_ne
    unfold affRedundancy affDim at h2
    omega
  -- First prove the two ranges in affRel F SR are distinct!
  let ι₁ := affRelK_mono_map (F := F) SR (K₁ := L₁) (K₂ := ⊤) le_top
  let ι₂ := affRelK_mono_map (F := F) SR (K₁ := L₂) (K₂ := ⊤) le_top
  have hι₁_inj : Function.Injective ι₁ := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  have hι₂_inj : Function.Injective ι₂ := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  have hdim_P1 : finrank F (LinearMap.range ι₁) = 2 := by
    rw [LinearMap.finrank_range_of_inj hι₁_inj]; exact hR₁
  have hdim_P2 : finrank F (LinearMap.range ι₂) = 2 := by
    rw [LinearMap.finrank_range_of_inj hι₂_inj]; exact hR₂
  have hne_range : LinearMap.range ι₁ ≠ LinearMap.range ι₂ := by
    intro hP_eq
    let Psub := LinearMap.range ι₁
    let SP : Finset V := SR.filter fun p => ∃ c : affRel F SR, c ∈ Psub ∧ p ∈ relSupport c
    have hSP_sub : SP ⊆ SR := Finset.filter_subset _ _
    -- Every L₁-coset and every L₂-coset meeting SP has size ≥ 2!
    have hfib_ge2 : ∀ (K : Submodule F V), LinearMap.range (affRelK_mono_map (F := F) SR (K₁ := K) (K₂ := ⊤) le_top) = Psub →
        ∀ p ∈ SP, 2 ≤ (SP.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p).card := by
      intro K hK_eq p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨c, hcP, hpc⟩
      have hcK_ex : c ∈ LinearMap.range (affRelK_mono_map (F := F) SR (K₁ := K) (K₂ := ⊤) le_top) := by
        rw [hK_eq]; exact hcP
      rcases hcK_ex with ⟨cK, rfl⟩
      -- Every q ∈ SR in the K-coset of p that has cK(q) ≠ 0 is in SP, and cK is balanced on that coset!
      have hsub_fib : (SR.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p ∧
          q ∈ relSupport (affRelK_mono_map SR le_top cK)) ⊆
          (SP.filter fun q => Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqSR, hqK, hqsup⟩
        have hmemP : affRelK_mono_map SR le_top cK ∈ Psub := by rw [← hK_eq]; exact ⟨cK, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqSR, ⟨affRelK_mono_map SR le_top cK, hmemP, hqsup⟩⟩, hqK⟩
      rcases (mem_relSupport_iff (affRelK_mono_map SR le_top cK) p).mp hpc with ⟨hpSR, hcp⟩
      have hbal := balanced_coset_sum_zero cK.val (Submodule.Quotient.mk (p := K) p)
      have hex_other : ∃ q ∈ SR, q ≠ p ∧ Submodule.Quotient.mk (p := K) q = Submodule.Quotient.mk (p := K) p ∧
          q ∈ relSupport (affRelK_mono_map SR le_top cK) := by
        by_contra hall; push Not at hall
        have hsum : ∑ x : SR with Submodule.Quotient.mk (p := K) x.val = Submodule.Quotient.mk (p := K) p,
            cK.val.val x = cK.val.val ⟨p, hpSR⟩ := by
          rw [Finset.sum_eq_single ⟨p, hpSR⟩]
          · intro x hx hne
            by_contra hnz
            exact hall x.val x.property (fun h => hne (Subtype.ext h)) (Finset.mem_filter.mp hx).2
              ((mem_relSupport_iff (affRelK_mono_map SR le_top cK) x.val).mpr ⟨x.property, hnz⟩)
          · intro hnot; simp at hnot
        exact hcp (hsum.symm.trans hbal)
      rcases hex_other with ⟨q, hqSR, hqp, hqK, hqsup⟩
      have hpair : ({p, q} : Finset V) ⊆ SP.filter fun r =>
          Submodule.Quotient.mk (p := K) r = Submodule.Quotient.mk (p := K) p := by
        intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hsub_fib (Finset.mem_filter.mpr ⟨hpSR, rfl, hpc⟩)
        · have hrq : r = q := Finset.mem_singleton.mp hr'
          subst hrq; exact hsub_fib (Finset.mem_filter.mpr ⟨hqSR, hqK, hqsup⟩)
      have hcard2 : ({p, q} : Finset V).card = 2 := Finset.card_pair hqp.symm
      exact le_trans (le_of_eq hcard2.symm) (Finset.card_le_card hpair)
    have hfib1 := hfib_ge2 L₁ rfl
    have hfib2 := hfib_ge2 L₂ hP_eq.symm
    haveI : FiniteDimensional F ↥(affRel F SP) := instFiniteDimensionalAffRelK SP ⊤
    haveI : FiniteDimensional F ↥(affRelK F SP L₁) := instFiniteDimensionalAffRelK SP L₁
    haveI : FiniteDimensional F ↥(affRelK F SP L₂) := instFiniteDimensionalAffRelK SP L₂
    -- Also affRelK F SP L₁ has finrank ≥ 2 (every c ∈ Psub restricts to SP!)
    have hR_SP_L1 : 2 ≤ finrank F (affRelK F SP L₁) := by
      -- Map cK ∈ affRelK F SR L₁ to affRelK F SP L₁ by restriction (injective!)
      let res : affRelK F SR L₁ →ₗ[F] affRelK F SP L₁ :=
        { toFun := fun cK =>
            ⟨⟨fun x => cK.val.val ⟨x.val, hSP_sub x.property⟩, mem_balanced_cosetMap fun y => by
              have hbal := balanced_coset_sum_zero cK.val y
              rw [← hbal]
              have hfilt : ∑ x : SR with Submodule.Quotient.mk (p := L₁) x.val = y, cK.val.val x =
                  ∑ x : SR with Submodule.Quotient.mk (p := L₁) x.val = y ∧ x.val ∈ SP, cK.val.val x := by
                symm; apply Finset.sum_subset (fun x hx => by
                  rcases Finset.mem_filter.mp hx with ⟨_, h1, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                intro x hx hnot; by_contra hnz
                have hxSP : x.val ∈ SP := Finset.mem_filter.mpr ⟨x.property,
                  ⟨affRelK_mono_map SR le_top cK, ⟨cK, rfl⟩, (mem_relSupport_iff (affRelK_mono_map SR le_top cK) x.val).mpr ⟨x.property, hnz⟩⟩⟩
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxSP⟩)
              rw [hfilt]
              refine Finset.sum_bij (fun x _ => ⟨x.val, hSP_sub x.property⟩) ?_ ?_ ?_ ?_
              · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, x.property⟩
              · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
                exact ⟨⟨x.val, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
              · intro _ _; rfl⟩,
             by
              change ∑ x : SP, cK.val.val ⟨x.val, hSP_sub x.property⟩ • x.val = 0
              rw [← (affRelK_sum_zero cK).2]
              have hfilt : ∑ x : SR, cK.val.val x • x.val = ∑ x : SR with x.val ∈ SP, cK.val.val x • x.val := by
                symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                intro x _ hnot
                have hcz : cK.val.val x = 0 := by
                  by_contra hnz
                  have hxSP : x.val ∈ SP := Finset.mem_filter.mpr ⟨x.property,
                    ⟨affRelK_mono_map SR le_top cK, ⟨cK, rfl⟩, (mem_relSupport_iff (affRelK_mono_map SR le_top cK) x.val).mpr ⟨x.property, hnz⟩⟩⟩
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxSP⟩)
                simp [hcz]
              rw [hfilt]
              refine Finset.sum_bij (fun x _ => ⟨x.val, hSP_sub x.property⟩) ?_ ?_ ?_ ?_
              · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
              · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
              · intro x hx; exact ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hres_inj : Function.Injective res := by
        intro c₁ c₂ h
        apply Subtype.ext; apply Subtype.ext; funext x
        by_cases hx : x.val ∈ SP
        · exact congrFun (congrArg (fun z => z.val.val) h) ⟨x.val, hx⟩
        · have h1 : c₁.val.val x = 0 := by
            by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨x.property, ⟨affRelK_mono_map SR le_top c₁, ⟨c₁, rfl⟩, (mem_relSupport_iff _ _).mpr ⟨x.property, hnz⟩⟩⟩)
          have h2 : c₂.val.val x = 0 := by
            by_contra hnz; exact hx (Finset.mem_filter.mpr ⟨x.property, ⟨affRelK_mono_map SR le_top c₂, ⟨c₂, rfl⟩, (mem_relSupport_iff _ _).mpr ⟨x.property, hnz⟩⟩⟩)
          rw [h1, h2]
      calc 2 = finrank F (affRelK F SR L₁) := hR₁.symm
        _ = finrank F (LinearMap.range res) := (LinearMap.finrank_range_of_inj hres_inj).symm
        _ ≤ finrank F (affRelK F SP L₁) := Submodule.finrank_le _
    have hR_SP_le2 : finrank F (affRelK F SP L₁) ≤ 2 := by
      have h1 := finrank_affRelK_subset_le (F := F) hSP_sub L₁
      have h2 : finrank F (affRelK F SR L₁) = 2 := hR₁
      omega
    have hR_SP_eq2 : finrank F (affRelK F SP L₁) = 2 := by omega
    have hR_SP_L2_eq2 : finrank F (affRelK F SP L₂) = 2 := by
      have hle : finrank F (affRelK F SP L₂) ≤ 2 := by
        have h1 := finrank_affRelK_subset_le (F := F) hSP_sub L₂
        have h2 : finrank F (affRelK F SR L₂) = 2 := hR₂
        omega
      have hge : 2 ≤ finrank F (affRelK F SP L₂) := by
        let res2 : affRelK F SR L₂ →ₗ[F] affRelK F SP L₂ :=
          { toFun := fun cK =>
              ⟨⟨fun x => cK.val.val ⟨x.val, hSP_sub x.property⟩, mem_balanced_cosetMap fun y => by
                have hbal := balanced_coset_sum_zero cK.val y; rw [← hbal]
                have hfilt : ∑ x : SR with Submodule.Quotient.mk (p := L₂) x.val = y, cK.val.val x =
                    ∑ x : SR with Submodule.Quotient.mk (p := L₂) x.val = y ∧ x.val ∈ SP, cK.val.val x := by
                  symm; apply Finset.sum_subset (fun x hx => by
                    rcases Finset.mem_filter.mp hx with ⟨_, h1, _⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                  intro x hx hnot; by_contra hnz
                  have hmemP : affRelK_mono_map SR le_top cK ∈ Psub := by dsimp only [Psub]; rw [hP_eq]; exact ⟨cK, rfl⟩
                  have hxSP : x.val ∈ SP := Finset.mem_filter.mpr ⟨x.property,
                    ⟨affRelK_mono_map SR le_top cK, hmemP, (mem_relSupport_iff (affRelK_mono_map SR le_top cK) x.val).mpr ⟨x.property, hnz⟩⟩⟩
                  exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxSP⟩)
                rw [hfilt]
                refine Finset.sum_bij (fun x _ => ⟨x.val, hSP_sub x.property⟩) ?_ ?_ ?_ ?_
                · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, x.property⟩
                · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro x hx; rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
                  exact ⟨⟨x.val, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
                · intro _ _; rfl⟩,
               by
                change ∑ x : SP, cK.val.val ⟨x.val, hSP_sub x.property⟩ • x.val = 0
                rw [← (affRelK_sum_zero cK).2]
                have hfilt : ∑ x : SR, cK.val.val x • x.val = ∑ x : SR with x.val ∈ SP, cK.val.val x • x.val := by
                  symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                  intro x _ hnot
                  have hcz : cK.val.val x = 0 := by
                    by_contra hnz
                    have hmemP : affRelK_mono_map SR le_top cK ∈ Psub := by dsimp only [Psub]; rw [hP_eq]; exact ⟨cK, rfl⟩
                    have hxSP : x.val ∈ SP := Finset.mem_filter.mpr ⟨x.property,
                      ⟨affRelK_mono_map SR le_top cK, hmemP, (mem_relSupport_iff (affRelK_mono_map SR le_top cK) x.val).mpr ⟨x.property, hnz⟩⟩⟩
                    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxSP⟩)
                  simp [hcz]
                rw [hfilt]
                refine Finset.sum_bij (fun x _ => ⟨x.val, hSP_sub x.property⟩) ?_ ?_ ?_ ?_
                · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
                · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
                · intro x hx; exact ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
                · intro _ _; rfl⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hres2_inj : Function.Injective res2 := by
          intro c₁ c₂ h; apply Subtype.ext; apply Subtype.ext; funext x
          by_cases hx : x.val ∈ SP
          · exact congrFun (congrArg (fun z => z.val.val) h) ⟨x.val, hx⟩
          · have h1 : c₁.val.val x = 0 := by
              by_contra hnz
              have hmemP : affRelK_mono_map SR le_top c₁ ∈ Psub := by dsimp only [Psub]; rw [hP_eq]; exact ⟨c₁, rfl⟩
              exact hx (Finset.mem_filter.mpr ⟨x.property, ⟨affRelK_mono_map SR le_top c₁, hmemP, (mem_relSupport_iff _ _).mpr ⟨x.property, hnz⟩⟩⟩)
            have h2 : c₂.val.val x = 0 := by
              by_contra hnz
              have hmemP : affRelK_mono_map SR le_top c₂ ∈ Psub := by dsimp only [Psub]; rw [hP_eq]; exact ⟨c₂, rfl⟩
              exact hx (Finset.mem_filter.mpr ⟨x.property, ⟨affRelK_mono_map SR le_top c₂, hmemP, (mem_relSupport_iff _ _).mpr ⟨x.property, hnz⟩⟩⟩)
            rw [h1, h2]
        calc 2 = finrank F (affRelK F SR L₂) := hR₂.symm
          _ = finrank F (LinearMap.range res2) := (LinearMap.finrank_range_of_inj hres2_inj).symm
          _ ≤ finrank F (affRelK F SP L₂) := Submodule.finrank_le _
      omega
    obtain ⟨hrn1_im, hrn1_id, hrn1_le⟩ := lemma_rank_nullity_identity (F := F) SP L₁
    obtain ⟨hrn2_im, hrn2_id, hrn2_le⟩ := lemma_rank_nullity_identity (F := F) SP L₂
    have hdelta1_le : deltaInf SP L₁ ≤ 3 := by omega
    have hdelta2_le : deltaInf SP L₂ ≤ 3 := by omega
    have hhalf1 := image_mkQ_card_le_half hfib1
    have hhalf2 := image_mkQ_card_le_half hfib2
    have himg1_le : (SP.image (Submodule.Quotient.mk (p := L₁))).card ≤ SP.card := Finset.card_image_le
    have himg2_le : (SP.image (Submodule.Quotient.mk (p := L₂))).card ≤ SP.card := Finset.card_image_le
    have hSP_le6 : SP.card ≤ 6 := by
      have h1 : deltaInf SP L₁ = SP.card - (SP.image (Submodule.Quotient.mk (p := L₁))).card := rfl
      omega
    have hSP_ge4 : 4 ≤ SP.card := by
      have hSP_pos : 0 < SP.card := by
        by_contra h0; have hE : SP = ∅ := Finset.card_eq_zero.mp (by omega)
        have : finrank F (affRelK F SP L₁) = 0 := by
          haveI : Subsingleton (affRelK F SP L₁) := ⟨fun a b => Subtype.ext (Subtype.ext (funext fun x => by
            exfalso; have hx : x.val ∈ (∅ : Finset V) := hE ▸ x.property; exact Finset.notMem_empty _ hx))⟩
          exact finrank_zero_of_subsingleton
        omega
      have himg1_pos : 1 ≤ (SP.image (Submodule.Quotient.mk (p := L₁))).card :=
        Finset.card_pos.mpr (let ⟨p, hp⟩ := Finset.card_pos.mp hSP_pos; ⟨_, Finset.mem_image_of_mem _ hp⟩)
      have hcard_mul := card_le_mul_image_mkQ_of_disjoint (S := SP) hL_disj
      -- If |SP| ≤ 3, then 2 * |SP mod L₁| ≤ 3 ⟹ |SP mod L₁| ≤ 1, same for L₂, so |SP| ≤ 1*1 = 1 < 2!
      by_contra hlt; push Not at hlt
      have : (SP.image (Submodule.Quotient.mk (p := L₁))).card ≤ 1 := by omega
      have : (SP.image (Submodule.Quotient.mk (p := L₂))).card ≤ 1 := by omega
      have : SP.card ≤ 1 := by nlinarith
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hSP_pos
      have := hfib1 p hp
      have : (SP.filter fun q => Submodule.Quotient.mk (p := L₁) q = Submodule.Quotient.mk (p := L₁) p).card ≤ SP.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      omega
    -- Three cases: |SP| = 4, 5, 6!
    have hcard_mul := card_le_mul_image_mkQ_of_disjoint (S := SP) hL_disj
    have hcases : SP.card = 4 ∨ SP.card = 5 ∨ SP.card = 6 := by omega
    rcases hcases with h4 | h5 | h6
    · -- |SP| = 4: deltaInf SP L₁ ≥ 2 (from hR_SP_eq2), and |SP mod L₁| ≤ 2; if |SP mod L₁| = 1 then
      -- all 4 points lie on one L₁-line, so |SP| ≤ 1 * |SP mod L₂| ≤ 2, contradiction!
      -- Wait: if |SP mod L₁| = 2, then deltaInf SP L₁ = 2, forcing range = 0, impossible since L₁-fibers have size ≥ 2!
      -- Even simpler: if |SP| = 4 and |SP mod L₁| = 2, then 2 + finrank(range) = 2 → range = 0 →
      -- every balanced vector on L₁-cosets has ∑ c_x x = 0, so every two points in the same L₁-coset are EQUAL!
      have hrange1_pos : 1 ≤ finrank F (LinearMap.range (phiK F SP L₁)) := by
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < SP.card)
        have hf2 := hfib1 p hp
        obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < (SP.filter fun r =>
          Submodule.Quotient.mk (p := L₁) r = Submodule.Quotient.mk (p := L₁) p).card) p
        rcases Finset.mem_filter.mp hq with ⟨hqSP, hqK⟩
        let d_fn : SP → F := fun x => if x.val = q then 1 else if x.val = p then -1 else 0
        have hd_bal : d_fn ∈ Balanced F (cosetMap SP L₁) := mem_balanced_cosetMap fun y => by
          have hsub : (Finset.univ.filter fun x : SP => Submodule.Quotient.mk (p := L₁) x.val = y) ⊇
              ({⟨q, hqSP⟩, ⟨p, hp⟩} : Finset SP) ∨
              (⟨q, hqSP⟩ ∉ Finset.univ.filter (fun x : SP => Submodule.Quotient.mk (p := L₁) x.val = y) ∧
               ⟨p, hp⟩ ∉ Finset.univ.filter (fun x : SP => Submodule.Quotient.mk (p := L₁) x.val = y)) := by
            by_cases hy : Submodule.Quotient.mk (p := L₁) p = y
            · left; intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqK.trans hy⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
            · right; exact ⟨fun h => hy (hqK.symm.trans (Finset.mem_filter.mp h).2),
                fun h => hy (Finset.mem_filter.mp h).2⟩
          rcases hsub with hsup | ⟨hnq, hnp⟩
          · rw [← Finset.sum_subset hsup (fun x _ hxnot => by
              have hne1 : x.val ≠ q := fun h => hxnot (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
              have hne2 : x.val ≠ p := fun h => hxnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))
              simp [d_fn, hne1, hne2])]
            rw [Finset.sum_pair (fun h => hqp (congrArg Subtype.val h))]
            simp [d_fn, Ne.symm hqp]
          · refine Finset.sum_eq_zero fun x hx => ?_
            have hne1 : x.val ≠ q := fun h => hnq (by have : (⟨q, hqSP⟩ : SP) = x := Subtype.ext h.symm; rwa [this])
            have hne2 : x.val ≠ p := fun h => hnp (by have : (⟨p, hp⟩ : SP) = x := Subtype.ext h.symm; rwa [this])
            simp [d_fn, hne1, hne2]
        have hev : phiK F SP L₁ ⟨d_fn, hd_bal⟩ = q - p := by
          change ∑ x : SP, d_fn x • x.val = q - p
          rw [← Finset.sum_subset (Finset.subset_univ ({⟨q, hqSP⟩, ⟨p, hp⟩} : Finset SP)) (fun x _ hxnot => by
            have hne1 : x.val ≠ q := fun h => hxnot (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
            have hne2 : x.val ≠ p := fun h => hxnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))
            simp [d_fn, hne1, hne2])]
          rw [Finset.sum_pair (fun h => hqp (congrArg Subtype.val h))]
          simp [d_fn, Ne.symm hqp, sub_eq_add_neg]
        have hne0 : phiK F SP L₁ ⟨d_fn, hd_bal⟩ ≠ 0 := fun h =>
          hqp (sub_eq_zero.mp (by rw [← hev, h]))
        have hpos : 0 < finrank F (LinearMap.range (phiK F SP L₁)) :=
          Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (by
            rw [ne_eq, Submodule.eq_bot_iff]; push Not
            exact ⟨phiK F SP L₁ ⟨d_fn, hd_bal⟩, ⟨⟨d_fn, hd_bal⟩, rfl⟩, hne0⟩))
        omega
      have h1 : deltaInf SP L₁ = SP.card - (SP.image (Submodule.Quotient.mk (p := L₁))).card := rfl
      have h2 : (SP.image (Submodule.Quotient.mk (p := L₁))).card = 1 := by omega
      have h3 : (SP.image (Submodule.Quotient.mk (p := L₂))).card ≤ 2 := by omega
      nlinarith
    · -- |SP| = 5: |SP mod L₁| ≤ 2 and |SP mod L₂| ≤ 2, so |SP| ≤ 2 * 2 = 4 < 5!
      have : (SP.image (Submodule.Quotient.mk (p := L₁))).card ≤ 2 := by omega
      have : (SP.image (Submodule.Quotient.mk (p := L₂))).card ≤ 2 := by omega
      nlinarith
    · -- |SP| = 6: |SP mod L₁| = 3 and |SP mod L₂| = 3, with all cosets of size exactly 2!
      have himg1_eq3 : (SP.image (Submodule.Quotient.mk (p := L₁))).card = 3 := by
        have h1 : deltaInf SP L₁ = SP.card - (SP.image (Submodule.Quotient.mk (p := L₁))).card := rfl
        omega
      have himg2_eq3 : (SP.image (Submodule.Quotient.mk (p := L₂))).card = 3 := by
        have h1 : deltaInf SP L₂ = SP.card - (SP.image (Submodule.Quotient.mk (p := L₂))).card := rfl
        omega
      -- Every point p ∈ SP belongs to an (L₁ ⊔ L₂)-coset of size ≥ 4!
      have hplane_ge4 : ∀ p ∈ SP, 4 ≤ (SP.filter fun r =>
          Submodule.Quotient.mk (p := L₁ ⊔ L₂) r = Submodule.Quotient.mk (p := L₁ ⊔ L₂) p).card := by
        intro p hp
        obtain ⟨q₁, hq₁, hq₁_ne⟩ := Finset.exists_mem_ne (by have := hfib1 p hp; omega : 1 < (SP.filter fun q => Submodule.Quotient.mk (p := L₁) q = Submodule.Quotient.mk (p := L₁) p).card) p
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁SP, hq₁L1⟩
        obtain ⟨q₂, hq₂, hq₂_ne⟩ := Finset.exists_mem_ne (by have := hfib2 p hp; omega : 1 < (SP.filter fun q => Submodule.Quotient.mk (p := L₂) q = Submodule.Quotient.mk (p := L₂) p).card) p
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂SP, hq₂L2⟩
        obtain ⟨q₃, hq₃, hq₃_ne⟩ := Finset.exists_mem_ne (by have := hfib2 q₁ hq₁SP; omega : 1 < (SP.filter fun q => Submodule.Quotient.mk (p := L₂) q = Submodule.Quotient.mk (p := L₂) q₁).card) q₁
        rcases Finset.mem_filter.mp hq₃ with ⟨hq₃SP, hq₃L2⟩
        -- Show {p, q₁, q₂, q₃} are 4 distinct points in the (L₁ ⊔ L₂)-coset of p!
        have hq₂_ne_q₁ : q₂ ≠ q₁ := fun h => by
          subst h
          have h1 := (Submodule.Quotient.eq L₁).mp hq₁L1
          have h2 := (Submodule.Quotient.eq L₂).mp hq₂L2
          have hmem : q₂ - p ∈ L₁ ⊓ L₂ := ⟨h1, h2⟩
          rw [hL_disj, Submodule.mem_bot] at hmem
          exact hq₁_ne (sub_eq_zero.mp hmem)
        have hq₃_ne_p : q₃ ≠ p := fun h => by
          subst h
          have h1 := (Submodule.Quotient.eq L₁).mp hq₁L1
          have h2 := (Submodule.Quotient.eq L₂).mp hq₃L2
          have hmem : q₁ - q₃ ∈ L₁ ⊓ L₂ := ⟨h1, neg_mem_iff.mp (by simpa [neg_sub] using h2)⟩
          rw [hL_disj, Submodule.mem_bot] at hmem
          exact hq₁_ne (sub_eq_zero.mp hmem)
        have hq₃_ne_q₂ : q₃ ≠ q₂ := fun h => by
          subst h
          have h1 := (Submodule.Quotient.eq L₁).mp hq₁L1
          have h2 : q₁ - p ∈ L₂ := by
            have ha := (Submodule.Quotient.eq L₂).mp hq₃L2
            have hb := (Submodule.Quotient.eq L₂).mp hq₂L2
            have : q₁ - p = (q₃ - p) - (q₃ - q₁) := by abel
            rw [this]; exact L₂.sub_mem hb ha
          have hmem : q₁ - p ∈ L₁ ⊓ L₂ := ⟨h1, h2⟩
          rw [hL_disj, Submodule.mem_bot] at hmem
          exact hq₁_ne (sub_eq_zero.mp hmem)
        have hmem_cos : ∀ r ∈ ({p, q₁, q₂, q₃} : Finset V),
            r ∈ SP.filter fun s => Submodule.Quotient.mk (p := L₁ ⊔ L₂) s = Submodule.Quotient.mk (p := L₁ ⊔ L₂) p := by
          intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr1
          · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
          · rcases Finset.mem_insert.mp hr1 with rfl | hr2
            · exact Finset.mem_filter.mpr ⟨hq₁SP, (Submodule.Quotient.eq _).mpr
                (Submodule.mem_sup_left ((Submodule.Quotient.eq L₁).mp hq₁L1))⟩
            · rcases Finset.mem_insert.mp hr2 with rfl | hr3
              · exact Finset.mem_filter.mpr ⟨hq₂SP, (Submodule.Quotient.eq _).mpr
                  (Submodule.mem_sup_right ((Submodule.Quotient.eq L₂).mp hq₂L2))⟩
              · rw [Finset.mem_singleton.mp hr3]
                have hdiff : q₃ - p = (q₃ - q₁) + (q₁ - p) := by abel
                exact Finset.mem_filter.mpr ⟨hq₃SP, (Submodule.Quotient.eq _).mpr (by
                  rw [hdiff]; exact Submodule.add_mem _ (Submodule.mem_sup_right ((Submodule.Quotient.eq L₂).mp hq₃L2))
                    (Submodule.mem_sup_left ((Submodule.Quotient.eq L₁).mp hq₁L1)))⟩
        have hcard4 : ({p, q₁, q₂, q₃} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp [hq₃_ne.symm, hq₃_ne_q₂.symm]
          · simp [hq₂_ne_q₁.symm, hq₃_ne.symm]
          · simp [hq₁_ne.symm, hq₂_ne.symm, hq₃_ne_p.symm]
        exact le_trans (le_of_eq hcard4.symm) (Finset.card_le_card hmem_cos)
      -- Since |SP| = 6 < 4 + 4, SP has ONLY ONE (L₁ ⊔ L₂)-coset!
      have himg12_eq1 : (SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂))).card = 1 := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := SP)
          (t := SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂)))
          (f := Submodule.Quotient.mk (p := L₁ ⊔ L₂))
          (fun x hx => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        have hge4 : 4 * (SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂))).card ≤ SP.card := by
          rw [hfib]
          calc 4 * (SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂))).card
              = ∑ _y ∈ SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂)), 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩; exact hplane_ge4 p hp
        have hpos : 1 ≤ (SP.image (Submodule.Quotient.mk (p := L₁ ⊔ L₂))).card :=
          Finset.card_pos.mpr (let ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < SP.card); ⟨_, Finset.mem_image_of_mem _ hp⟩)
        omega
      -- Therefore affDiffSpan F SP ≤ L₁ ⊔ L₂ (finrank ≤ 2), forcing finrank(affRel F SP) ≥ 6 - 1 - 2 = 3!
      have hSP_dim_le2 : finrank F (affDiffSpan F SP) ≤ 2 := by
        have hle : affDiffSpan F SP ≤ L₁ ⊔ L₂ := by
          rw [affDiffSpan, Submodule.span_le]
          rintro _ ⟨p, hp, q, hq, rfl⟩
          have heq : Submodule.Quotient.mk (p := L₁ ⊔ L₂) p = Submodule.Quotient.mk (p := L₁ ⊔ L₂) q :=
            Finset.card_le_one.mp (le_of_eq himg12_eq1)
              _ (Finset.mem_image_of_mem (Submodule.Quotient.mk (p := L₁ ⊔ L₂)) hp)
              _ (Finset.mem_image_of_mem (Submodule.Quotient.mk (p := L₁ ⊔ L₂)) hq)
          exact (Submodule.Quotient.eq _).mp heq
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
        have h1 := Submodule.finrank_mono hle
        omega
      have hSP_ne : SP.Nonempty := Finset.card_pos.mp (by omega)
      have hR_SP_ge3 : 3 ≤ finrank F (affRel F SP) := by
        have h1 := finrank_affRel_eq_redundancy (F := F) hSP_ne
        unfold affRedundancy affDim at h1
        omega
      have hSR_sub_SP : SR ⊆ SP := by
        have hle := finrank_affRelK_subset_le (F := F) hSP_sub (⊤ : Submodule F V)
        have hsurj : Function.Surjective (affRelK_extend hSP_sub (⊤ : Submodule F V)) :=
          affRelK_extend_surjective_of_finrank_ge hSP_sub (by
            have h1 : 3 ≤ finrank F ↥(affRelK F SP ⊤) := hR_SP_ge3
            have h2 : finrank F ↥(affRelK F SR ⊤) = 3 := hR_SR
            omega)
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨c, hpc⟩
        by_contra hpSP
        let cSR_fn : SR → F := fun x => c.val.val ⟨x.val, relSupportUnion_subset S x.property⟩
        have hsum0 : ∑ x : SR, cSR_fn x = 0 := by
          rw [← (affRelK_sum_zero c).1]
          have hfilt : ∑ x : S, c.val.val x = ∑ x : S with x.val ∈ SR, c.val.val x := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hnot; by_contra hnz
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, relSupport_subset_relSupportUnion c ((mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩)⟩)
          rw [hfilt]; symm
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro y _; exact ⟨⟨y.val, relSupportUnion_subset S y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
          · intro _ _; rfl
        have hvec0 : ∑ x : SR, cSR_fn x • x.val = 0 := by
          rw [← (affRelK_sum_zero c).2]
          have hfilt : ∑ x : S, c.val.val x • x.val = ∑ x : S with x.val ∈ SR, c.val.val x • x.val := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro x _ hnot
            have hcz : c.val.val x = 0 := by
              by_contra hnz
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, relSupport_subset_relSupportUnion c ((mem_relSupport_iff c x.val).mpr ⟨x.property, hnz⟩)⟩)
            simp [hcz]
          rw [hfilt]; symm
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
          · intro y _; exact ⟨⟨y.val, relSupportUnion_subset S y.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩, rfl⟩
          · intro _ _; rfl
        let cSR : affRel F SR := ⟨⟨cSR_fn, mem_balanced_top (F := F) SR cSR_fn hsum0⟩, hvec0⟩
        obtain ⟨cSP, hcSP⟩ := hsurj cSR
        have hcp_ne : cSR.val.val ⟨p, hp⟩ ≠ 0 := ((mem_relSupport_iff c p).mp hpc).2
        have hev := congrFun (congrArg (fun z => z.val.val) hcSP) ⟨p, hp⟩
        change (if hmem : p ∈ SP then cSP.val.val ⟨p, hmem⟩ else 0) = cSR.val.val ⟨p, hp⟩ at hev
        rw [dif_neg hpSP] at hev
        exact hcp_ne hev.symm
      have hSP_eq_SR : SP = SR := Finset.Subset.antisymm hSP_sub hSR_sub_SP
      rw [hSP_eq_SR] at hSP_dim_le2
      have hdW' : 3 ≤ finrank F (affDiffSpan F SR) := hdW
      omega
  -- Now deduce finrank(affRelK F SR (L₁ ⊔ L₂)) = 3!
  refine ⟨hne_range, ?_⟩
  let ι₁₂ := affRelK_mono_map (F := F) SR (K₁ := L₁ ⊔ L₂) (K₂ := ⊤) le_top
  have hι₁₂_inj : Function.Injective ι₁₂ := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  let R1 : Submodule F (affRel F SR) := LinearMap.range ι₁
  let R2 : Submodule F (affRel F SR) := LinearMap.range ι₂
  let R12 : Submodule F (affRel F SR) := LinearMap.range ι₁₂
  have hle1 : R1 ≤ R12 := by
    rintro _ ⟨c, rfl⟩; exact ⟨affRelK_mono_map SR le_sup_left c, rfl⟩
  have hle2 : R2 ≤ R12 := by
    rintro _ ⟨c, rfl⟩; exact ⟨affRelK_mono_map SR le_sup_right c, rfl⟩
  have hsup_le : R1 ⊔ R2 ≤ R12 := sup_le hle1 hle2
  have hR1_dim : finrank F R1 = 2 := hdim_P1
  have hR2_dim : finrank F R2 = 2 := hdim_P2
  have hsup_gt2 : 2 < finrank F ↥(R1 ⊔ R2) :=
    finrank_sup_gt_of_ne (K := F) (W := ↥(affRel F SR)) hne_range hR1_dim hR2_dim
  have hle3 : finrank F R12 ≤ 3 :=
    le_trans (Submodule.finrank_le _) (le_of_eq hR_SR)
  have hge3 : 3 ≤ finrank F R12 :=
    lt_of_lt_of_le hsup_gt2 (Submodule.finrank_mono hsup_le)
  have hR12_eq : finrank F R12 = finrank F (affRelK F SR (L₁ ⊔ L₂)) :=
    LinearMap.finrank_range_of_inj hι₁₂_inj
  have hfin_eq : finrank F (affRelK F SR (L₁ ⊔ L₂)) = 3 := by omega
  exact hfin_eq

end R3Geometry

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
