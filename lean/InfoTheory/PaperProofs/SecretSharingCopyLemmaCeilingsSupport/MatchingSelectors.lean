import InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilingsSupport.Core
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Theorem 4, Corollary 2, and Proposition 1: Generalized Matching-Selector Lower Bounds,
  Total-Share Improvement, Helper Compression, Affine Matchings, and Equality Structure

This module proves:
- Polymatroid conditional entropy `condH`, conditional mutual information `condI`, and
  the four-term identity Eq. (10) (`gamma_four_term`).
- `matching_selector_exact_identity`: Exact slack identity for arbitrary ordering `eY : Fin k ≃ Y`
  and arbitrary fractional edge packing `λ`.
- `matching_selector_fractional_packing` (Theorem 4(a)): Fractional-packing helper-data trade-off
  for possibly overlapping perfect matchings.
- `matching_selector_ordered_bundle` (Theorem 4(b)): Data-only ordered-bundle bound for pairwise
  edge-disjoint perfect matchings.
- Corollary 2:
  - `total_share_improvement` and `total_share_full_factorization` (Part 1)
  - `helper_inflation_tradeoff` (Part 2)
  - `antichain_helper_compression` (Part 3)
  - `affine_matching_lower_bound` (Part 4, including pairwise intersection and multiplicity `≤ 2`)
- Proposition 1:
  - `balanced_equality_conditions` (Part (a))
  - `gamma2_lower_bounds` (Part (b) lower bounds: `σ(Γ₂) ≥ 3/2` and total share ratio `≥ 9`).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings

/-! ### 1. Polymatroid Conditional Entropy, Mutual Information, and Eq. (10) -/

/-- Conditional entropy `H(A | B) = h(A ∪ B) - h(B)` for a set function `h`. -/
def condH {V : Type*} [DecidableEq V] (h : Finset V → ℝ) (A B : Finset V) : ℝ :=
  h (A ∪ B) - h B

/-- Conditional mutual information `I(A; B | C) = h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)`. -/
def condI {V : Type*} [DecidableEq V] (h : Finset V → ℝ) (A B C : Finset V) : ℝ :=
  h (A ∪ C) + h (B ∪ C) - h (A ∪ B ∪ C) - h C

lemma IsPolymatroid.condH_nonneg {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B : Finset V) : 0 ≤ condH h A B := by
  unfold condH
  linarith [hh.mono (Finset.subset_union_right (s₁ := A) (s₂ := B))]

lemma IsPolymatroid.condI_nonneg {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B C : Finset V) : 0 ≤ condI h A B C := by
  unfold condI
  have hsub := hh.submod (A ∪ C) (B ∪ C)
  have hunion : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by
    ext x; simp only [Finset.mem_union]; tauto
  have hinter : C ⊆ (A ∪ C) ∩ (B ∪ C) := by
    intro x hx; exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hx⟩
  have hmono := hh.mono hinter
  rw [hunion] at hsub
  linarith

lemma IsPolymatroid.condH_le {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B : Finset V) : condH h A B ≤ h A := by
  unfold condH
  linarith [hh.submod A B, hh.nonneg (A ∩ B)]

lemma IsPolymatroid.condH_anti {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A : Finset V) {B C : Finset V} (hBC : B ⊆ C) :
    condH h A C ≤ condH h A B := by
  unfold condH
  have hsub := hh.submod (A ∪ B) C
  have hunion : (A ∪ B) ∪ C = A ∪ C := by
    ext x; simp only [Finset.mem_union]; exact ⟨by rintro ((h | h) | h); exact Or.inl h; exact Or.inr (hBC h); exact Or.inr h,
      by rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h⟩
  have hinter : B ⊆ (A ∪ B) ∩ C := fun x hx =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hBC hx⟩
  rw [hunion] at hsub
  linarith [hh.mono hinter]

lemma IsPolymatroid.subadd_union {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (A B : Finset V) : h (A ∪ B) ≤ h A + h B := by
  linarith [hh.submod A B, hh.nonneg (A ∩ B)]

lemma IsPolymatroid.subadd_finset {V : Type*} [DecidableEq V] {h : Finset V → ℝ}
    (hh : IsPolymatroid h) (S : Finset V) : h S ≤ ∑ x ∈ S, h {x} := by
  induction S using Finset.induction with
  | empty => simp [hh.empty_eq_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← Finset.singleton_union]
    linarith [hh.subadd_union {a} s]

lemma IsGammaPolymatroid.qual_margin {P : Type*} [Fintype P] [DecidableEq P]
    {Γ : MonotoneAccessStructure P} {η : ℝ} {h : Finset (Option P) → ℝ}
    (hh : IsGammaPolymatroid Γ η h) {A : Finset P} (hA : Γ.qualified A) :
    h (insert none (A.image some)) = h (A.image some) := by
  have h1 := hh.access_eq A
  have hind : Γ.indicator A = 1 := by classical simp [MonotoneAccessStructure.indicator, hA]
  rw [hind] at h1
  norm_num at h1
  linarith

lemma IsGammaPolymatroid.unqual_margin {P : Type*} [Fintype P] [DecidableEq P]
    {Γ : MonotoneAccessStructure P} {η : ℝ} {h : Finset (Option P) → ℝ}
    (hh : IsGammaPolymatroid Γ η h) {A : Finset P} (hA : ¬ Γ.qualified A) :
    h (insert none (A.image some)) = h (A.image some) + η := by
  have h1 := hh.access_eq A
  have hind : Γ.indicator A = 0 := by classical simp [MonotoneAccessStructure.indicator, hA]
  rw [hind] at h1
  norm_num at h1
  linarith

lemma IsGammaPolymatroid.condH_eq_add_eta {P : Type*} [Fintype P] [DecidableEq P]
    {Γ : MonotoneAccessStructure P} {η : ℝ} {h : Finset (Option P) → ℝ}
    (hh : IsGammaPolymatroid Γ η h) {A a : Finset P}
    (hA : ¬ Γ.qualified A) (hAa : Γ.qualified (a ∪ A)) :
    condH h (a.image some) (A.image some) =
      η + condH h (a.image some) (insert none (A.image some)) := by
  unfold condH
  have h1 := hh.unqual_margin hA
  have h2 := hh.qual_margin hAa
  have hu : a.image some ∪ insert none (A.image some) = insert none ((a ∪ A).image some) := by
    ext x; rcases x with _ | p <;> simp [or_comm, or_left_comm]
  have hu2 : a.image some ∪ A.image some = (a ∪ A).image some := by
    rw [Finset.image_union]
  rw [hu, hu2, h1, h2]
  ring

/-- **Four-term identity Eq. (10):** If `A` is unqualified and both `a ∪ A` and `b ∪ A` are
    qualified, then `I(a; b | A) = η + I(a; b | A, S) ≥ η`. -/
lemma IsGammaPolymatroid.four_term {P : Type*} [Fintype P] [DecidableEq P]
    {Γ : MonotoneAccessStructure P} {η : ℝ} {h : Finset (Option P) → ℝ}
    (hh : IsGammaPolymatroid Γ η h) {A a b : Finset P}
    (hA : ¬ Γ.qualified A) (hAa : Γ.qualified (a ∪ A)) (hAb : Γ.qualified (b ∪ A)) :
    condI h (a.image some) (b.image some) (A.image some) =
      η + condI h (a.image some) (b.image some) (insert none (A.image some)) := by
  unfold condI
  have hAab : Γ.qualified (a ∪ b ∪ A) :=
    Γ.monotone (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto) hAa
  have h0 := hh.unqual_margin hA
  have h1 := hh.qual_margin hAa
  have h2 := hh.qual_margin hAb
  have h3 := hh.qual_margin hAab
  have hu1 : a.image some ∪ A.image some = (a ∪ A).image some := (Finset.image_union a A).symm
  have hu2 : b.image some ∪ A.image some = (b ∪ A).image some := (Finset.image_union b A).symm
  have hu3 : a.image some ∪ b.image some ∪ A.image some = (a ∪ b ∪ A).image some := by
    rw [← Finset.image_union, ← Finset.image_union]
  have hi1 : a.image some ∪ insert none (A.image some) = insert none ((a ∪ A).image some) := by
    ext x; rcases x with _ | p <;> simp [or_comm, or_left_comm]
  have hi2 : b.image some ∪ insert none (A.image some) = insert none ((b ∪ A).image some) := by
    ext x; rcases x with _ | p <;> simp [or_comm, or_left_comm]
  have hi3 : a.image some ∪ b.image some ∪ insert none (A.image some) =
      insert none ((a ∪ b ∪ A).image some) := by
    ext x; rcases x with _ | p <;> simp [or_comm, or_left_comm, or_assoc]
  rw [hu1, hu2, hu3, hi1, hi2, hi3, h0, h1, h2, h3]
  ring

/-! ### 2. Generalized Matching-Selector Access Structures -/

/-- Embeddings of `X`, `Y`, `H` into the participant type `X ⊕ Y ⊕ H`. -/
abbrev msInX {X Y H : Type*} (x : X) : X ⊕ Y ⊕ H := Sum.inl x
abbrev msInY {X Y H : Type*} (y : Y) : X ⊕ Y ⊕ H := Sum.inr (Sum.inl y)
abbrev msInH {X Y H : Type*} (u : H) : X ⊕ Y ⊕ H := Sum.inr (Sum.inr u)

/-- A generalized matching-selector access structure on `X ⊕ Y ⊕ H` defined by `r ≥ 1`
    perfect matchings `M_s : X ≃ Y` (`|X| = |Y| = k ≥ 1`) and nonempty antichain helper
    bundles `B_s ⊆ H`. -/
structure MatchingSelectorStructure (X Y H : Type*)
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] (r : ℕ) where
  card_eq : Fintype.card X = Fintype.card Y
  k_pos : 1 ≤ Fintype.card X
  r_pos : 1 ≤ r
  matchings : Fin r → (X ≃ Y)
  bundles : Fin r → Finset H
  bundles_nonempty : ∀ s, (bundles s).Nonempty
  bundles_antichain : ∀ s t, bundles s ⊆ bundles t → s = t

/-- The monotone access structure associated to a `MatchingSelectorStructure`. -/
def MatchingSelectorStructure.toAccessStructure {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r) :
    MonotoneAccessStructure (X ⊕ Y ⊕ H) where
  qualified A := ∃ s : Fin r,
    (S.bundles s).image msInH ⊆ A ∧
    ∀ x : X, msInX x ∈ A ∨ msInY (S.matchings s x) ∈ A
  monotone := fun _ _ hAB ⟨s, hB, hM⟩ =>
    ⟨s, hB.trans hAB, fun x => (hM x).imp (fun h => hAB h) (fun h => hAB h)⟩
  empty_unqualified := by
    rintro ⟨s, hB, _⟩
    obtain ⟨u, hu⟩ := S.bundles_nonempty s
    exact Finset.notMem_empty (msInH u) (hB (Finset.mem_image_of_mem msInH hu))
  univ_qualified :=
    ⟨⟨0, S.r_pos⟩, Finset.subset_univ _, fun x => Or.inl (Finset.mem_univ _)⟩

/-- Swap `X` and `Y` in a `MatchingSelectorStructure`. -/
def MatchingSelectorStructure.swap {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r) :
    MatchingSelectorStructure Y X H r where
  card_eq := S.card_eq.symm
  k_pos := S.card_eq ▸ S.k_pos
  r_pos := S.r_pos
  matchings s := (S.matchings s).symm
  bundles := S.bundles
  bundles_nonempty := S.bundles_nonempty
  bundles_antichain := S.bundles_antichain

/-- Swapping `X ↔ Y` on participants `X ⊕ Y ⊕ H`. -/
def swapXYEquiv (X Y H : Type*) : (X ⊕ Y ⊕ H) ≃ (Y ⊕ X ⊕ H) where
  toFun
    | Sum.inl x => Sum.inr (Sum.inl x)
    | Sum.inr (Sum.inl y) => Sum.inl y
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl y => Sum.inr (Sum.inl y)
    | Sum.inr (Sum.inl x) => Sum.inl x
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)
  left_inv x := by rcases x with x | (y | u) <;> rfl
  right_inv x := by rcases x with y | (x | u) <;> rfl

lemma MatchingSelectorStructure.swap_qualified_iff {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r) (A : Finset (Y ⊕ X ⊕ H)) :
    S.swap.toAccessStructure.qualified A ↔
      S.toAccessStructure.qualified (A.image (swapXYEquiv X Y H).symm) := by
  constructor
  · rintro ⟨s, hB, hM⟩
    refine ⟨s, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨msInH u, hB (Finset.mem_image_of_mem msInH hu), rfl⟩
    · intro x
      rcases hM (S.matchings s x) with hy | hx
      · right; exact Finset.mem_image.mpr ⟨msInX (S.matchings s x), hy, rfl⟩
      · left; simp only [MatchingSelectorStructure.swap, Equiv.symm_apply_apply] at hx
        exact Finset.mem_image.mpr ⟨msInY x, hx, rfl⟩
  · rintro ⟨s, hB, hM⟩
    refine ⟨s, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      have hmem := hB (Finset.mem_image_of_mem msInH hu)
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hmem
      have : q = msInH u := (swapXYEquiv X Y H).symm.injective (by simpa [swapXYEquiv] using hqe)
      exact this ▸ hq
    · intro y
      rcases hM ((S.matchings s).symm y) with hx | hy
      · right
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hx
        have : q = msInY ((S.matchings s).symm y) :=
          (swapXYEquiv X Y H).symm.injective (by simpa [swapXYEquiv] using hqe)
        exact this ▸ hq
      · left
        simp only [Equiv.apply_symm_apply] at hy
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hy
        have : q = msInX y :=
          (swapXYEquiv X Y H).symm.injective (by simpa [swapXYEquiv] using hqe)
        exact this ▸ hq

/-- Swapping `X ↔ Y` on `Option (Y ⊕ X ⊕ H) ≃ Option (X ⊕ Y ⊕ H)`. -/
def swapXYOpt (X Y H : Type*) : Option (Y ⊕ X ⊕ H) ≃ Option (X ⊕ Y ⊕ H) where
  toFun
    | none => none
    | some p => some ((swapXYEquiv X Y H).symm p)
  invFun
    | none => none
    | some p => some (swapXYEquiv X Y H p)
  left_inv x := by rcases x with _ | (y | (x | u)) <;> rfl
  right_inv x := by rcases x with _ | (x | (y | u)) <;> rfl

lemma IsGammaPolymatroid.swapXY {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h) :
    IsGammaPolymatroid S.swap.toAccessStructure η (fun A => h (A.image (swapXYOpt X Y H))) := by
  refine ⟨⟨?_, ?_, ?_⟩, hh.secret_pos, ?_, ?_⟩
  · simp [hh.polymatroid.empty_eq_zero]
  · intro A B hAB; exact hh.polymatroid.mono (Finset.image_subset_image hAB)
  · intro A B
    have hu : (A ∪ B).image (swapXYOpt X Y H) =
        A.image (swapXYOpt X Y H) ∪ B.image (swapXYOpt X Y H) := Finset.image_union A B
    have hi : (A ∩ B).image (swapXYOpt X Y H) =
        A.image (swapXYOpt X Y H) ∩ B.image (swapXYOpt X Y H) :=
      Finset.image_inter _ _ (swapXYOpt X Y H).injective
    simpa [hu, hi] using hh.polymatroid.submod (A.image (swapXYOpt X Y H)) (B.image (swapXYOpt X Y H))
  · simpa [swapXYOpt] using hh.dealer_entropy
  · intro A
    have h1 : (insert none (A.image some)).image (swapXYOpt X Y H) =
        insert none ((A.image (swapXYEquiv X Y H).symm).image some) := by
      ext z; rcases z with _ | p
      · simp [swapXYOpt]
      · simp only [Finset.mem_image, Finset.mem_insert, Option.some.injEq]
        constructor
        · rintro ⟨q, rfl | ⟨a, ha, rfl⟩, hq⟩
          · simp [swapXYOpt] at hq
          · right; exact ⟨(swapXYEquiv X Y H).symm a, ⟨a, ha, rfl⟩, Option.some.inj hq⟩
        · rintro (h | ⟨b, ⟨a, ha, rfl⟩, hbp⟩)
          · cases h
          · exact ⟨some a, Or.inr ⟨a, ha, rfl⟩, congrArg some hbp⟩
    have h2 : (A.image some).image (swapXYOpt X Y H) =
        (A.image (swapXYEquiv X Y H).symm).image some := by
      ext z; rcases z with _ | p
      · simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨_, _, rfl⟩, hq⟩; cases hq
        · rintro ⟨_, _, hq⟩; cases hq
      · simp only [Finset.mem_image, Option.some.injEq]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, hq⟩
          exact ⟨(swapXYEquiv X Y H).symm a, ⟨a, ha, rfl⟩, Option.some.inj hq⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, hbp⟩
          exact ⟨some a, ⟨a, ha, rfl⟩, congrArg some hbp⟩
    have hind : S.swap.toAccessStructure.indicator A =
        S.toAccessStructure.indicator (A.image (swapXYEquiv X Y H).symm) := by
      classical simp only [MonotoneAccessStructure.indicator, S.swap_qualified_iff]
    rw [h1, h2, hind]
    exact hh.access_eq (A.image (swapXYEquiv X Y H).symm)

/-- Average share entropy on `X` and `Y`. -/
noncomputable def avgX {X Y H : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq H]
    (h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ) : ℝ :=
  (∑ x : X, h {some (msInX x)}) / (Fintype.card X : ℝ)

noncomputable def avgY {X Y H : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq H]
    (h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ) : ℝ :=
  (∑ y : Y, h {some (msInY y)}) / (Fintype.card Y : ℝ)

/-! ### 3. Exact Slack Identity and Theorem 4(a) (Fractional-Packing Trade-off) -/

/-- Exact slack identity for any `MatchingSelectorStructure`, any fractional edge-packing
    `λ`, and any ordering `eY : Fin k ≃ Y`. Every slack term on the right-hand side is
    nonnegative, yielding both Theorem 4(a) and Proposition 1(a). -/
theorem matching_selector_exact_identity {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h)
    (lam : Fin r → ℝ) (hlam_nonneg : ∀ s, 0 ≤ lam s)
    (hlam_pack : ∀ (x : X) (y : Y), (∑ s : Fin r, if S.matchings s x = y then lam s else 0) ≤ 1)
    (hL_pos : 0 < ∑ s : Fin r, lam s)
    (eY : Fin (Fintype.card Y) ≃ Y) :
    let L := ∑ s : Fin r, lam s
    let p : Fin r → ℝ := fun s => lam s / L
    let k : ℝ := (Fintype.card X : ℝ)
    let Xall : Finset (X ⊕ Y ⊕ H) := Finset.univ.image msInX
    let Yall : Finset (X ⊕ Y ⊕ H) := Finset.univ.image msInY
    let Xm (x : X) : Finset (X ⊕ Y ⊕ H) := (Finset.univ.erase x).image msInX
    let W (j : Fin (Fintype.card Y)) : Finset (X ⊕ Y ⊕ H) :=
      ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY
    let Bs (s : Fin r) : Finset (X ⊕ Y ⊕ H) := (S.bundles s).image msInH
    let w (x : X) (y : Y) (s : Fin r) : ℝ :=
      (if S.matchings s x = y then lam s else 0) +
        p s * (1 - ∑ t : Fin r, if S.matchings t x = y then lam t else 0)
    avgX h + (∑ s : Fin r, p s * h ((Bs s).image some)) - (1 + L) * η =
      (1 / k) * (∑ x : X, (condI h {some (msInX x)} ((Xm x).image some) ∅ +
        condH h {some (msInX x)} ((Xm x ∪ Yall).image some))) +
      (∑ s : Fin r, p s * (condI h ((Bs s).image some) (Xall.image some) ∅ +
        condH h ((Bs s).image some) (insert none ((Xall ∪ Yall).image some)))) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * condI h {some (msInY (eY j))} ((Bs s).image some) ((Xm x ∪ W j).image some) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * (if S.matchings s x = eY j then
          condI h {some (msInY (eY j))} {some (msInX x)} (insert none ((Xm x ∪ W j ∪ Bs s).image some))
        else
          condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some)) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        (if S.matchings s x = eY j then
          p s * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0) * η
        else 0) := by
  intro L p k Xall Yall Xm W Bs w
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hp_sum : ∑ s : Fin r, p s = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self hL_ne
  have hw_sum_s : ∀ (x : X) (y : Y), ∑ s : Fin r, w x y s = 1 := by
    intro x y
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  have hw_sum_x : ∀ (y : Y) (s : Fin r), ∑ x : X, w x y s = k * p s := by
    intro y s
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∀ t : Fin r, (∑ x : X, if S.matchings t x = y then lam t else 0) = lam t := by
      intro t
      rw [Finset.sum_eq_single ((S.matchings t).symm y)]
      · simp
      · intro x _ hne
        have : S.matchings t x ≠ y := fun h => hne ((S.matchings t).symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ x : X, (1 - ∑ t : Fin r, if S.matchings t x = y then lam t else 0)) = k - L := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun t _ => h1 t
    rw [h1 s, h2]
    have hlp : lam s = L * p s := by simp [p, mul_div_cancel₀ _ hL_ne]
    rw [hlp]; ring
  -- Qualification lemmas for the four-term identity
  have hXY_unqual : ¬ S.toAccessStructure.qualified (Xall ∪ Yall) := by
    rintro ⟨s, hB, _⟩
    obtain ⟨u, hu⟩ := S.bundles_nonempty s
    have hmem := hB (Finset.mem_image_of_mem msInH hu)
    simp [Xall, Yall, msInX, msInY, msInH] at hmem
  have hXYB_qual : ∀ s : Fin r, S.toAccessStructure.qualified (Bs s ∪ (Xall ∪ Yall)) := by
    intro s
    refine ⟨s, Finset.subset_union_left, fun x => Or.inl (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem msInX (Finset.mem_univ x))))⟩
  have hB_margin : ∀ s : Fin r,
      condH h ((Bs s).image some) ((Xall ∪ Yall).image some) =
        η + condH h ((Bs s).image some) (insert none ((Xall ∪ Yall).image some)) :=
    fun s => hh.condH_eq_add_eta hXY_unqual (hXYB_qual s)
  -- Four-term identity when M_s x = eY j
  have hfour : ∀ (x : X) (j : Fin (Fintype.card Y)) (s : Fin r),
      S.matchings s x = eY j →
      condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some) =
        η + condI h {some (msInY (eY j))} {some (msInX x)} (insert none ((Xm x ∪ W j ∪ Bs s).image some)) := by
    intro x j s hmatch
    have hunq : ¬ S.toAccessStructure.qualified (Xm x ∪ W j ∪ Bs s) := by
      rintro ⟨t, hBt, hMt⟩
      have hts : S.bundles t ⊆ S.bundles s := by
        intro u hu
        have hmem := hBt (Finset.mem_image_of_mem msInH hu)
        simp [Xm, W, Bs, msInX, msInY, msInH] at hmem
        exact hmem
      have hteq : t = s := S.bundles_antichain t s hts
      subst hteq
      rcases hMt x with hx | hy
      · simp [Xm, W, Bs, msInX, msInY, msInH] at hx
      · rw [hmatch] at hy
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Xm, W, Bs, msInX, msInY, msInH] at hy
        rcases hy with (⟨_, _, h⟩ | ⟨_, ⟨i, hi, rfl⟩, h⟩) | ⟨_, _, h⟩
        · cases h
        · have hieq : i = j := eY.injective (Sum.inl.inj (Sum.inr.inj h))
          exact lt_irrefl j (hieq ▸ hi)
        · cases h
    have hqa : S.toAccessStructure.qualified ({msInY (eY j)} ∪ (Xm x ∪ W j ∪ Bs s)) := by
      refine ⟨s, fun p hp => Finset.mem_union_right _ (Finset.mem_union_right _ hp), fun x' => ?_⟩
      by_cases hx' : x' = x
      · subst hx'; right; rw [hmatch]; simp
      · left; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hx', Finset.mem_univ x'⟩))))
    have hqb : S.toAccessStructure.qualified ({msInX x} ∪ (Xm x ∪ W j ∪ Bs s)) := by
      refine ⟨s, fun p hp => Finset.mem_union_right _ (Finset.mem_union_right _ hp), fun x' => ?_⟩
      by_cases hx' : x' = x
      · subst hx'; left; simp
      · left; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hx', Finset.mem_univ x'⟩))))
    have hft := hh.four_term hunq hqa hqb
    simpa only [Finset.image_singleton] using hft
  -- Telescoping chain rule over j : Fin |Y|
  have htelescope : ∀ (A : Finset (X ⊕ Y ⊕ H)),
      (∑ j : Fin (Fintype.card Y), condH h {some (msInY (eY j))} ((A ∪ W j).image some)) =
        condH h (Yall.image some) (A.image some) := by
    intro A
    -- Induction on m ≤ Fintype.card Y
    have hgen : ∀ (m : ℕ) (hm : m ≤ Fintype.card Y),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card Y) => j.1 < m),
          condH h {some (msInY (eY j))} ((A ∪ W j).image some)) =
        h ((A ∪ ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i.1 < m).image eY).image msInY).image some) -
          h (A.image some) := by
      intro m hm
      induction m with
      | zero =>
        have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card Y) => j.1 < 0) = ∅ := by
          ext j; simp
        simp [hfilt]
      | succ m ih =>
        let jm : Fin (Fintype.card Y) := ⟨m, hm⟩
        have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card Y) => j.1 < m + 1) =
            insert jm (Finset.univ.filter fun j : Fin (Fintype.card Y) => j.1 < m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jm]; omega
        have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin (Fintype.card Y) => j.1 < m) := by
          simp [jm]
        rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hm)]
        have hWjm : W jm = ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i.1 < m).image eY).image msInY := rfl
        have hstep : ({some (msInY (eY jm))} : Finset (Option (X ⊕ Y ⊕ H))) ∪ (A ∪ W jm).image some =
            (A ∪ ((insert jm (Finset.univ.filter fun i : Fin (Fintype.card Y) => i.1 < m)).image eY).image msInY).image some := by
          rw [hWjm, Finset.image_insert, Finset.image_insert]
          ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro (rfl | ⟨p, hp, rfl⟩)
            · exact ⟨msInY (eY jm), Or.inr (Or.inl rfl), rfl⟩
            · rcases hp with h1 | h2
              · exact ⟨p, Or.inl h1, rfl⟩
              · exact ⟨p, Or.inr (Or.inr h2), rfl⟩
          · rintro ⟨p, hp, rfl⟩
            rcases hp with h1 | (rfl | h2)
            · exact Or.inr ⟨p, Or.inl h1, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨p, Or.inr h2, rfl⟩
        unfold condH
        rw [hstep, ← hWjm]
        ring
    have hfull := hgen (Fintype.card Y) le_rfl
    have hfilt_all : (Finset.univ.filter fun j : Fin (Fintype.card Y) => j.1 < Fintype.card Y) = Finset.univ := by
      ext j; simp [j.2]
    rw [hfilt_all] at hfull
    have hYeq : (Finset.univ.image eY).image msInY = Yall := by
      ext p; simp only [Yall, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨y, ⟨eY.symm y, eY.apply_symm_apply y⟩, rfl⟩
    rw [hYeq] at hfull
    have hun : (A ∪ Yall).image some = Yall.image some ∪ A.image some := by
      rw [Finset.image_union, Finset.union_comm]
    rw [hfull, hun]; rfl
  -- Step identity Eq. (11) for each (x, j, s)
  have hstep_id : ∀ (x : X) (j : Fin (Fintype.card Y)) (s : Fin r),
      condH h {some (msInY (eY j))} ((Xm x ∪ W j).image some) -
        condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some) =
      condI h {some (msInY (eY j))} ((Bs s).image some) ((Xm x ∪ W j).image some) +
        condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some) := by
    intro x j s
    have hXsplit : ({some (msInX x)} : Finset (Option (X ⊕ Y ⊕ H))) ∪ (Xm x ∪ W j ∪ Bs s).image some =
        (Xall ∪ Bs s ∪ W j).image some := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, true_and, Xm, Xall]
      constructor
      · rintro (rfl | ⟨p, (⟨x', _, rfl⟩ | hpW) | hpB, rfl⟩)
        · exact ⟨msInX x, Or.inl (Or.inl ⟨x, rfl⟩), rfl⟩
        · exact ⟨msInX x', Or.inl (Or.inl ⟨x', rfl⟩), rfl⟩
        · exact ⟨p, Or.inr hpW, rfl⟩
        · exact ⟨p, Or.inl (Or.inr hpB), rfl⟩
      · rintro ⟨p, (⟨x', rfl⟩ | hpB) | hpW, rfl⟩
        · by_cases hxx : x' = x
          · subst hxx; exact Or.inl rfl
          · exact Or.inr ⟨msInX x', Or.inl (Or.inl ⟨x', ⟨hxx, trivial⟩, rfl⟩), rfl⟩
        · exact Or.inr ⟨p, Or.inr hpB, rfl⟩
        · exact Or.inr ⟨p, Or.inl (Or.inr hpW), rfl⟩
    have hBsplit : (Bs s).image some ∪ (Xm x ∪ W j).image some = (Xm x ∪ W j ∪ Bs s).image some := by
      rw [← Finset.image_union, Finset.union_comm]
    have hYBsplit : ({some (msInY (eY j))} : Finset (Option (X ⊕ Y ⊕ H))) ∪ (Bs s).image some ∪ (Xm x ∪ W j).image some =
        {some (msInY (eY j))} ∪ (Xm x ∪ W j ∪ Bs s).image some := by
      rw [Finset.union_assoc, hBsplit]
    have hYXsplit : ({some (msInY (eY j))} : Finset (Option (X ⊕ Y ⊕ H))) ∪ {some (msInX x)} ∪ (Xm x ∪ W j ∪ Bs s).image some =
        {some (msInY (eY j))} ∪ (Xall ∪ Bs s ∪ W j).image some := by
      rw [Finset.union_assoc, hXsplit]
    unfold condH condI
    rw [hBsplit, hYBsplit, hXsplit, hYXsplit]
    ring
  -- Weight-summed identity
  have hLHS_collapse :
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * (condH h {some (msInY (eY j))} ((Xm x ∪ W j).image some) -
          condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some)) =
      (1 / k) * (∑ x : X, condH h (Yall.image some) ((Xm x).image some)) -
        ∑ s : Fin r, p s * condH h (Yall.image some) ((Xall ∪ Bs s).image some) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∀ j : Fin (Fintype.card Y),
          (∑ s : Fin r, w x (eY j) s * condH h {some (msInY (eY j))} ((Xm x ∪ W j).image some)) =
            condH h {some (msInY (eY j))} ((Xm x ∪ W j).image some) := by
        intro j; rw [← Finset.sum_mul, hw_sum_s, one_mul]
      rw [Finset.sum_congr rfl fun j _ => hinner j, htelescope (Xm x)]
    · rw [Finset.sum_comm]
      have h1 : (∑ j : Fin (Fintype.card Y), ∑ x : X, ∑ s : Fin r,
          w x (eY j) s * condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some)) =
          ∑ s : Fin r, ∑ j : Fin (Fintype.card Y),
            (∑ x : X, w x (eY j) s) * condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some) := by
        calc _ = ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
              (∑ x : X, w x (eY j) s) * condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul ..).symm
          _ = _ := Finset.sum_comm
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h2 : ∀ j : Fin (Fintype.card Y),
          (∑ x : X, w x (eY j) s) * condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some) =
            k * p s * condH h {some (msInY (eY j))} ((Xall ∪ Bs s ∪ W j).image some) := fun j => by
        rw [hw_sum_x (eY j) s]
      rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, htelescope (Xall ∪ Bs s)]
      field_simp [hk_ne]
  -- Simplify the RHS of hstep_id weighted by w
  have hRHS_expand :
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * (condI h {some (msInY (eY j))} ((Bs s).image some) ((Xm x ∪ W j).image some) +
          condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some)) =
      L * η +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * condI h {some (msInY (eY j))} ((Bs s).image some) ((Xm x ∪ W j).image some) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * (if S.matchings s x = eY j then
          condI h {some (msInY (eY j))} {some (msInX x)} (insert none ((Xm x ∪ W j ∪ Bs s).image some))
        else
          condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some)) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        (if S.matchings s x = eY j then
          p s * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0) * η
        else 0) := by
    have hpoint : ∀ (x : X) (j : Fin (Fintype.card Y)) (s : Fin r),
        w x (eY j) s * condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some) =
        (if S.matchings s x = eY j then lam s * η else 0) +
        w x (eY j) s * (if S.matchings s x = eY j then
          condI h {some (msInY (eY j))} {some (msInX x)} (insert none ((Xm x ∪ W j ∪ Bs s).image some))
        else
          condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some)) +
        (if S.matchings s x = eY j then
          p s * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0) * η
        else 0) := by
      intro x j s
      by_cases hm : S.matchings s x = eY j
      · simp only [hm, ↓reduceIte, hfour x j s hm]
        dsimp only [w]
        simp only [hm, ↓reduceIte]
        ring
      · simp only [hm, ↓reduceIte]; ring
    have hLsum : (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        (if S.matchings s x = eY j then lam s * η else 0) = L * η := by
      have hinner : ∀ x : X, (∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
          if S.matchings s x = eY j then lam s * η else 0) = L * η := by
        intro x
        rw [Finset.sum_comm]
        have hs : ∀ s : Fin r, (∑ j : Fin (Fintype.card Y),
            if S.matchings s x = eY j then lam s * η else 0) = lam s * η := by
          intro s
          rw [Finset.sum_eq_single (eY.symm (S.matchings s x))]
          · simp
          · intro j _ hne
            have : S.matchings s x ≠ eY j := fun h => hne ((eY.symm_apply_eq).mpr h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun s _ => hs s, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hk_ne' : (Fintype.card X : ℝ) ≠ 0 := hk_ne
      dsimp only [k]
      field_simp [hk_ne']
    simp only [mul_add, Finset.sum_add_distrib]
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib, mul_add]
    rw [hLsum]
    ring
  -- Connect hLHS_collapse to avgX and ∑ p_s h(B_s)
  have hY_X_id : ∀ x : X,
      h {some (msInX x)} - condH h (Yall.image some) ((Xm x).image some) +
        condH h (Yall.image some) (Xall.image some) =
      condI h {some (msInX x)} ((Xm x).image some) ∅ +
        condH h {some (msInX x)} ((Xm x ∪ Yall).image some) := by
    intro x
    have hXeq : ({some (msInX x)} : Finset (Option (X ⊕ Y ⊕ H))) ∪ (Xm x).image some = Xall.image some := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, true_and, Xm, Xall]
      constructor
      · rintro (rfl | ⟨_, ⟨x', _, rfl⟩, rfl⟩)
        · exact ⟨msInX x, ⟨x, rfl⟩, rfl⟩
        · exact ⟨msInX x', ⟨x', rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x', rfl⟩, rfl⟩
        by_cases hxx : x' = x
        · subst hxx; exact Or.inl rfl
        · exact Or.inr ⟨msInX x', ⟨x', ⟨hxx, trivial⟩, rfl⟩, rfl⟩
    have hXYeq : ({some (msInX x)} : Finset (Option (X ⊕ Y ⊕ H))) ∪ (Xm x ∪ Yall).image some =
        Yall.image some ∪ Xall.image some := by
      rw [Finset.image_union, Finset.union_comm ((Xm x).image some), ← Finset.union_assoc,
        Finset.union_comm {some (msInX x)}, Finset.union_assoc, hXeq]
    have hY_Xm : Yall.image some ∪ (Xm x).image some = (Xm x ∪ Yall).image some := by
      rw [Finset.image_union, Finset.union_comm]
    unfold condH condI
    rw [Finset.union_empty, Finset.union_empty, Finset.union_empty, hh.polymatroid.empty_eq_zero,
      hXeq, hXYeq, hY_Xm]
    ring
  have hB_id : ∀ s : Fin r,
      h ((Bs s).image some) - (condH h (Yall.image some) (Xall.image some) -
        condH h (Yall.image some) ((Xall ∪ Bs s).image some)) - η =
      condI h ((Bs s).image some) (Xall.image some) ∅ +
        condH h ((Bs s).image some) (insert none ((Xall ∪ Yall).image some)) := by
    intro s
    have hBm := hB_margin s
    have hBX : (Bs s).image some ∪ Xall.image some = (Xall ∪ Bs s).image some := by
      rw [Finset.image_union, Finset.union_comm]
    have hBXY : (Bs s).image some ∪ (Xall ∪ Yall).image some =
        Yall.image some ∪ (Xall ∪ Bs s).image some := by
      rw [Finset.image_union, Finset.image_union]
      ext z; simp only [Finset.mem_union]; tauto
    have hYX : Yall.image some ∪ Xall.image some = (Xall ∪ Yall).image some := by
      rw [Finset.image_union, Finset.union_comm]
    unfold condH at hBm ⊢
    unfold condI
    rw [Finset.union_empty, Finset.union_empty, Finset.union_empty, hh.polymatroid.empty_eq_zero,
      hBX, hYX]
    rw [hBXY] at hBm
    linarith
  -- Combine everything!
  have hmain : (1 / k) * (∑ x : X, condH h (Yall.image some) ((Xm x).image some)) -
      ∑ s : Fin r, p s * condH h (Yall.image some) ((Xall ∪ Bs s).image some) =
      L * η +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * condI h {some (msInY (eY j))} ((Bs s).image some) ((Xm x ∪ W j).image some) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        w x (eY j) s * (if S.matchings s x = eY j then
          condI h {some (msInY (eY j))} {some (msInX x)} (insert none ((Xm x ∪ W j ∪ Bs s).image some))
        else
          condI h {some (msInY (eY j))} {some (msInX x)} ((Xm x ∪ W j ∪ Bs s).image some)) +
      (1 / k) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        (if S.matchings s x = eY j then
          p s * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0) * η
        else 0) := by
    rw [← hLHS_collapse, ← hRHS_expand]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => by rw [hstep_id x j s]
  have hsumX : (1 / k) * ∑ x : X, (condI h {some (msInX x)} ((Xm x).image some) ∅ +
      condH h {some (msInX x)} ((Xm x ∪ Yall).image some)) =
      avgX h - (1 / k) * (∑ x : X, condH h (Yall.image some) ((Xm x).image some)) +
        condH h (Yall.image some) (Xall.image some) := by
    rw [Finset.sum_congr rfl fun x _ => (hY_X_id x).symm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, avgX]
    have hk_ne' : (Fintype.card X : ℝ) ≠ 0 := hk_ne
    dsimp only [k]
    field_simp [hk_ne']
  have hsumB : ∑ s : Fin r, p s * (condI h ((Bs s).image some) (Xall.image some) ∅ +
      condH h ((Bs s).image some) (insert none ((Xall ∪ Yall).image some))) =
      (∑ s : Fin r, p s * h ((Bs s).image some)) - condH h (Yall.image some) (Xall.image some) +
        (∑ s : Fin r, p s * condH h (Yall.image some) ((Xall ∪ Bs s).image some)) - η := by
    rw [Finset.sum_congr rfl fun s _ => by rw [← hB_id s]]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  linarith

/-- Helper for Theorem 4(a): the `X`-side fractional-packing bound. -/
private lemma matching_selector_fractional_packing_X {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h)
    (lam : Fin r → ℝ) (hlam_nonneg : ∀ s, 0 ≤ lam s)
    (hlam_pack : ∀ (x : X) (y : Y), (∑ s : Fin r, if S.matchings s x = y then lam s else 0) ≤ 1)
    (hL_pos : 0 < ∑ s : Fin r, lam s) :
    (1 + ∑ s : Fin r, lam s) * η ≤
      avgX h + ∑ s : Fin r, (lam s / ∑ t, lam t) * h (((S.bundles s).image msInH).image some) := by
  let eY : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
  have hid := matching_selector_exact_identity S hh lam hlam_nonneg hlam_pack hL_pos eY
  have hk_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card X : ℝ) := by positivity
  have hp_nonneg : ∀ s : Fin r, 0 ≤ lam s / ∑ t, lam t := fun s => div_nonneg (hlam_nonneg s) (le_of_lt hL_pos)
  have hw_nonneg : ∀ (x : X) (y : Y) (s : Fin r),
      0 ≤ (if S.matchings s x = y then lam s else 0) +
        (lam s / ∑ t, lam t) * (1 - ∑ t : Fin r, if S.matchings t x = y then lam t else 0) := by
    intro x y s
    have h1 : 0 ≤ if S.matchings s x = y then lam s else 0 := by split_ifs <;> linarith [hlam_nonneg s]
    have h2 : 0 ≤ 1 - ∑ t : Fin r, if S.matchings t x = y then lam t else 0 := by linarith [hlam_pack x y]
    exact add_nonneg h1 (mul_nonneg (hp_nonneg s) h2)
  have ht1 : 0 ≤ (1 / (Fintype.card X : ℝ)) *
      (∑ x : X, (condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ +
        condH h {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some))) :=
    mul_nonneg hk_nonneg (Finset.sum_nonneg fun _ _ =>
      add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _))
  have ht2 : 0 ≤ ∑ s : Fin r, (lam s / ∑ t, lam t) *
      (condI h (((S.bundles s).image msInH).image some) ((Finset.univ.image msInX).image some) ∅ +
        condH h (((S.bundles s).image msInH).image some)
          (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp_nonneg s)
      (add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _))
  have ht3 : 0 ≤ (1 / (Fintype.card X : ℝ)) *
      ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        ((if S.matchings s x = eY j then lam s else 0) +
          (lam s / ∑ t, lam t) * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0)) *
        condI h {some (msInY (eY j))} (((S.bundles s).image msInH).image some)
          (((Finset.univ.erase x).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY).image some) :=
    mul_nonneg hk_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (hw_nonneg x (eY j) s) (hh.polymatroid.condI_nonneg _ _ _))
  have ht4 : 0 ≤ (1 / (Fintype.card X : ℝ)) *
      ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        ((if S.matchings s x = eY j then lam s else 0) +
          (lam s / ∑ t, lam t) * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0)) *
        (if S.matchings s x = eY j then
          condI h {some (msInY (eY j))} {some (msInX x)} (insert none (((Finset.univ.erase x).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
            (S.bundles s).image msInH).image some))
        else
          condI h {some (msInY (eY j))} {some (msInX x)} (((Finset.univ.erase x).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
            (S.bundles s).image msInH).image some)) :=
    mul_nonneg hk_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun s _ => mul_nonneg (hw_nonneg x (eY j) s)
        (by split_ifs <;> exact hh.polymatroid.condI_nonneg _ _ _))
  have ht5 : 0 ≤ (1 / (Fintype.card X : ℝ)) *
      ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin r,
        (if S.matchings s x = eY j then
          (lam s / ∑ t, lam t) * (1 - ∑ t : Fin r, if S.matchings t x = eY j then lam t else 0) * η
        else 0) :=
    mul_nonneg hk_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun s _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hp_nonneg s) (by linarith [hlam_pack x (eY j)])) (le_of_lt hh.secret_pos)
        · exact le_rfl)
  dsimp only at hid
  have hsub : 0 ≤ avgX h + (∑ s : Fin r, (lam s / ∑ t, lam t) * h (((S.bundles s).image msInH).image some)) -
      (1 + ∑ s : Fin r, lam s) * η := by
    rw [hid]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg ht1 ht2) ht3) ht4) ht5
  linarith

/-- **Theorem 4(a) (Fractional-Packing Helper-Data Trade-off; matchings may overlap).** -/
theorem matching_selector_fractional_packing {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h)
    (lam : Fin r → ℝ) (hlam_nonneg : ∀ s, 0 ≤ lam s)
    (hlam_pack : ∀ (x : X) (y : Y), (∑ s : Fin r, if S.matchings s x = y then lam s else 0) ≤ 1)
    (hL_pos : 0 < ∑ s : Fin r, lam s) :
    let L := ∑ s : Fin r, lam s
    let p : Fin r → ℝ := fun s => lam s / L
    (1 + L) * η ≤ avgX h + ∑ s : Fin r, p s * h (((S.bundles s).image msInH).image some) ∧
    (1 + L) * η ≤ avgY h + ∑ s : Fin r, p s * h (((S.bundles s).image msInH).image some) := by
  refine ⟨matching_selector_fractional_packing_X S hh lam hlam_nonneg hlam_pack hL_pos, ?_⟩
  let hswap : Finset (Option (Y ⊕ X ⊕ H)) → ℝ := fun A => h (A.image (swapXYOpt X Y H))
  have hhswap : IsGammaPolymatroid S.swap.toAccessStructure η hswap := hh.swapXY S
  have hpack_swap : ∀ (y : Y) (x : X), (∑ s : Fin r, if S.swap.matchings s y = x then lam s else 0) ≤ 1 := by
    intro y x
    have hcongr : ∀ s : Fin r, (if S.swap.matchings s y = x then lam s else 0) =
        (if S.matchings s x = y then lam s else 0) := by
      intro s
      have hiff : S.swap.matchings s y = x ↔ S.matchings s x = y :=
        ⟨fun h => by dsimp [MatchingSelectorStructure.swap] at h; rw [← h, Equiv.apply_symm_apply],
         fun h => by dsimp [MatchingSelectorStructure.swap]; rw [← h, Equiv.symm_apply_apply]⟩
      simp [hiff]
    rw [Finset.sum_congr rfl fun s _ => hcongr s]
    exact hlam_pack x y
  have hbound := matching_selector_fractional_packing_X S.swap hhswap lam hlam_nonneg hpack_swap hL_pos
  have havg : avgX hswap = avgY h := by
    simp [avgX, avgY, hswap, swapXYOpt, swapXYEquiv, msInX, msInY]
  have hBs : ∀ s : Fin r, hswap (((S.swap.bundles s).image msInH).image some) =
      h (((S.bundles s).image msInH).image some) := by
    intro s
    dsimp only [hswap, MatchingSelectorStructure.swap]
    congr 1; ext z; rcases z with _ | p
    · simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hq⟩; cases hq
      · rintro ⟨_, ⟨_, _, rfl⟩, hq⟩; cases hq
    · simp only [Finset.mem_image, Option.some.injEq]
      constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, hq⟩
        exact ⟨msInH u, ⟨u, hu, rfl⟩, by simpa [swapXYOpt, swapXYEquiv, msInH] using hq⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨some (msInH u), ⟨msInH u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  rw [havg] at hbound
  simp_rw [hBs] at hbound
  exact hbound

/-! ### 4. Theorem 4(b): Data-Only Ordered-Bundle Bound -/

set_option maxHeartbeats 800000 in
/-- **Theorem 4(b) (Data-Only Ordered-Bundle Bound).**
    If `M_1, ..., M_r` are pairwise edge-disjoint, then for the given ordering `(0, ..., r-1)` of
    selectors, `a_X + a_Y ≥ (1 + f) η`, where `f = |{j : B_j ⊄ ⋃_{i < j} B_i}|`. -/
theorem matching_selector_ordered_bundle {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H] {r : ℕ}
    (S : MatchingSelectorStructure X Y H r)
    (hdisj : ∀ (s t : Fin r) (x : X), S.matchings s x = S.matchings t x → s = t)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h) :
    let f : ℕ := (Finset.univ.filter fun j : Fin r =>
      ¬ S.bundles j ⊆ (Finset.univ.filter fun i : Fin r => i < j).biUnion S.bundles).card
    ((1 : ℝ) + (f : ℝ)) * η ≤ avgX h + avgY h := by
  intro f
  let k : ℝ := (Fintype.card X : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hkY : (Fintype.card Y : ℝ) = k := by dsimp only [k]; exact_mod_cast S.card_eq.symm
  let Xall : Finset (X ⊕ Y ⊕ H) := Finset.univ.image msInX
  let Yall : Finset (X ⊕ Y ⊕ H) := Finset.univ.image msInY
  let Xm (x : X) : Finset (X ⊕ Y ⊕ H) := (Finset.univ.erase x).image msInX
  let Ym (y : Y) : Finset (X ⊕ Y ⊕ H) := (Finset.univ.erase y).image msInY
  let Bs (s : Fin r) : Finset (X ⊕ Y ⊕ H) := (S.bundles s).image msInH
  let U (j : Fin r) : Finset (X ⊕ Y ⊕ H) :=
    ((Finset.univ.filter fun i : Fin r => i ≤ j).biUnion S.bundles).image msInH
  let D_at (j s : Fin r) : ℝ :=
    (1 / (2 * k)) * (
      (∑ x : X, condH h {some (msInX x), some (msInY (S.matchings s x))} ((Xm x ∪ U j).image some)) +
      (∑ y : Y, condH h {some (msInY y), some (msInX ((S.matchings s).symm y))} ((Ym y ∪ U j).image some)))
  -- Crucial symmetry: D_at j s is independent of s!
  have hD_indep : ∀ (j s t : Fin r), D_at j s = D_at j t := by
    intro j s t
    have h1 : ∀ (u : Fin r),
        (∑ x : X, condH h {some (msInX x), some (msInY (S.matchings u x))} ((Xm x ∪ U j).image some)) =
        (∑ y : Y, h ({some (msInY y)} ∪ (Xall ∪ U j).image some)) -
        (∑ x : X, h ((Xm x ∪ U j).image some)) := by
      intro u
      have hterm : ∀ x : X,
          condH h {some (msInX x), some (msInY (S.matchings u x))} ((Xm x ∪ U j).image some) =
          h ({some (msInY (S.matchings u x))} ∪ (Xall ∪ U j).image some) - h ((Xm x ∪ U j).image some) := by
        intro x; unfold condH; congr 2
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, true_and, Xm, Xall]
        constructor
        · rintro ((rfl | rfl) | ⟨p, ⟨x', _, rfl⟩ | hpU, rfl⟩)
          · exact Or.inr ⟨msInX x, Or.inl ⟨x, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨msInX x', Or.inl ⟨x', rfl⟩, rfl⟩
          · exact Or.inr ⟨p, Or.inr hpU, rfl⟩
        · rintro (rfl | ⟨p, ⟨x', rfl⟩ | hpU, rfl⟩)
          · exact Or.inl (Or.inr rfl)
          · by_cases hxx : x' = x
            · subst hxx; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨msInX x', Or.inl ⟨x', ⟨hxx, trivial⟩, rfl⟩, rfl⟩
          · exact Or.inr ⟨p, Or.inr hpU, rfl⟩
      rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib]
      congr 1
      exact Fintype.sum_equiv (S.matchings u) _ _ fun _ => rfl
    have h2 : ∀ (u : Fin r),
        (∑ y : Y, condH h {some (msInY y), some (msInX ((S.matchings u).symm y))} ((Ym y ∪ U j).image some)) =
        (∑ x : X, h ({some (msInX x)} ∪ (Yall ∪ U j).image some)) -
        (∑ y : Y, h ((Ym y ∪ U j).image some)) := by
      intro u
      have hterm : ∀ y : Y,
          condH h {some (msInY y), some (msInX ((S.matchings u).symm y))} ((Ym y ∪ U j).image some) =
          h ({some (msInX ((S.matchings u).symm y))} ∪ (Yall ∪ U j).image some) - h ((Ym y ∪ U j).image some) := by
        intro y; unfold condH; congr 2
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, true_and, Ym, Yall]
        constructor
        · rintro ((rfl | rfl) | ⟨p, ⟨y', _, rfl⟩ | hpU, rfl⟩)
          · exact Or.inr ⟨msInY y, Or.inl ⟨y, rfl⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨msInY y', Or.inl ⟨y', rfl⟩, rfl⟩
          · exact Or.inr ⟨p, Or.inr hpU, rfl⟩
        · rintro (rfl | ⟨p, ⟨y', rfl⟩ | hpU, rfl⟩)
          · exact Or.inl (Or.inr rfl)
          · by_cases hyy : y' = y
            · subst hyy; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨msInY y', Or.inl ⟨y', ⟨hyy, trivial⟩, rfl⟩, rfl⟩
          · exact Or.inr ⟨p, Or.inr hpU, rfl⟩
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_sub_distrib]
      congr 1
      exact Fintype.sum_equiv (S.matchings u).symm _ _ fun _ => rfl
    dsimp only [D_at]
    rw [h1 s, h1 t, h2 s, h2 t]
  let s0 : Fin r := ⟨0, S.r_pos⟩
  let D (j : Fin r) : ℝ := D_at j s0
  -- Step 1: a_X + a_Y ≥ D s0 + η
  have hstep0 : D s0 + η ≤ avgX h + avgY h := by
    have hU0 : U s0 = Bs s0 := by
      have hfilt : (Finset.univ.filter fun i : Fin r => i ≤ s0) = {s0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff, s0]; omega
      simp [U, Bs, hfilt]
    have hXside : ∀ x : X,
        condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) + η ≤
          h {some (msInX x)} + h {some (msInY (S.matchings s0 x))} := by
      intro x
      have hunq : ¬ S.toAccessStructure.qualified (Xm x ∪ U s0) := by
        rintro ⟨t, hBt, hMt⟩
        rw [hU0] at hBt
        have hts : S.bundles t ⊆ S.bundles s0 := by
          intro u hu
          have hmem := hBt (Finset.mem_image_of_mem msInH hu)
          simp [Xm, Bs, msInX, msInH] at hmem
          exact hmem
        have hteq := S.bundles_antichain t s0 hts; subst hteq
        rcases hMt x with hx | hy
        · rw [hU0] at hx; simp [Xm, Bs, msInX, msInH] at hx
        · rw [hU0] at hy; simp [Xm, Bs, msInX, msInY, msInH] at hy
      have hqa : S.toAccessStructure.qualified ({msInX x} ∪ (Xm x ∪ U s0)) := by
        refine ⟨s0, hU0 ▸ Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
        by_cases hxx : x' = x
        · subst hxx; left; simp
        · left; exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩)))
      have hqb : S.toAccessStructure.qualified ({msInY (S.matchings s0 x)} ∪ (Xm x ∪ U s0)) := by
        refine ⟨s0, hU0 ▸ Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
        by_cases hxx : x' = x
        · subst hxx; right; simp
        · left; exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩)))
      have hft := hh.four_term hunq hqa hqb
      simp only [Finset.image_singleton] at hft
      have hI_ge : η ≤ condI h {some (msInX x)} {some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) := by
        linarith [hh.polymatroid.condI_nonneg {some (msInX x)} {some (msInY (S.matchings s0 x))}
          (insert none ((Xm x ∪ U s0).image some))]
      have hid : condH h {some (msInX x)} ((Xm x ∪ U s0).image some) +
          condH h {some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) =
          condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) +
          condI h {some (msInX x)} {some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) := by
        unfold condH condI
        have hp : ({some (msInX x)} : Finset (Option (X ⊕ Y ⊕ H))) ∪ {some (msInY (S.matchings s0 x))} =
            {some (msInX x), some (msInY (S.matchings s0 x))} := by ext z; simp
        rw [hp]; ring
      linarith [hh.polymatroid.condH_le {some (msInX x)} ((Xm x ∪ U s0).image some),
        hh.polymatroid.condH_le {some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some)]
    have hYside : ∀ y : Y,
        condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) + η ≤
          h {some (msInY y)} + h {some (msInX ((S.matchings s0).symm y))} := by
      intro y
      have hunq : ¬ S.toAccessStructure.qualified (Ym y ∪ U s0) := by
        rintro ⟨t, hBt, hMt⟩
        rw [hU0] at hBt
        have hts : S.bundles t ⊆ S.bundles s0 := by
          intro u hu
          have hmem := hBt (Finset.mem_image_of_mem msInH hu)
          simp [Ym, Bs, msInY, msInH] at hmem
          exact hmem
        have hteq := S.bundles_antichain t s0 hts; subst hteq
        rcases hMt ((S.matchings s0).symm y) with hx | hy
        · rw [hU0] at hx; simp [Ym, Bs, msInX, msInY, msInH] at hx
        · rw [hU0] at hy; simp [Ym, Bs, msInY, msInH] at hy
      have hqa : S.toAccessStructure.qualified ({msInY y} ∪ (Ym y ∪ U s0)) := by
        refine ⟨s0, hU0 ▸ Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
        by_cases hyy : S.matchings s0 x' = y
        · right; rw [hyy]; simp
        · right; exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩)))
      have hqb : S.toAccessStructure.qualified ({msInX ((S.matchings s0).symm y)} ∪ (Ym y ∪ U s0)) := by
        refine ⟨s0, hU0 ▸ Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
        by_cases hyy : S.matchings s0 x' = y
        · left; have : x' = (S.matchings s0).symm y := (S.matchings s0).eq_symm_apply.mpr hyy
          rw [this]; simp
        · right; exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩)))
      have hft := hh.four_term hunq hqa hqb
      simp only [Finset.image_singleton] at hft
      have hI_ge : η ≤ condI h {some (msInY y)} {some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) := by
        linarith [hh.polymatroid.condI_nonneg {some (msInY y)} {some (msInX ((S.matchings s0).symm y))}
          (insert none ((Ym y ∪ U s0).image some))]
      have hid : condH h {some (msInY y)} ((Ym y ∪ U s0).image some) +
          condH h {some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) =
          condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) +
          condI h {some (msInY y)} {some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) := by
        unfold condH condI
        have hp : ({some (msInY y)} : Finset (Option (X ⊕ Y ⊕ H))) ∪ {some (msInX ((S.matchings s0).symm y))} =
            {some (msInY y), some (msInX ((S.matchings s0).symm y))} := by ext z; simp
        rw [hp]; ring
      linarith [hh.polymatroid.condH_le {some (msInY y)} ((Ym y ∪ U s0).image some),
        hh.polymatroid.condH_le {some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some)]
    have hsumX := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hXside x
    have hsumY := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hYside y
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumX hsumY
    have hpermX : (∑ x : X, h {some (msInY (S.matchings s0 x))}) = ∑ y : Y, h {some (msInY y)} :=
      Fintype.sum_equiv (S.matchings s0) _ _ fun _ => rfl
    have hpermY : (∑ y : Y, h {some (msInX ((S.matchings s0).symm y))}) = ∑ x : X, h {some (msInX x)} :=
      Fintype.sum_equiv (S.matchings s0).symm _ _ fun _ => rfl
    rw [hpermX] at hsumX
    rw [hpermY, hkY] at hsumY
    have hcomb : (∑ x : X, condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some)) +
        (∑ y : Y, condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some)) +
        2 * k * η ≤ 2 * (∑ x : X, h {some (msInX x)}) + 2 * (∑ y : Y, h {some (msInY y)}) := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (2 * k))
    dsimp only [D, D_at, avgX, avgY]
    rw [hkY]
    have hsimp1 : (1 / (2 * k)) *
        ((∑ x : X, condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some)) +
        (∑ y : Y, condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some)) +
        2 * k * η) =
        (1 / (2 * k)) *
        ((∑ x : X, condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some)) +
        (∑ y : Y, condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some))) + η := by
      field_simp [hk_ne]
    have hsimp2 : (1 / (2 * k)) * (2 * (∑ x : X, h {some (msInX x)}) + 2 * (∑ y : Y, h {some (msInY y)})) =
        (∑ x : X, h {some (msInX x)}) / k + (∑ y : Y, h {some (msInY y)}) / k := by
      field_simp [hk_ne]
    linarith
  -- Helper: U (j + 1) = U j ∪ B_{j+1}
  have hU_succ : ∀ (j : Fin r) (hj : j.1 + 1 < r),
      U ⟨j.1 + 1, hj⟩ = U j ∪ Bs ⟨j.1 + 1, hj⟩ := by
    intro j hj
    have hfilt : (Finset.univ.filter fun i : Fin r => i ≤ ⟨j.1 + 1, hj⟩) =
        insert ⟨j.1 + 1, hj⟩ (Finset.univ.filter fun i : Fin r => i ≤ j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]; omega
    simp only [U, Bs, hfilt, Finset.biUnion_insert, Finset.image_union, Finset.union_comm]
  -- Helper: fresh indicator for s = ⟨j + 1, hj⟩
  let fresh (s : Fin r) : Prop :=
    ¬ S.bundles s ⊆ (Finset.univ.filter fun i : Fin r => i < s).biUnion S.bundles
  have hfresh0 : fresh s0 := by
    intro hsub
    have hfilt : (Finset.univ.filter fun i : Fin r => i < s0) = ∅ := by
      ext i; simp [s0, Fin.lt_def]
    rw [hfilt, Finset.biUnion_empty] at hsub
    obtain ⟨u, hu⟩ := S.bundles_nonempty s0
    exact Finset.notMem_empty u (hsub hu)
  -- Step 2: Telescoping step D j - D (j+1) ≥ 1_{fresh (j+1)} * η
  have hteles_step : ∀ (j : Fin r) (hj : j.1 + 1 < r),
      (if fresh ⟨j.1 + 1, hj⟩ then η else 0) ≤ D j - D ⟨j.1 + 1, hj⟩ := by
    intro j hj
    let s : Fin r := ⟨j.1 + 1, hj⟩
    have hDs : D j = D_at j s := hD_indep j s0 s
    have hDs' : D s = D_at s s := hD_indep s s0 s
    rw [hDs, hDs']
    have hUs : U s = U j ∪ Bs s := hU_succ j hj
    have hUlt : (Finset.univ.filter fun i : Fin r => i ≤ j) =
        Finset.univ.filter fun i : Fin r => i < s := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, s]; omega
    have hXdiff : ∀ x : X,
        condH h {some (msInX x), some (msInY (S.matchings s x))} ((Xm x ∪ U j).image some) -
          condH h {some (msInX x), some (msInY (S.matchings s x))} ((Xm x ∪ U s).image some) =
        condI h {some (msInY (S.matchings s x))} ((Bs s).image some) ((Xm x ∪ U j).image some) +
          condI h {some (msInX x)} ((Bs s).image some) (({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some) := by
      intro x
      rw [hUs]
      have h1 : (Xm x ∪ (U j ∪ Bs s)).image some = (Bs s).image some ∪ (Xm x ∪ U j).image some := by
        simp only [Finset.image_union]; ext z; simp only [Finset.mem_union]; tauto
      have h2 : ({some (msInY (S.matchings s x))} : Finset _) ∪ (Bs s).image some ∪ (Xm x ∪ U j).image some =
          (Bs s).image some ∪ ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      have h3 : ({some (msInY (S.matchings s x))} : Finset _) ∪ (Xm x ∪ U j).image some =
          ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]
      have h4 : ({some (msInX x), some (msInY (S.matchings s x))} : Finset _) ∪ (Xm x ∪ U j).image some =
          {some (msInX x)} ∪ ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have h5 : ({some (msInX x), some (msInY (S.matchings s x))} : Finset _) ∪ (Xm x ∪ (U j ∪ Bs s)).image some =
          {some (msInX x)} ∪ (Bs s).image some ∪ ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold condH condI
      rw [h5, h4, h3, h2, h1]; ring
    have hYdiff : ∀ y : Y,
        condH h {some (msInY y), some (msInX ((S.matchings s).symm y))} ((Ym y ∪ U j).image some) -
          condH h {some (msInY y), some (msInX ((S.matchings s).symm y))} ((Ym y ∪ U s).image some) =
        condI h {some (msInX ((S.matchings s).symm y))} ((Bs s).image some) ((Ym y ∪ U j).image some) +
          condI h {some (msInY y)} ((Bs s).image some) (({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some) := by
      intro y
      rw [hUs]
      have h1 : (Ym y ∪ (U j ∪ Bs s)).image some = (Bs s).image some ∪ (Ym y ∪ U j).image some := by
        simp only [Finset.image_union]; ext z; simp only [Finset.mem_union]; tauto
      have h2 : ({some (msInX ((S.matchings s).symm y))} : Finset _) ∪ (Bs s).image some ∪ (Ym y ∪ U j).image some =
          (Bs s).image some ∪ ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      have h3 : ({some (msInX ((S.matchings s).symm y))} : Finset _) ∪ (Ym y ∪ U j).image some =
          ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]
      have h4 : ({some (msInY y), some (msInX ((S.matchings s).symm y))} : Finset _) ∪ (Ym y ∪ U j).image some =
          {some (msInY y)} ∪ ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have h5 : ({some (msInY y), some (msInX ((S.matchings s).symm y))} : Finset _) ∪ (Ym y ∪ (U j ∪ Bs s)).image some =
          {some (msInY y)} ∪ (Bs s).image some ∪ ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some := by
        simp only [Finset.image_union, Finset.image_singleton]; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      unfold condH condI
      rw [h5, h4, h3, h2, h1]; ring
    have hXge : ∀ x : X, (if fresh s then η else 0) ≤
        condH h {some (msInX x), some (msInY (S.matchings s x))} ((Xm x ∪ U j).image some) -
          condH h {some (msInX x), some (msInY (S.matchings s x))} ((Xm x ∪ U s).image some) := by
      intro x; rw [hXdiff x]
      have h1 := hh.polymatroid.condI_nonneg {some (msInY (S.matchings s x))} ((Bs s).image some) ((Xm x ∪ U j).image some)
      by_cases hfr : fresh s
      · simp only [hfr, ↓reduceIte]
        have hunq : ¬ S.toAccessStructure.qualified ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)) := by
          rintro ⟨t, hBt, hMt⟩
          -- Only M_s is covered by X_{-x} ∪ {y_s}
          have hts : t = s := by
            rcases hMt x with hx | hy
            · simp [Xm, U, msInX, msInY, msInH] at hx
            · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Xm, U, msInX, msInY, msInH] at hy
              rcases hy with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · exact hdisj t s x (Sum.inl.inj (Sum.inr.inj h))
              · cases h
              · cases h
          subst hts
          apply hfr; intro u hu
          have hmem := hBt (Finset.mem_image_of_mem msInH hu)
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Xm, U, msInX, msInY, msInH] at hmem
          rcases hmem with h | ⟨_, _, h⟩ | ⟨v, hv, h⟩
          · cases h
          · cases h
          · rw [← hUlt]; exact (Sum.inr.inj (Sum.inr.inj h)) ▸ hv
        have hqa : S.toAccessStructure.qualified ({msInX x} ∪ ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j))) := by
          refine ⟨s0, ?_, fun x' => ?_⟩
          · intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image_of_mem msInH (Finset.mem_biUnion.mpr ⟨s0,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, hu⟩)
          · by_cases hxx : x' = x
            · subst hxx; left; simp
            · left; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩))))
        have hqb : S.toAccessStructure.qualified (Bs s ∪ ({msInY (S.matchings s x)} ∪ (Xm x ∪ U j))) := by
          refine ⟨s, Finset.subset_union_left, fun x' => ?_⟩
          by_cases hxx : x' = x
          · subst hxx; right; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          · left; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩))))
        have hft := hh.four_term hunq hqa hqb
        simp only [Finset.image_singleton] at hft
        linarith [hh.polymatroid.condI_nonneg {some (msInX x)} ((Bs s).image some)
          (insert none (({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some))]
      · simp only [hfr, ↓reduceIte]
        linarith [hh.polymatroid.condI_nonneg {some (msInX x)} ((Bs s).image some)
          (({msInY (S.matchings s x)} ∪ (Xm x ∪ U j)).image some)]
    have hYge : ∀ y : Y, (if fresh s then η else 0) ≤
        condH h {some (msInY y), some (msInX ((S.matchings s).symm y))} ((Ym y ∪ U j).image some) -
          condH h {some (msInY y), some (msInX ((S.matchings s).symm y))} ((Ym y ∪ U s).image some) := by
      intro y; rw [hYdiff y]
      have h1 := hh.polymatroid.condI_nonneg {some (msInX ((S.matchings s).symm y))} ((Bs s).image some) ((Ym y ∪ U j).image some)
      by_cases hfr : fresh s
      · simp only [hfr, ↓reduceIte]
        have hunq : ¬ S.toAccessStructure.qualified ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)) := by
          rintro ⟨t, hBt, hMt⟩
          have hts : t = s := by
            rcases hMt ((S.matchings t).symm y) with hx | hy
            · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Ym, U, msInX, msInY, msInH] at hx
              rcases hx with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
              · have heq : (S.matchings t).symm y = (S.matchings s).symm y := Sum.inl.inj h
                have hmy : S.matchings t ((S.matchings s).symm y) = y := by rw [← heq, Equiv.apply_symm_apply]
                exact hdisj t s ((S.matchings s).symm y) (hmy.trans (Equiv.apply_symm_apply _ _).symm)
              · cases h
              · cases h
            · simp [Ym, U, msInX, msInY, msInH] at hy
          subst hts
          apply hfr; intro u hu
          have hmem := hBt (Finset.mem_image_of_mem msInH hu)
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Ym, U, msInX, msInY, msInH] at hmem
          rcases hmem with h | ⟨_, _, h⟩ | ⟨v, hv, h⟩
          · cases h
          · cases h
          · rw [← hUlt]; exact (Sum.inr.inj (Sum.inr.inj h)) ▸ hv
        have hqa : S.toAccessStructure.qualified ({msInY y} ∪ ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j))) := by
          refine ⟨s0, ?_, fun x' => ?_⟩
          · intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image_of_mem msInH (Finset.mem_biUnion.mpr ⟨s0,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, hu⟩)
          · by_cases hyy : S.matchings s0 x' = y
            · right; rw [hyy]; simp
            · right; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩))))
        have hqb : S.toAccessStructure.qualified (Bs s ∪ ({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j))) := by
          refine ⟨s, Finset.subset_union_left, fun x' => ?_⟩
          by_cases hyy : S.matchings s x' = y
          · left; have : x' = (S.matchings s).symm y := (S.matchings s).eq_symm_apply.mpr hyy
            rw [this]; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          · right; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩))))
        have hft := hh.four_term hunq hqa hqb
        simp only [Finset.image_singleton] at hft
        linarith [hh.polymatroid.condI_nonneg {some (msInY y)} ((Bs s).image some)
          (insert none (({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some))]
      · simp only [hfr, ↓reduceIte]
        linarith [hh.polymatroid.condI_nonneg {some (msInY y)} ((Bs s).image some)
          (({msInX ((S.matchings s).symm y)} ∪ (Ym y ∪ U j)).image some)]
    have hsumX := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hXge x
    have hsumY := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hYge y
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumX hsumY
    rw [hkY] at hsumY
    dsimp only [D_at]
    have hcomb := add_le_add hsumX hsumY
    have hdiv := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / (2 * k))
    have hlhs : (1 / (2 * k)) * (k * (if fresh s then η else 0) + k * (if fresh s then η else 0)) =
        if fresh s then η else 0 := by field_simp [hk_ne]; ring
    linarith
  -- Step 3: Base case r = 1 vs r ≥ 2
  by_cases hr1 : r = 1
  · -- r = 1: D s0 ≥ η, and f = 1
    have hf1 : f = 1 := by
      have hfilt : (Finset.univ.filter fun j : Fin r => fresh j) = {s0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hjeq : j = s0 := Fin.ext (by omega)
        subst hjeq; simp [hfresh0]
      exact congrArg Finset.card hfilt
    have hD0_ge : η ≤ D s0 := by
      have hX1 : ∀ x : X, η ≤ condH h {some (msInX x), some (msInY (S.matchings s0 x))} ((Xm x ∪ U s0).image some) := by
        intro x
        have hunq : ¬ S.toAccessStructure.qualified (Xm x ∪ U s0) := by
          rintro ⟨t, _, hMt⟩
          have hteq : t = s0 := Fin.ext (by omega)
          subst hteq
          rcases hMt x with hx | hy
          · simp [Xm, U, msInX, msInY, msInH] at hx
          · simp [Xm, U, msInX, msInY, msInH] at hy
        have hqual : S.toAccessStructure.qualified ({msInX x, msInY (S.matchings s0 x)} ∪ (Xm x ∪ U s0)) := by
          refine ⟨s0, ?_, fun x' => ?_⟩
          · intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem msInH
              (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hu⟩)))
          · by_cases hxx : x' = x
            · subst hxx; left; simp
            · left; exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩)))
        have hce := hh.condH_eq_add_eta hunq hqual
        have him : ({msInX x, msInY (S.matchings s0 x)} : Finset (X ⊕ Y ⊕ H)).image some =
            {some (msInX x), some (msInY (S.matchings s0 x))} := by simp
        rw [him] at hce
        linarith [hh.polymatroid.condH_nonneg {some (msInX x), some (msInY (S.matchings s0 x))}
          (insert none ((Xm x ∪ U s0).image some))]
      have hY1 : ∀ y : Y, η ≤ condH h {some (msInY y), some (msInX ((S.matchings s0).symm y))} ((Ym y ∪ U s0).image some) := by
        intro y
        have hunq : ¬ S.toAccessStructure.qualified (Ym y ∪ U s0) := by
          rintro ⟨t, _, hMt⟩
          have hteq : t = s0 := Fin.ext (by omega)
          subst hteq
          rcases hMt ((S.matchings s0).symm y) with hx | hy
          · simp [Ym, U, msInX, msInY, msInH] at hx
          · simp [Ym, U, msInX, msInY, msInH] at hy
        have hqual : S.toAccessStructure.qualified ({msInY y, msInX ((S.matchings s0).symm y)} ∪ (Ym y ∪ U s0)) := by
          refine ⟨s0, ?_, fun x' => ?_⟩
          · intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem msInH
              (Finset.mem_biUnion.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hu⟩)))
          · by_cases hyy : S.matchings s0 x' = y
            · right; rw [hyy]; simp
            · right; exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩)))
        have hce := hh.condH_eq_add_eta hunq hqual
        have him : ({msInY y, msInX ((S.matchings s0).symm y)} : Finset (X ⊕ Y ⊕ H)).image some =
            {some (msInY y), some (msInX ((S.matchings s0).symm y))} := by simp
        rw [him] at hce
        linarith [hh.polymatroid.condH_nonneg {some (msInY y), some (msInX ((S.matchings s0).symm y))}
          (insert none ((Ym y ∪ U s0).image some))]
      have hsumX := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hX1 x
      have hsumY := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hY1 y
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumX hsumY
      rw [hkY] at hsumY
      have hdiv := mul_le_mul_of_nonneg_left (add_le_add hsumX hsumY) (by positivity : (0 : ℝ) ≤ 1 / (2 * k))
      dsimp only [D, D_at]
      have hlhs : (1 / (2 * k)) * (k * η + k * η) = η := by field_simp [hk_ne]; ring
      linarith
    rw [hf1]; push_cast; linarith
  · -- r ≥ 2: telescope from j = 0 to r - 2, then evaluate D (r - 2) at s_last = r - 1
    have hr2 : 2 ≤ r := by have := S.r_pos; omega
    let jlast : Fin r := ⟨r - 2, by omega⟩
    let slast : Fin r := ⟨r - 1, by omega⟩
    have hDlast : η + (if fresh slast then η else 0) ≤ D jlast := by
      dsimp only [D]
      rw [hD_indep jlast s0 slast]
      have hUlt : (Finset.univ.filter fun i : Fin r => i ≤ jlast) =
          Finset.univ.filter fun i : Fin r => i < slast := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, jlast, slast]; omega
      have hXlast : ∀ x : X, η + (if fresh slast then η else 0) ≤
          condH h {some (msInX x), some (msInY (S.matchings slast x))} ((Xm x ∪ U jlast).image some) := by
        intro x
        have hsplit : condH h {some (msInX x), some (msInY (S.matchings slast x))} ((Xm x ∪ U jlast).image some) =
            condH h {some (msInY (S.matchings slast x))} ((Xm x ∪ U jlast).image some) +
            condH h {some (msInX x)} (({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)).image some) := by
          unfold condH
          have h1 : ({some (msInY (S.matchings slast x))} : Finset _) ∪ (Xm x ∪ U jlast).image some =
              ({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)).image some := by
            simp only [Finset.image_union, Finset.image_singleton]
          have h2 : ({some (msInX x), some (msInY (S.matchings slast x))} : Finset _) ∪ (Xm x ∪ U jlast).image some =
              {some (msInX x)} ∪ ({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)).image some := by
            simp only [Finset.image_union, Finset.image_singleton]
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [h1, h2]; ring
        rw [hsplit]
        -- First term ≥ H(y_r | X_{-x}, U_r) ≥ η
        have h1 : η ≤ condH h {some (msInY (S.matchings slast x))} ((Xm x ∪ U jlast).image some) := by
          have hsub : (Xm x ∪ U jlast).image some ⊆ (Xm x ∪ U slast).image some := by
            refine Finset.image_subset_image (Finset.union_subset_union_right ?_)
            refine Finset.image_subset_image (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jlast, slast] at hi ⊢; omega
          have hanti := hh.polymatroid.condH_anti {some (msInY (S.matchings slast x))} hsub
          have hunq : ¬ S.toAccessStructure.qualified (Xm x ∪ U slast) := by
            rintro ⟨t, _, hMt⟩
            rcases hMt x with hx | hy
            · simp [Xm, U, msInX, msInY, msInH] at hx
            · simp [Xm, U, msInX, msInY, msInH] at hy
          have hqual : S.toAccessStructure.qualified ({msInY (S.matchings slast x)} ∪ (Xm x ∪ U slast)) := by
            refine ⟨slast, ?_, fun x' => ?_⟩
            · intro p hp
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem msInH
                (Finset.mem_biUnion.mpr ⟨slast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hu⟩)))
            · by_cases hxx : x' = x
              · subst hxx; right; simp
              · left; exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩)))
          have hce := hh.condH_eq_add_eta hunq hqual
          simp only [Finset.image_singleton] at hce
          linarith [hh.polymatroid.condH_nonneg {some (msInY (S.matchings slast x))} (insert none ((Xm x ∪ U slast).image some))]
        -- Second term ≥ 1_{fresh slast} * η
        have h2 : (if fresh slast then η else 0) ≤
            condH h {some (msInX x)} (({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)).image some) := by
          by_cases hfr : fresh slast
          · simp only [hfr, ↓reduceIte]
            have hunq : ¬ S.toAccessStructure.qualified ({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)) := by
              rintro ⟨t, hBt, hMt⟩
              have hts : t = slast := by
                rcases hMt x with hx | hy
                · simp [Xm, U, msInX, msInY, msInH] at hx
                · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Xm, U, msInX, msInY, msInH] at hy
                  rcases hy with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
                  · exact hdisj t slast x (Sum.inl.inj (Sum.inr.inj h))
                  · cases h
                  · cases h
              subst hts
              apply hfr; intro u hu
              have hmem := hBt (Finset.mem_image_of_mem msInH hu)
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Xm, U, msInX, msInY, msInH] at hmem
              rcases hmem with h | ⟨_, _, h⟩ | ⟨v, hv, h⟩
              · cases h
              · cases h
              · rw [← hUlt]; exact (Sum.inr.inj (Sum.inr.inj h)) ▸ hv
            have hqual : S.toAccessStructure.qualified ({msInX x} ∪ ({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast))) := by
              refine ⟨s0, ?_, fun x' => ?_⟩
              · intro p hp
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem msInH (Finset.mem_biUnion.mpr ⟨s0,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, hu⟩))))
              · by_cases hxx : x' = x
                · subst hxx; left; simp
                · left; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩))))
            have hce := hh.condH_eq_add_eta hunq hqual
            simp only [Finset.image_singleton] at hce
            linarith [hh.polymatroid.condH_nonneg {some (msInX x)}
              (insert none (({msInY (S.matchings slast x)} ∪ (Xm x ∪ U jlast)).image some))]
          · simp only [hfr, ↓reduceIte]
            exact hh.polymatroid.condH_nonneg _ _
        linarith
      have hYlast : ∀ y : Y, η + (if fresh slast then η else 0) ≤
          condH h {some (msInY y), some (msInX ((S.matchings slast).symm y))} ((Ym y ∪ U jlast).image some) := by
        intro y
        have hsplit : condH h {some (msInY y), some (msInX ((S.matchings slast).symm y))} ((Ym y ∪ U jlast).image some) =
            condH h {some (msInX ((S.matchings slast).symm y))} ((Ym y ∪ U jlast).image some) +
            condH h {some (msInY y)} (({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)).image some) := by
          unfold condH
          have h1 : ({some (msInX ((S.matchings slast).symm y))} : Finset _) ∪ (Ym y ∪ U jlast).image some =
              ({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)).image some := by
            simp only [Finset.image_union, Finset.image_singleton]
          have h2 : ({some (msInY y), some (msInX ((S.matchings slast).symm y))} : Finset _) ∪ (Ym y ∪ U jlast).image some =
              {some (msInY y)} ∪ ({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)).image some := by
            simp only [Finset.image_union, Finset.image_singleton]
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [h1, h2]; ring
        rw [hsplit]
        have h1 : η ≤ condH h {some (msInX ((S.matchings slast).symm y))} ((Ym y ∪ U jlast).image some) := by
          have hsub : (Ym y ∪ U jlast).image some ⊆ (Ym y ∪ U slast).image some := by
            refine Finset.image_subset_image (Finset.union_subset_union_right ?_)
            refine Finset.image_subset_image (Finset.biUnion_subset_biUnion_of_subset_left _ ?_)
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jlast, slast] at hi ⊢; omega
          have hanti := hh.polymatroid.condH_anti {some (msInX ((S.matchings slast).symm y))} hsub
          have hunq : ¬ S.toAccessStructure.qualified (Ym y ∪ U slast) := by
            rintro ⟨t, _, hMt⟩
            rcases hMt ((S.matchings t).symm y) with hx | hy
            · simp [Ym, U, msInX, msInY, msInH] at hx
            · simp [Ym, U, msInX, msInY, msInH] at hy
          have hqual : S.toAccessStructure.qualified ({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U slast)) := by
            refine ⟨slast, ?_, fun x' => ?_⟩
            · intro p hp
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem msInH
                (Finset.mem_biUnion.mpr ⟨slast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, hu⟩)))
            · by_cases hyy : S.matchings slast x' = y
              · left; have : x' = (S.matchings slast).symm y := (S.matchings slast).eq_symm_apply.mpr hyy
                rw [this]; simp
              · right; exact Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩)))
          have hce := hh.condH_eq_add_eta hunq hqual
          simp only [Finset.image_singleton] at hce
          linarith [hh.polymatroid.condH_nonneg {some (msInX ((S.matchings slast).symm y))} (insert none ((Ym y ∪ U slast).image some))]
        have h2 : (if fresh slast then η else 0) ≤
            condH h {some (msInY y)} (({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)).image some) := by
          by_cases hfr : fresh slast
          · simp only [hfr, ↓reduceIte]
            have hunq : ¬ S.toAccessStructure.qualified ({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)) := by
              rintro ⟨t, hBt, hMt⟩
              have hts : t = slast := by
                rcases hMt ((S.matchings t).symm y) with hx | hy
                · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Ym, U, msInX, msInY, msInH] at hx
                  rcases hx with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
                  · have heq : (S.matchings t).symm y = (S.matchings slast).symm y := Sum.inl.inj h
                    have hmy : S.matchings t ((S.matchings slast).symm y) = y := by rw [← heq, Equiv.apply_symm_apply]
                    exact hdisj t slast ((S.matchings slast).symm y) (hmy.trans (Equiv.apply_symm_apply _ _).symm)
                  · cases h
                  · cases h
                · simp [Ym, U, msInX, msInY, msInH] at hy
              subst hts
              apply hfr; intro u hu
              have hmem := hBt (Finset.mem_image_of_mem msInH hu)
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Ym, U, msInX, msInY, msInH] at hmem
              rcases hmem with h | ⟨_, _, h⟩ | ⟨v, hv, h⟩
              · cases h
              · cases h
              · rw [← hUlt]; exact (Sum.inr.inj (Sum.inr.inj h)) ▸ hv
            have hqual : S.toAccessStructure.qualified ({msInY y} ∪ ({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast))) := by
              refine ⟨s0, ?_, fun x' => ?_⟩
              · intro p hp
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem msInH (Finset.mem_biUnion.mpr ⟨s0,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, hu⟩))))
              · by_cases hyy : S.matchings s0 x' = y
                · right; rw [hyy]; simp
                · right; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image_of_mem msInY (Finset.mem_erase.mpr ⟨hyy, Finset.mem_univ _⟩))))
            have hce := hh.condH_eq_add_eta hunq hqual
            simp only [Finset.image_singleton] at hce
            linarith [hh.polymatroid.condH_nonneg {some (msInY y)}
              (insert none (({msInX ((S.matchings slast).symm y)} ∪ (Ym y ∪ U jlast)).image some))]
          · simp only [hfr, ↓reduceIte]
            exact hh.polymatroid.condH_nonneg _ _
        linarith
      have hsumX := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hXlast x
      have hsumY := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hYlast y
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsumX hsumY
      rw [hkY] at hsumY
      have hdiv := mul_le_mul_of_nonneg_left (add_le_add hsumX hsumY) (by positivity : (0 : ℝ) ≤ 1 / (2 * k))
      dsimp only [D_at]
      have hlhs : (1 / (2 * k)) * (k * (η + if fresh slast then η else 0) + k * (η + if fresh slast then η else 0)) =
          η + if fresh slast then η else 0 := by field_simp [hk_ne]; ring
      linarith
    -- Sum telescoping steps from 0 to r - 2
    have hteles_sum : ∀ (m : ℕ) (hm : m < r),
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ m),
          if fresh j then η else 0) ≤ D s0 - D ⟨m, hm⟩ := by
      intro m hm
      induction m with
      | zero =>
        have hfilt : (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ 0) = ∅ := by
          ext j; simp; omega
        rw [hfilt, Finset.sum_empty]
        change (0 : ℝ) ≤ D s0 - D s0
        linarith
      | succ m ih =>
        have hm' : m < r := Nat.lt_of_succ_lt hm
        have hfilt : (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnotmem : (⟨m + 1, hm⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
        linarith [ih hm', hteles_step ⟨m, hm'⟩ hm]
    have hts := hteles_sum (r - 2) (by omega)
    have hf_sum : (f : ℝ) * η =
        η + (∑ j ∈ Finset.univ.filter (fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ r - 2),
          if fresh j then η else 0) + (if fresh slast then η else 0) := by
      have h1 : (f : ℝ) * η = ∑ j ∈ (Finset.univ : Finset (Fin r)), if fresh j then η else 0 := by
        simp only [f, fresh, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have hpart : (Finset.univ : Finset (Fin r)) =
          insert s0 (insert slast (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ r - 2)) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff, s0, slast]; have := j.2; omega
      have h0not : s0 ∉ insert slast (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ r - 2) := by
        rintro h
        rw [Finset.mem_insert, Finset.mem_filter] at h
        rcases h with h1 | ⟨_, h2, _⟩
        · have := congrArg Fin.val h1; dsimp only [s0, slast] at this; omega
        · dsimp only [s0] at h2; omega
      have hlastnot : slast ∉ Finset.univ.filter (fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ r - 2) := by
        rintro h
        rw [Finset.mem_filter] at h
        have hle := h.2.2
        dsimp only [slast] at hle
        omega
      have hsum_eq : (∑ j ∈ (Finset.univ : Finset (Fin r)), if fresh j then η else 0) =
          ∑ j ∈ insert s0 (insert slast (Finset.univ.filter fun j : Fin r => 1 ≤ j.1 ∧ j.1 ≤ r - 2)),
            if fresh j then η else 0 := Finset.sum_congr hpart fun _ _ => rfl
      rw [hsum_eq, Finset.sum_insert h0not, Finset.sum_insert hlastnot]
      simp only [hfresh0, ↓reduceIte]; ring
    linarith

/-! ### 5. Corollary 2: Total-Share Improvement, Helper Trade-off, Compression, Affine Matchings -/

/-- **Corollary 2(1) (50% sharper total-share lower bound).**
    For `r` edge-disjoint perfect matchings on `K_{k,k}` with `r` singleton helpers (`1 ≤ r ≤ k`),
    every `Γ`-polymatroid satisfies `∑_{p} H(p) ≥ (k + r / 2)(r + 1) η`. -/
theorem total_share_improvement {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {r : ℕ}
    (S : MatchingSelectorStructure X Y (Fin r) r)
    (hdisj : ∀ (s t : Fin r) (x : X), S.matchings s x = S.matchings t x → s = t)
    (hsing : ∀ s : Fin r, S.bundles s = {s})
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ Fin r)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h) :
    ((Fintype.card X : ℝ) + (r : ℝ) / 2) * ((r : ℝ) + 1) * η ≤
      (∑ x : X, h {some (msInX x)}) + (∑ y : Y, h {some (msInY y)}) +
        (∑ s : Fin r, h {some (msInH s)}) := by
  have hr_le_k : r ≤ Fintype.card X := by
    obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.mp (by have := S.k_pos; omega)
    have hinj : Function.Injective (fun s : Fin r => S.matchings s x₀) :=
      fun s t heq => hdisj s t x₀ heq
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, ← S.card_eq] at this
    exact this
  have hpack : ∀ (x : X) (y : Y), (∑ s : Fin r, if S.matchings s x = y then (1 : ℝ) else 0) ≤ 1 := by
    intro x y
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun s : Fin r => S.matchings s x = y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      exact hdisj s t x (hs.trans ht.symm)
    exact_mod_cast hcard
  have hL : (∑ _s : Fin r, (1 : ℝ)) = (r : ℝ) := by simp
  have hL_pos : (0 : ℝ) < ∑ _s : Fin r, (1 : ℝ) := by rw [hL]; exact Nat.cast_pos.mpr S.r_pos
  have h4a := matching_selector_fractional_packing S hh (fun _ => 1) (fun _ => zero_le_one) hpack hL_pos
  have h4b := matching_selector_ordered_bundle S hdisj hh
  have hf_eq : (Finset.univ.filter fun j : Fin r =>
      ¬ S.bundles j ⊆ (Finset.univ.filter fun i : Fin r => i < j).biUnion S.bundles).card = r := by
    have hall : (Finset.univ.filter fun j : Fin r =>
        ¬ S.bundles j ⊆ (Finset.univ.filter fun i : Fin r => i < j).biUnion S.bundles) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hsub
      have hj : j ∈ (Finset.univ.filter fun i : Fin r => i < j).biUnion S.bundles :=
        hsub (by rw [hsing j]; exact Finset.mem_singleton_self j)
      rw [Finset.mem_biUnion] at hj
      obtain ⟨i, hi, hji⟩ := hj
      rw [hsing i, Finset.mem_singleton] at hji
      rw [Finset.mem_filter] at hi
      exact lt_irrefl i (hji ▸ hi.2)
    rw [hall, Finset.card_univ, Fintype.card_fin]
  dsimp only at h4a h4b
  rw [hL] at h4a
  rw [hf_eq] at h4b
  have hBsum : (∑ s : Fin r, (1 / (r : ℝ)) * h (((S.bundles s).image msInH).image some)) =
      (∑ s : Fin r, h {some (msInH s)}) / (r : ℝ) := by
    simp only [hsing, Finset.image_singleton]
    rw [← Finset.mul_sum]; ring
  rw [hBsum] at h4a
  let k : ℝ := (Fintype.card X : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr S.r_pos
  have hk_ge_r : (r : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hr_le_k
  have hkY : (Fintype.card Y : ℝ) = k := by dsimp only [k]; exact_mod_cast S.card_eq.symm
  let d := avgX h + avgY h
  let b := (∑ s : Fin r, h {some (msInH s)}) / (r : ℝ)
  have hd_ge : ((r : ℝ) + 1) * η ≤ d := by linarith
  have hdb_ge : 2 * ((r : ℝ) + 1) * η ≤ d + 2 * b := by linarith [h4a.1, h4a.2]
  have hsum_eq : (∑ x : X, h {some (msInX x)}) + (∑ y : Y, h {some (msInY y)}) +
      (∑ s : Fin r, h {some (msInH s)}) = k * d + (r : ℝ) * b := by
    have hk_ne' : (Fintype.card X : ℝ) ≠ 0 := ne_of_gt hk_pos
    simp only [d, b, avgX, avgY, hkY]
    dsimp only [k]
    field_simp [hk_ne', ne_of_gt hr_pos]
  rw [hsum_eq]
  have hcomb : k * d + (r : ℝ) * b = (k - (r : ℝ) / 2) * d + ((r : ℝ) / 2) * (d + 2 * b) := by ring
  rw [hcomb]
  have h1 := mul_le_mul_of_nonneg_left hd_ge (by linarith : 0 ≤ k - (r : ℝ) / 2)
  have h2 := mul_le_mul_of_nonneg_left hdb_ge (by positivity : 0 ≤ (r : ℝ) / 2)
  linarith

/-- **Corollary 2(1), full factorization (`r = k`, `n = 3k`).** -/
theorem total_share_full_factorization {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : MatchingSelectorStructure X Y (Fin (Fintype.card X)) (Fintype.card X))
    (hdisj : ∀ (s t : Fin (Fintype.card X)) (x : X), S.matchings s x = S.matchings t x → s = t)
    (hsing : ∀ s : Fin (Fintype.card X), S.bundles s = {s})
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ Fin (Fintype.card X))) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h) :
    (3 / 2 : ℝ) * (Fintype.card X : ℝ) * ((Fintype.card X : ℝ) + 1) * η ≤
      (∑ x : X, h {some (msInX x)}) + (∑ y : Y, h {some (msInY y)}) +
        (∑ s : Fin (Fintype.card X), h {some (msInH s)}) := by
  have h1 := total_share_improvement S hdisj hsing hh
  linarith

/-- **Corollary 2(2) (Helper-inflation trade-off).**
    If average helper entropy `≤ β η`, then some data share `p ∈ X ∪ Y` has `H(p) ≥ (r + 1 - β) η`. -/
theorem helper_inflation_tradeoff {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {r : ℕ}
    (S : MatchingSelectorStructure X Y (Fin r) r)
    (hdisj : ∀ (s t : Fin r) (x : X), S.matchings s x = S.matchings t x → s = t)
    (hsing : ∀ s : Fin r, S.bundles s = {s})
    {η β : ℝ} {h : Finset (Option (X ⊕ Y ⊕ Fin r)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h)
    (hbeta : (∑ s : Fin r, h {some (msInH s)}) / (r : ℝ) ≤ β * η) :
    ∃ p : X ⊕ Y, ((r : ℝ) + 1 - β) * η ≤
      h {some (p.elim msInX msInY)} := by
  have hpack : ∀ (x : X) (y : Y), (∑ s : Fin r, if S.matchings s x = y then (1 : ℝ) else 0) ≤ 1 := by
    intro x y; rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun s : Fin r => S.matchings s x = y).card ≤ 1 := by
      rw [Finset.card_le_one]; intro s hs t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      exact hdisj s t x (hs.trans ht.symm)
    exact_mod_cast hcard
  have hL : (∑ _s : Fin r, (1 : ℝ)) = (r : ℝ) := by simp
  have hL_pos : (0 : ℝ) < ∑ _s : Fin r, (1 : ℝ) := by rw [hL]; exact Nat.cast_pos.mpr S.r_pos
  have h4a := (matching_selector_fractional_packing S hh (fun _ => 1) (fun _ => zero_le_one) hpack hL_pos).1
  dsimp only at h4a; rw [hL] at h4a
  have hBsum : (∑ s : Fin r, (1 / (r : ℝ)) * h (((S.bundles s).image msInH).image some)) =
      (∑ s : Fin r, h {some (msInH s)}) / (r : ℝ) := by
    simp only [hsing, Finset.image_singleton]
    rw [← Finset.mul_sum]; ring
  rw [hBsum] at h4a
  have havg : ((r : ℝ) + 1 - β) * η ≤ avgX h := by linarith
  by_contra hall
  push_neg at hall
  have hk_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have hsum_lt : (∑ x : X, h {some (msInX x)}) < (Fintype.card X : ℝ) * (((r : ℝ) + 1 - β) * η) := by
    have hne : (Finset.univ : Finset X).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; have := S.k_pos; omega)
    calc (∑ x : X, h {some (msInX x)})
        < ∑ _x : X, (((r : ℝ) + 1 - β) * η) :=
          Finset.sum_lt_sum_of_nonempty hne fun x _ => hall (Sum.inl x)
      _ = (Fintype.card X : ℝ) * (((r : ℝ) + 1 - β) * η) := by simp
  have : avgX h < ((r : ℝ) + 1 - β) * η := by
    unfold avgX; exact (div_lt_iff₀ hk_pos).mpr (by linarith)
  linarith

/-- **Corollary 2(3) (Antichain helper compression).**
    With `k` edge-disjoint matchings and pair bundles (`|B_s| = 2`), every `Γ`-polymatroid has
    a participant with `3 * H(p) ≥ (k + 1) η`. -/
theorem antichain_helper_compression {X Y H : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H]
    (S : MatchingSelectorStructure X Y H (Fintype.card X))
    (hdisj : ∀ (s t : Fin (Fintype.card X)) (x : X), S.matchings s x = S.matchings t x → s = t)
    (hpair : ∀ s : Fin (Fintype.card X), (S.bundles s).card = 2)
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ H)) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h) :
    ∃ p : X ⊕ Y ⊕ H, (((Fintype.card X : ℝ) + 1) / 3) * η ≤ h {some p} := by
  have hpack : ∀ (x : X) (y : Y),
      (∑ s : Fin (Fintype.card X), if S.matchings s x = y then (1 : ℝ) else 0) ≤ 1 := by
    intro x y; rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun s : Fin (Fintype.card X) => S.matchings s x = y).card ≤ 1 := by
      rw [Finset.card_le_one]; intro s hs t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      exact hdisj s t x (hs.trans ht.symm)
    exact_mod_cast hcard
  have hL : (∑ _s : Fin (Fintype.card X), (1 : ℝ)) = (Fintype.card X : ℝ) := by simp
  have hL_pos : (0 : ℝ) < ∑ _s : Fin (Fintype.card X), (1 : ℝ) := by
    rw [hL]; exact Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have h4a := (matching_selector_fractional_packing S hh (fun _ => 1) (fun _ => zero_le_one) hpack hL_pos).1
  dsimp only at h4a; rw [hL] at h4a
  by_contra hall
  push_neg at hall
  set M := (((Fintype.card X : ℝ) + 1) / 3) * η
  have hk_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have havg_lt : avgX h < M := by
    have hne : (Finset.univ : Finset X).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; have := S.k_pos; omega)
    unfold avgX; rw [div_lt_iff₀ hk_pos]
    calc (∑ x : X, h {some (msInX x)}) < ∑ _x : X, M :=
          Finset.sum_lt_sum_of_nonempty hne fun x _ => hall (msInX x)
      _ = M * (Fintype.card X : ℝ) := by simp [mul_comm]
  have hB_le : ∀ s : Fin (Fintype.card X),
      h (((S.bundles s).image msInH).image some) ≤ 2 * M := by
    intro s
    have hsub := hh.polymatroid.subadd_finset (((S.bundles s).image msInH).image some)
    have hcard : (((S.bundles s).image (msInH (X := X) (Y := Y))).image some).card = 2 := by
      rw [Finset.card_image_of_injective _ (Option.some_injective (X ⊕ Y ⊕ H)),
        Finset.card_image_of_injective _ (fun _ _ (h : msInH (X := X) (Y := Y) _ = msInH _) =>
          Sum.inr.inj (Sum.inr.inj h)), hpair s]
    have hterm : ∀ z ∈ (((S.bundles s).image msInH).image some), h {z} ≤ M := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      exact le_of_lt (hall p)
    calc h (((S.bundles s).image msInH).image some)
        ≤ ∑ z ∈ (((S.bundles s).image msInH).image some), h {z} := hsub
      _ ≤ ∑ _z ∈ (((S.bundles s).image msInH).image some), M := Finset.sum_le_sum hterm
      _ = 2 * M := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hBsum_le : (∑ s : Fin (Fintype.card X),
      (1 / (Fintype.card X : ℝ)) * h (((S.bundles s).image msInH).image some)) ≤ 2 * M := by
    calc (∑ s : Fin (Fintype.card X), (1 / (Fintype.card X : ℝ)) * h (((S.bundles s).image msInH).image some))
        ≤ ∑ _s : Fin (Fintype.card X), (1 / (Fintype.card X : ℝ)) * (2 * M) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hB_le s) (by positivity)
      _ = 2 * M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hk_pos]
  have h3M : 3 * M = (1 + (Fintype.card X : ℝ)) * η := by dsimp only [M]; ring
  linarith

/-- **Corollary 2(4) (Overlapping affine matchings over `F_q`, `q ≥ 3`).**
    The `(3q - 1)`-participant affine-matching structure `M_s(x) = s x + s^2` (`s ∈ Fˣ`)
    has `M_s ∩ M_t ≠ ∅` for all `s ≠ t`, edge multiplicity `≤ 2`, and `max_p H(p) ≥ (q + 1)/4 * η`. -/
noncomputable def affineMatchingStructure (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) :
    MatchingSelectorStructure F F Fˣ (Fintype.card Fˣ) where
  card_eq := rfl
  k_pos := by omega
  r_pos := by
    have : (1 : Fˣ) ∈ (Finset.univ : Finset Fˣ) := Finset.mem_univ 1
    exact Finset.card_pos.mpr ⟨1, this⟩
  matchings s :=
    let u : Fˣ := (Fintype.equivFin Fˣ).symm s
    { toFun := fun x => u.1 * x + u.1 ^ 2
      invFun := fun y => u.1⁻¹ * (y - u.1 ^ 2)
      left_inv := fun x => by
        have hu : (u : F) ≠ 0 := u.ne_zero
        field_simp [hu]; ring
      right_inv := fun y => by
        have hu : (u : F) ≠ 0 := u.ne_zero
        field_simp [hu]; ring }
  bundles s := {(Fintype.equivFin Fˣ).symm s}
  bundles_nonempty s := Finset.singleton_nonempty _
  bundles_antichain s t hsub := by
    have hmem := hsub (Finset.mem_singleton_self _)
    rw [Finset.mem_singleton] at hmem
    exact (Fintype.equivFin Fˣ).symm.injective hmem

theorem affine_matching_lower_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F)
    {η : ℝ} {h : Finset (Option (F ⊕ F ⊕ Fˣ)) → ℝ}
    (hh : IsGammaPolymatroid (affineMatchingStructure F hq).toAccessStructure η h) :
    (∀ s t : Fin (Fintype.card Fˣ), s ≠ t →
      ∃ x : F, (affineMatchingStructure F hq).matchings s x =
        (affineMatchingStructure F hq).matchings t x) ∧
    (∃ p : F ⊕ F ⊕ Fˣ, (((Fintype.card F : ℝ) + 1) / 4) * η ≤ h {some p}) := by
  let S := affineMatchingStructure F hq
  let eU : Fin (Fintype.card Fˣ) ≃ Fˣ := (Fintype.equivFin Fˣ).symm
  constructor
  · -- Pairwise intersection at x = -(u + v)
    intro s t _
    refine ⟨-((eU s : F) + (eU t : F)), ?_⟩
    change (eU s : F) * -((eU s : F) + (eU t : F)) + (eU s : F) ^ 2 =
      (eU t : F) * -((eU s : F) + (eU t : F)) + (eU t : F) ^ 2
    ring
  · -- Every edge (x, y) lies in at most 2 matchings (quadratic u^2 + x u - y = 0 has ≤ 2 roots)
    have hmult : ∀ (x y : F),
        (Finset.univ.filter fun s : Fin (Fintype.card Fˣ) => S.matchings s x = y).card ≤ 2 := by
      intro x y
      by_contra hgt
      push_neg at hgt
      obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂ hs₃
      have he1 : (eU s₁ : F) * x + (eU s₁ : F) ^ 2 = y := hs₁
      have he2 : (eU s₂ : F) * x + (eU s₂ : F) ^ 2 = y := hs₂
      have he3 : (eU s₃ : F) * x + (eU s₃ : F) ^ 2 = y := hs₃
      have hne12 : (eU s₁ : F) - (eU s₂ : F) ≠ 0 :=
        sub_ne_zero.mpr fun h => h12 (eU.injective (Units.ext h))
      have hne13 : (eU s₁ : F) - (eU s₃ : F) ≠ 0 :=
        sub_ne_zero.mpr fun h => h13 (eU.injective (Units.ext h))
      have hfac12 : ((eU s₁ : F) - (eU s₂ : F)) * ((eU s₁ : F) + (eU s₂ : F) + x) = 0 := by
        linear_combination he1 - he2
      have hfac13 : ((eU s₁ : F) - (eU s₃ : F)) * ((eU s₁ : F) + (eU s₃ : F) + x) = 0 := by
        linear_combination he1 - he3
      have hsum12 : (eU s₁ : F) + (eU s₂ : F) + x = 0 := (mul_eq_zero.mp hfac12).resolve_left hne12
      have hsum13 : (eU s₁ : F) + (eU s₃ : F) + x = 0 := (mul_eq_zero.mp hfac13).resolve_left hne13
      have h23eq : (eU s₂ : F) = (eU s₃ : F) := by linear_combination hsum12 - hsum13
      exact h23 (eU.injective (Units.ext h23eq))
    have hpack : ∀ (x y : F),
        (∑ s : Fin (Fintype.card Fˣ), if S.matchings s x = y then (1 / 2 : ℝ) else 0) ≤ 1 := by
      intro x y
      have h1 : (∑ s : Fin (Fintype.card Fˣ), if S.matchings s x = y then (1 / 2 : ℝ) else 0) =
          ((Finset.univ.filter fun s : Fin (Fintype.card Fˣ) => S.matchings s x = y).card : ℝ) * (1 / 2) := by
        simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have hm : ((Finset.univ.filter fun s : Fin (Fintype.card Fˣ) => S.matchings s x = y).card : ℝ) ≤ 2 := by
        exact_mod_cast hmult x y
      linarith
    have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    have hL : (∑ _s : Fin (Fintype.card Fˣ), (1 / 2 : ℝ)) = ((Fintype.card F : ℝ) - 1) / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_units,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]
      norm_num; ring
    have hL_pos : (0 : ℝ) < ∑ _s : Fin (Fintype.card Fˣ), (1 / 2 : ℝ) := by
      rw [hL]; have h3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hq
      linarith
    have h4a := (matching_selector_fractional_packing S hh (fun _ => 1 / 2) (fun _ => by norm_num) hpack hL_pos).1
    dsimp only at h4a
    by_contra hall
    push_neg at hall
    set M := (((Fintype.card F : ℝ) + 1) / 4) * η
    have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr (by omega)
    have havg_lt : avgX h < M := by
      have hne : (Finset.univ : Finset F).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
      unfold avgX; rw [div_lt_iff₀ hF_pos]
      calc (∑ x : F, h {some (msInX x)}) < ∑ _x : F, M :=
            Finset.sum_lt_sum_of_nonempty hne fun x _ => hall (msInX x)
        _ = M * (Fintype.card F : ℝ) := by simp [mul_comm]
    have hp_sum : ∑ s : Fin (Fintype.card Fˣ), ((1 / 2 : ℝ) / ∑ _t : Fin (Fintype.card Fˣ), (1 / 2 : ℝ)) = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hL_pos)]
    have hB_le : (∑ s : Fin (Fintype.card Fˣ),
        ((1 / 2 : ℝ) / ∑ _t : Fin (Fintype.card Fˣ), (1 / 2 : ℝ)) *
          h (((S.bundles s).image msInH).image some)) ≤ M := by
      calc _ ≤ ∑ s : Fin (Fintype.card Fˣ),
            ((1 / 2 : ℝ) / ∑ _t : Fin (Fintype.card Fˣ), (1 / 2 : ℝ)) * M :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
              (by simpa [S, affineMatchingStructure] using le_of_lt (hall (msInH (eU s))))
              (div_nonneg (by norm_num) (le_of_lt hL_pos))
        _ = M := by rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [hL] at h4a hB_le
    have h2M : 2 * M = (1 + ((Fintype.card F : ℝ) - 1) / 2) * η := by dsimp only [M]; ring
    linarith

/-! ### 6. Proposition 1: Balanced Equality Structure and `σ(Γ₂) ≥ 3/2` -/

set_option maxHeartbeats 800000 in
/-- **Proposition 1(a) (Balanced Equality Structure).**
    For a full factorization of `K_{k,k}` (`r = k`, edge-disjoint) with `k` singleton helpers,
    any `Γ`-polymatroid attaining `h {some p} ≤ ((k + 1) / 2) * η` for every participant `p`
    satisfies:
    1. `h {some p} = ((k + 1) / 2) * η` for every participant `p`,
    2. mutual independence within `X` (`I(x; X_{-x}) = 0`) and within `Y` (`I(y; Y_{-y}) = 0`),
    3. each helper `h_s` is independent of `X` and of `Y` (`I(h_s; X) = I(h_s; Y) = 0`),
    4. `H(x | X_{-x}, Y) = H(y | X, Y_{-y}) = H(h_s | X, Y, S) = 0`,
    5. `H(X, Y) - H(X_{-x}, Y_{-y}) = η` for all `x ∈ X, y ∈ Y`. -/
theorem balanced_equality_conditions {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : MatchingSelectorStructure X Y (Fin (Fintype.card X)) (Fintype.card X))
    (hdisj : ∀ (s t : Fin (Fintype.card X)) (x : X), S.matchings s x = S.matchings t x → s = t)
    (hsing : ∀ s : Fin (Fintype.card X), S.bundles s = {s})
    {η : ℝ} {h : Finset (Option (X ⊕ Y ⊕ Fin (Fintype.card X))) → ℝ}
    (hh : IsGammaPolymatroid S.toAccessStructure η h)
    (hmax : ∀ p : X ⊕ Y ⊕ Fin (Fintype.card X),
      h {some p} ≤ (((Fintype.card X : ℝ) + 1) / 2) * η) :
    let Xall : Finset (X ⊕ Y ⊕ Fin (Fintype.card X)) := Finset.univ.image msInX
    let Yall : Finset (X ⊕ Y ⊕ Fin (Fintype.card X)) := Finset.univ.image msInY
    (∀ p : X ⊕ Y ⊕ Fin (Fintype.card X), h {some p} = (((Fintype.card X : ℝ) + 1) / 2) * η) ∧
    (∀ x : X, condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ = 0) ∧
    (∀ y : Y, condI h {some (msInY y)} (((Finset.univ.erase y).image msInY).image some) ∅ = 0) ∧
    (∀ s : Fin (Fintype.card X), condI h {some (msInH s)} (Xall.image some) ∅ = 0 ∧
      condI h {some (msInH s)} (Yall.image some) ∅ = 0) ∧
    (∀ x : X, condH h {some (msInX x)} ((((Finset.univ.erase x).image msInX) ∪ Yall).image some) = 0) ∧
    (∀ y : Y, condH h {some (msInY y)} ((Xall ∪ ((Finset.univ.erase y).image msInY)).image some) = 0) ∧
    (∀ s : Fin (Fintype.card X), condH h {some (msInH s)} (insert none ((Xall ∪ Yall).image some)) = 0) ∧
    (∀ (x : X) (y : Y),
      h ((Xall ∪ Yall).image some) -
        h ((((Finset.univ.erase x).image msInX) ∪ ((Finset.univ.erase y).image msInY)).image some) = η) := by
  let k : ℕ := Fintype.card X
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := S.k_pos; omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  -- Full factorization: every edge (x, y) belongs to a unique matching s(x, y)
  have hedge_uniq : ∀ (x : X) (y : Y), ∃! s : Fin k, S.matchings s x = y := by
    intro x y
    have hinj : Function.Injective (fun s : Fin k => S.matchings s x) :=
      fun s t heq => hdisj s t x heq
    have hbij : Function.Bijective (fun s : Fin k => S.matchings s x) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin]; exact S.card_eq⟩
    obtain ⟨s, hs⟩ := hbij.2 y
    exact ⟨s, hs, fun t ht => hinj (ht.trans hs.symm)⟩
  have hpack_eq : ∀ (x : X) (y : Y), (∑ s : Fin k, if S.matchings s x = y then (1 : ℝ) else 0) = 1 := by
    intro x y
    obtain ⟨s, hs, huniq⟩ := hedge_uniq x y
    rw [Finset.sum_eq_single s]
    · simp [hs]
    · intro t _ hne
      have hne' : S.matchings t x ≠ y := fun h => hne (huniq t h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ s) h
  have hpack : ∀ (x : X) (y : Y), (∑ s : Fin k, if S.matchings s x = y then (1 : ℝ) else 0) ≤ 1 :=
    fun x y => le_of_eq (hpack_eq x y)
  have hL : (∑ _s : Fin k, (1 : ℝ)) = (k : ℝ) := by simp
  have hL_pos : (0 : ℝ) < ∑ _s : Fin k, (1 : ℝ) := by rw [hL]; exact hk_pos
  -- Exact identity for any ordering eY : Fin |Y| ≃ Y gives LHS = 0 and every RHS term = 0
  have hzero_for_eY : ∀ (eY : Fin (Fintype.card Y) ≃ Y),
      avgX h + (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) = (1 + (k : ℝ)) * η ∧
      (∀ x : X, condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ = 0 ∧
        condH h {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some) = 0) ∧
      (∀ s : Fin k, condI h {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ = 0 ∧
        condH h {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some)) = 0) ∧
      (∀ (x : X) (j : Fin (Fintype.card Y)) (s : Fin k), S.matchings s x = eY j →
        condI h {some (msInY (eY j))} {some (msInH s)}
          (((Finset.univ.erase x).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY).image some) = 0 ∧
        condI h {some (msInY (eY j))} {some (msInX x)}
          (insert none (((Finset.univ.erase x).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
            {msInH s}).image some)) = 0) := by
    intro eY
    have hid := matching_selector_exact_identity S hh (fun _ => 1) (fun _ => zero_le_one) hpack hL_pos eY
    dsimp only at hid
    have hL' : (∑ _s : Fin (Fintype.card X), (1 : ℝ)) = (k : ℝ) := hL
    have hpack_eq' : ∀ (x : X) (y : Y), (∑ s : Fin (Fintype.card X), if S.matchings s x = y then (1 : ℝ) else 0) = 1 := hpack_eq
    simp only [hL', hsing, Finset.image_singleton, hpack_eq', sub_self, mul_zero, add_zero, zero_mul,
      ite_self, Finset.sum_const_zero] at hid
    have hLHS_le : avgX h + (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) - (1 + (k : ℝ)) * η ≤ 0 := by
      have havg_le : avgX h ≤ (((k : ℝ) + 1) / 2) * η := by
        unfold avgX; rw [div_le_iff₀ hk_pos]
        calc (∑ x : X, h {some (msInX x)}) ≤ ∑ _x : X, (((k : ℝ) + 1) / 2) * η :=
              Finset.sum_le_sum fun x _ => hmax (msInX x)
          _ = (((k : ℝ) + 1) / 2) * η * (k : ℝ) := by simp [k, mul_comm]
      have hB_le : (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) ≤ (((k : ℝ) + 1) / 2) * η := by
        calc _ ≤ ∑ _s : Fin k, (1 / (k : ℝ)) * ((((k : ℝ) + 1) / 2) * η) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmax (msInH s)) (by positivity)
          _ = (((k : ℝ) + 1) / 2) * η := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hk_ne]
      linarith
    -- Every term on the RHS of hid is nonnegative
    have ht1_nn : 0 ≤ (1 / (k : ℝ)) * ∑ x : X,
        (condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ +
          condH h {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _))
    have ht2_nn : 0 ≤ ∑ s : Fin k, (1 / (k : ℝ)) *
        (condI h {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ +
          condH h {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _))
    have ht3_nn : 0 ≤ (1 / (k : ℝ)) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
        (if S.matchings s x = eY j then (1 : ℝ) else 0) *
          condI h {some (msInY (eY j))} {some (msInH s)}
            (((Finset.univ.erase x).image msInX ∪
              ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY).image some) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (hh.polymatroid.condI_nonneg _ _ _))
    have ht4_nn : 0 ≤ (1 / (k : ℝ)) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
        (if S.matchings s x = eY j then (1 : ℝ) else 0) *
          (if S.matchings s x = eY j then
            condI h {some (msInY (eY j))} {some (msInX x)}
              (insert none (((Finset.univ.erase x).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                {msInH s}).image some))
          else
            condI h {some (msInY (eY j))} {some (msInX x)}
              (((Finset.univ.erase x).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                {msInH s}).image some)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> exact hh.polymatroid.condI_nonneg _ _ _))
    have ht1_0 : ∑ x : X,
        (condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ +
          condH h {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some)) = 0 := by
      have : (1 / (k : ℝ)) * ∑ x : X,
          (condI h {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅ +
            condH h {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some)) = 0 := by
        dsimp only [k] at hLHS_le ht1_nn ht2_nn ht3_nn ht4_nn ⊢; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have ht2_0 : ∑ s : Fin k, (1 / (k : ℝ)) *
        (condI h {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ +
          condH h {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))) = 0 := by
      dsimp only [k] at hLHS_le ht1_nn ht2_nn ht3_nn ht4_nn ⊢; linarith
    have ht3_0 : ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
        (if S.matchings s x = eY j then (1 : ℝ) else 0) *
          condI h {some (msInY (eY j))} {some (msInH s)}
            (((Finset.univ.erase x).image msInX ∪
              ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY).image some) = 0 := by
      have : (1 / (k : ℝ)) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
          (if S.matchings s x = eY j then (1 : ℝ) else 0) *
            condI h {some (msInY (eY j))} {some (msInH s)}
              (((Finset.univ.erase x).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY).image some) = 0 := by
        dsimp only [k] at hLHS_le ht1_nn ht2_nn ht3_nn ht4_nn ⊢; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have ht4_0 : ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
        (if S.matchings s x = eY j then (1 : ℝ) else 0) *
          (if S.matchings s x = eY j then
            condI h {some (msInY (eY j))} {some (msInX x)}
              (insert none (((Finset.univ.erase x).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                {msInH s}).image some))
          else
            condI h {some (msInY (eY j))} {some (msInX x)}
              (((Finset.univ.erase x).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                {msInH s}).image some)) = 0 := by
      have : (1 / (k : ℝ)) * ∑ x : X, ∑ j : Fin (Fintype.card Y), ∑ s : Fin k,
          (if S.matchings s x = eY j then (1 : ℝ) else 0) *
            (if S.matchings s x = eY j then
              condI h {some (msInY (eY j))} {some (msInX x)}
                (insert none (((Finset.univ.erase x).image msInX ∪
                  ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                  {msInH s}).image some))
            else
              condI h {some (msInY (eY j))} {some (msInX x)}
                (((Finset.univ.erase x).image msInX ∪
                  ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < j).image eY).image msInY ∪
                  {msInH s}).image some)) = 0 := by
        dsimp only [k] at hLHS_le ht1_nn ht2_nn ht3_nn ht4_nn ⊢; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    refine ⟨by dsimp only [k] at hLHS_le ht1_nn ht2_nn ht3_nn ht4_nn ⊢; linarith, ?_, ?_, ?_⟩
    · intro x
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
        add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _)).mp ht1_0 x (Finset.mem_univ x)
      exact ⟨by linarith [hh.polymatroid.condI_nonneg {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅,
          hh.polymatroid.condH_nonneg {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some)],
        by linarith [hh.polymatroid.condI_nonneg {some (msInX x)} (((Finset.univ.erase x).image msInX).image some) ∅,
          hh.polymatroid.condH_nonneg {some (msInX x)} (((Finset.univ.erase x).image msInX ∪ Finset.univ.image msInY).image some)]⟩
    · intro s
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => mul_nonneg (by positivity)
        (add_nonneg (hh.polymatroid.condI_nonneg _ _ _) (hh.polymatroid.condH_nonneg _ _))).mp ht2_0 s (Finset.mem_univ s)
      have hs0' := (mul_eq_zero.mp hs0).resolve_left (by positivity)
      exact ⟨by linarith [hh.polymatroid.condI_nonneg {some (msInH s)} ((Finset.univ.image msInX).image some) ∅,
          hh.polymatroid.condH_nonneg {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))],
        by linarith [hh.polymatroid.condI_nonneg {some (msInH s)} ((Finset.univ.image msInX).image some) ∅,
          hh.polymatroid.condH_nonneg {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))]⟩
    · intro x j s hm
      have h3x := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (hh.polymatroid.condI_nonneg _ _ _)).mp ht3_0 x (Finset.mem_univ x)
      have h3j := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hh.polymatroid.condI_nonneg _ _ _)).mp h3x j (Finset.mem_univ j)
      have h3s := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        mul_nonneg (by split_ifs <;> norm_num) (hh.polymatroid.condI_nonneg _ _ _)).mp h3j s (Finset.mem_univ s)
      have h4x := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> exact hh.polymatroid.condI_nonneg _ _ _)).mp ht4_0 x (Finset.mem_univ x)
      have h4j := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> exact hh.polymatroid.condI_nonneg _ _ _)).mp h4x j (Finset.mem_univ j)
      have h4s := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        mul_nonneg (by split_ifs <;> norm_num)
          (by split_ifs <;> exact hh.polymatroid.condI_nonneg _ _ _)).mp h4j s (Finset.mem_univ s)
      simp only [hm, ↓reduceIte, one_mul] at h3s h4s
      exact ⟨h3s, h4s⟩
  -- Apply hzero_for_eY with default eY0 for X-side results
  have hXres := hzero_for_eY (Fintype.equivFin Y).symm
  -- Also apply to swapped structure for Y-side results
  let hswap : Finset (Option (Y ⊕ X ⊕ Fin k)) → ℝ := fun A => h (A.image (swapXYOpt X Y (Fin k)))
  have hhswap : IsGammaPolymatroid S.swap.toAccessStructure η hswap := hh.swapXY S
  have hpack_swap : ∀ (y : Y) (x : X), (∑ s : Fin k, if S.swap.matchings s y = x then (1 : ℝ) else 0) = 1 := by
    intro y x
    have hcongr : ∀ s : Fin k, (if S.swap.matchings s y = x then (1 : ℝ) else 0) =
        (if S.matchings s x = y then (1 : ℝ) else 0) := fun s => by
      have hiff : S.swap.matchings s y = x ↔ S.matchings s x = y :=
        ⟨fun h => by dsimp [MatchingSelectorStructure.swap] at h; rw [← h, Equiv.apply_symm_apply],
         fun h => by dsimp [MatchingSelectorStructure.swap]; rw [← h, Equiv.symm_apply_apply]⟩
      simp [hiff]
    rw [Finset.sum_congr rfl fun s _ => hcongr s]
    exact hpack_eq x y
  have hY_hid := matching_selector_exact_identity S.swap hhswap (fun _ => 1) (fun _ => zero_le_one)
    (fun y x => le_of_eq (hpack_swap y x)) hL_pos (Fintype.equivFin X).symm
  dsimp only at hY_hid
  have hL' : (∑ _s : Fin (Fintype.card X), (1 : ℝ)) = (k : ℝ) := hL
  have hpack_swap' : ∀ (y : Y) (x : X), (∑ s : Fin (Fintype.card X), if S.swap.matchings s y = x then (1 : ℝ) else 0) = 1 :=
    hpack_swap
  simp only [hL', hpack_swap', sub_self, mul_zero, add_zero, zero_mul, ite_self, Finset.sum_const_zero] at hY_hid
  simp only [MatchingSelectorStructure.swap, hsing, Finset.image_singleton, mul_zero, add_zero] at hY_hid
  have hkY : (Fintype.card Y : ℝ) = (k : ℝ) := by dsimp only [k]; exact_mod_cast S.card_eq.symm
  have havgY_eq : avgX hswap = avgY h := by
    simp [avgX, avgY, hswap, swapXYOpt, swapXYEquiv, msInX, msInY]
  have hH_swap : ∀ s : Fin k, hswap {some (msInH s)} = h {some (msInH s)} := fun s => by
    simp [hswap, swapXYOpt, swapXYEquiv, msInH]
  have hY_LHS_le : avgX hswap + (∑ s : Fin k, (1 / (k : ℝ)) * hswap {some (msInH s)}) - (1 + (k : ℝ)) * η ≤ 0 := by
    rw [havgY_eq]
    simp only [hH_swap]
    have havg_le : avgY h ≤ (((k : ℝ) + 1) / 2) * η := by
      unfold avgY; rw [hkY, div_le_iff₀ hk_pos]
      calc (∑ y : Y, h {some (msInY y)}) ≤ ∑ _y : Y, (((k : ℝ) + 1) / 2) * η :=
            Finset.sum_le_sum fun y _ => hmax (msInY y)
        _ = (((k : ℝ) + 1) / 2) * η * (k : ℝ) := by simp [hkY, mul_comm]
    have hB_le : (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) ≤ (((k : ℝ) + 1) / 2) * η := by
      calc _ ≤ ∑ _s : Fin k, (1 / (k : ℝ)) * ((((k : ℝ) + 1) / 2) * η) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmax (msInH s)) (by positivity)
        _ = (((k : ℝ) + 1) / 2) * η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_ne]
    linarith
  -- Extract Y-side zero terms from hY_hid
  have hY_t1_nn : 0 ≤ (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
      (condI hswap {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅ +
        condH hswap {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      add_nonneg (hhswap.polymatroid.condI_nonneg _ _ _) (hhswap.polymatroid.condH_nonneg _ _))
  have hY_t2_nn : 0 ≤ ∑ s : Fin k, (1 / (k : ℝ)) *
      (condI hswap {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ +
        condH hswap {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
      (add_nonneg (hhswap.polymatroid.condI_nonneg _ _ _) (hhswap.polymatroid.condH_nonneg _ _))
  have hY_t3_nn : 0 ≤ (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∑ j : Fin (Fintype.card X), ∑ s : Fin k,
      (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then (1 : ℝ) else 0) *
        condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInH s)}
          (((Finset.univ.erase y).image msInX ∪
            ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY).image some) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (hhswap.polymatroid.condI_nonneg _ _ _))
  have hY_t4_nn : 0 ≤ (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∑ j : Fin (Fintype.card X), ∑ s : Fin k,
      (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then (1 : ℝ) else 0) *
        (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then
          condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInX y)}
            (insert none (((Finset.univ.erase y).image msInX ∪
              ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY ∪
              {msInH s}).image some))
        else
          condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInX y)}
            (((Finset.univ.erase y).image msInX ∪
              ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY ∪
              {msInH s}).image some)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num)
        (by split_ifs <;> exact hhswap.polymatroid.condI_nonneg _ _ _))
  have hY_sum_le :
      (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
        (condI hswap {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅ +
          condH hswap {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)) +
      (∑ s : Fin k, (1 / (k : ℝ)) *
        (condI hswap {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ +
          condH hswap {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some)))) +
      (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∑ j : Fin (Fintype.card X), ∑ s : Fin k,
        (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then (1 : ℝ) else 0) *
          condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInH s)}
            (((Finset.univ.erase y).image msInX ∪
              ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY).image some) +
      (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∑ j : Fin (Fintype.card X), ∑ s : Fin k,
        (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then (1 : ℝ) else 0) *
          (if (S.matchings s).symm y = (Fintype.equivFin X).symm j then
            condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInX y)}
              (insert none (((Finset.univ.erase y).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY ∪
                {msInH s}).image some))
          else
            condI hswap {some (msInY ((Fintype.equivFin X).symm j))} {some (msInX y)}
              (((Finset.univ.erase y).image msInX ∪
                ((Finset.univ.filter fun i : Fin (Fintype.card X) => i < j).image (Fintype.equivFin X).symm).image msInY ∪
                {msInH s}).image some)) ≤ 0 :=
    hY_hid ▸ hY_LHS_le
  have hYt1_0 : ∑ y : Y,
      (condI hswap {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅ +
        condH hswap {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)) = 0 := by
    have h0 : (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
        (condI hswap {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅ +
          condH hswap {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)) = 0 := by
      linarith [hY_sum_le, hY_t1_nn, hY_t2_nn, hY_t3_nn, hY_t4_nn]
    exact (mul_eq_zero.mp h0).resolve_left (by rw [hkY]; positivity)
  have hYt2_0 : ∑ s : Fin k, (1 / (k : ℝ)) *
      (condI hswap {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ +
        condH hswap {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))) = 0 := by
    linarith [hY_sum_le, hY_t1_nn, hY_t2_nn, hY_t3_nn, hY_t4_nn]
  have hY_avg_eq : avgY h + (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) = (1 + (k : ℝ)) * η := by
    have hsum_ge : 0 ≤ avgX hswap + (∑ s : Fin k, (1 / (k : ℝ)) * hswap {some (msInH s)}) - (1 + (k : ℝ)) * η :=
      hY_hid.symm ▸ add_nonneg (add_nonneg (add_nonneg hY_t1_nn hY_t2_nn) hY_t3_nn) hY_t4_nn
    have h0 : avgX hswap + (∑ s : Fin k, (1 / (k : ℝ)) * hswap {some (msInH s)}) = (1 + (k : ℝ)) * η := by
      linarith [hY_LHS_le, hsum_ge]
    rw [havgY_eq] at h0; simp only [hH_swap] at h0; exact h0
  -- Helper: transport hswap condI / condH back to h
  have hY_conds : ∀ y : Y,
      condI h {some (msInY y)} (((Finset.univ.erase y).image msInY).image some) ∅ = 0 ∧
      condH h {some (msInY y)} ((Finset.univ.image msInX ∪ (Finset.univ.erase y).image msInY).image some) = 0 := by
    intro y
    have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ =>
      add_nonneg (hhswap.polymatroid.condI_nonneg _ _ _) (hhswap.polymatroid.condH_nonneg _ _)).mp hYt1_0 y (Finset.mem_univ y)
    have hI0 : condI hswap {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅ = 0 := by
      linarith [hhswap.polymatroid.condI_nonneg {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅,
        hhswap.polymatroid.condH_nonneg {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)]
    have hH0 : condH hswap {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some) = 0 := by
      linarith [hhswap.polymatroid.condI_nonneg {some (msInX y)} (((Finset.univ.erase y).image msInX).image some) ∅,
        hhswap.polymatroid.condH_nonneg {some (msInX y)} (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some)]
    have him1 : (({some (msInX y)} : Finset (Option (Y ⊕ X ⊕ Fin k)))).image (swapXYOpt X Y (Fin k)) = {some (msInY y)} := by
      simp [swapXYOpt, swapXYEquiv, msInX, msInY]
    have him2 : (((Finset.univ.erase y).image msInX).image some).image (swapXYOpt X Y (Fin k)) =
        ((Finset.univ.erase y).image msInY).image some := by
      ext z; rcases z with _ | (x | (y' | u))
      · simp [swapXYOpt]
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
      · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨_, ⟨_, ⟨y'', hy'', rfl⟩, rfl⟩, hq⟩
          have : y'' = y' := Sum.inl.inj (Sum.inr.inj (Option.some.inj hq))
          exact ⟨msInY y', ⟨y', this ▸ hy'', rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y'', hy'', h1⟩, h2⟩
          have : y'' = y' := Sum.inl.inj (Sum.inr.inj (Option.some.inj (h1 ▸ h2)))
          exact ⟨some (msInX y'), ⟨msInX y', ⟨y', this ▸ hy'', rfl⟩, rfl⟩, rfl⟩
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
    have him3 : (((Finset.univ.erase y).image msInX ∪ Finset.univ.image msInY).image some).image (swapXYOpt X Y (Fin k)) =
        (Finset.univ.image msInX ∪ (Finset.univ.erase y).image msInY).image some := by
      rw [Finset.image_union, Finset.image_union, him2, Finset.image_union, Finset.union_comm]
      congr 1
      ext z; rcases z with _ | (x | (y' | u))
      · simp [swapXYOpt]
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨msInX x, ⟨x, rfl⟩, rfl⟩, fun _ => ⟨some (msInY x), ⟨msInY x, ⟨x, rfl⟩, rfl⟩, rfl⟩⟩
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
    constructor
    · unfold condI hswap at hI0; unfold condI
      simp only [Finset.union_empty, Finset.image_union, Finset.image_empty, him1, him2] at hI0 ⊢
      exact hI0
    · unfold condH hswap at hH0; unfold condH
      rw [Finset.image_union, him1, him3] at hH0
      exact hH0
  have hHY_indep : ∀ s : Fin k, condI h {some (msInH s)} ((Finset.univ.image msInY).image some) ∅ = 0 := by
    intro s
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => mul_nonneg (by positivity)
      (add_nonneg (hhswap.polymatroid.condI_nonneg _ _ _) (hhswap.polymatroid.condH_nonneg _ _))).mp hYt2_0 s (Finset.mem_univ s)
    have hs0' := (mul_eq_zero.mp hs0).resolve_left (by positivity)
    have hI0 : condI hswap {some (msInH s)} ((Finset.univ.image msInX).image some) ∅ = 0 := by
      linarith [hhswap.polymatroid.condI_nonneg {some (msInH s)} ((Finset.univ.image msInX).image some) ∅,
        hhswap.polymatroid.condH_nonneg {some (msInH s)} (insert none ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some))]
    have him1 : (({some (msInH s)} : Finset (Option (Y ⊕ X ⊕ Fin k)))).image (swapXYOpt X Y (Fin k)) = {some (msInH s)} := by
      simp [swapXYOpt, swapXYEquiv, msInH]
    have him2 : ((Finset.univ.image msInX).image some).image (swapXYOpt X Y (Fin k)) = (Finset.univ.image msInY).image some := by
      ext z; rcases z with _ | (x | (y' | u))
      · simp [swapXYOpt]
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
      · simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => ⟨msInY y', ⟨y', rfl⟩, rfl⟩, fun _ => ⟨some (msInX y'), ⟨msInX y', ⟨y', rfl⟩, rfl⟩, rfl⟩⟩
      · simp [swapXYOpt, swapXYEquiv, msInX, msInY]
    unfold condI hswap at hI0; unfold condI
    simp only [Finset.union_empty, Finset.image_union, Finset.image_empty, him1, him2] at hI0 ⊢
    exact hI0
  -- All shares equal ((k + 1) / 2) * η
  have hall_eq : ∀ p : X ⊕ Y ⊕ Fin k, h {some p} = (((k : ℝ) + 1) / 2) * η := by
    have havgX_eq : avgX h = (((k : ℝ) + 1) / 2) * η := by
      have havg_le : avgX h ≤ (((k : ℝ) + 1) / 2) * η := by
        unfold avgX; rw [div_le_iff₀ hk_pos]
        calc (∑ x : X, h {some (msInX x)}) ≤ ∑ _x : X, (((k : ℝ) + 1) / 2) * η :=
              Finset.sum_le_sum fun x _ => hmax (msInX x)
          _ = (((k : ℝ) + 1) / 2) * η * (k : ℝ) := by simp [k, mul_comm]
      have hB_le : (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) ≤ (((k : ℝ) + 1) / 2) * η := by
        calc _ ≤ ∑ _s : Fin k, (1 / (k : ℝ)) * ((((k : ℝ) + 1) / 2) * η) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmax (msInH s)) (by positivity)
          _ = (((k : ℝ) + 1) / 2) * η := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk_ne]
      linarith [hXres.1]
    have hB_eq : (∑ s : Fin k, (1 / (k : ℝ)) * h {some (msInH s)}) = (((k : ℝ) + 1) / 2) * η := by
      linarith [hXres.1]
    have havgY_eq' : avgY h = (((k : ℝ) + 1) / 2) * η := by linarith
    intro p
    rcases p with x | (y | s)
    · have hsum0 : ∑ x' : X, ((((k : ℝ) + 1) / 2) * η - h {some (msInX x')}) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        unfold avgX at havgX_eq
        have : ∑ x' : X, h {some (msInX x')} = (k : ℝ) * ((((k : ℝ) + 1) / 2) * η) := by
          have := (div_eq_iff hk_ne).mp havgX_eq; linarith
        linarith
      have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ => sub_nonneg.mpr (hmax (msInX x'))).mp hsum0 x (Finset.mem_univ x)
      linarith
    · have hsum0 : ∑ y' : Y, ((((k : ℝ) + 1) / 2) * η - h {some (msInY y')}) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hkY]
        unfold avgY at havgY_eq'
        have : ∑ y' : Y, h {some (msInY y')} = (k : ℝ) * ((((k : ℝ) + 1) / 2) * η) := by
          rw [hkY] at havgY_eq'
          have := (div_eq_iff hk_ne).mp havgY_eq'; linarith
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => sub_nonneg.mpr (hmax (msInY y'))).mp hsum0 y (Finset.mem_univ y)
      linarith
    · have hsum0 : ∑ s' : Fin k, (1 / (k : ℝ)) * ((((k : ℝ) + 1) / 2) * η - h {some (msInH s')}) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        rw [hB_eq]; field_simp [hk_ne]; ring
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
        mul_nonneg (by positivity) (sub_nonneg.mpr (hmax (msInH s')))).mp hsum0 s (Finset.mem_univ s)
      have := (mul_eq_zero.mp hs0).resolve_left (by positivity)
      linarith
  -- Final equality: H(X, Y) - H(X_{-x}, Y_{-y}) = η
  have hXY_diff : ∀ (x : X) (y : Y),
      h ((Finset.univ.image msInX ∪ Finset.univ.image msInY).image some) -
        h (((Finset.univ.erase x).image msInX ∪ (Finset.univ.erase y).image msInY).image some) = η := by
    intro x y
    obtain ⟨s, hs, _⟩ := hedge_uniq x y
    -- Construct an ordering eY with y at the last position jlast = |Y| - 1
    have hY_pos : 0 < Fintype.card Y := by rw [← S.card_eq]; have := S.k_pos; omega
    let jlast : Fin (Fintype.card Y) := ⟨Fintype.card Y - 1, Nat.sub_lt hY_pos Nat.one_pos⟩
    let e0 : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
    let eY : Fin (Fintype.card Y) ≃ Y := (Equiv.swap jlast (e0.symm y)).trans e0
    have heY_last : eY jlast = y := by simp [eY, e0]
    have hW_last : ((Finset.univ.filter fun i : Fin (Fintype.card Y) => i < jlast).image eY).image
        (msInY (X := X) (H := Fin k)) = (Finset.univ.erase y).image (msInY (X := X) (H := Fin k)) := by
      congr 1; ext y'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, rfl⟩ heq
        have hij : i = jlast := eY.injective (heq.trans heY_last.symm)
        exact lt_irrefl jlast (hij ▸ hi)
      · intro hne
        refine ⟨eY.symm y', ?_, eY.apply_symm_apply y'⟩
        have hne' : (eY.symm y').1 ≠ jlast.1 := fun h =>
          hne (by rw [← heY_last, ← Fin.ext h, eY.apply_symm_apply])
        have hlt : (eY.symm y').1 < Fintype.card Y := (eY.symm y').2
        simp only [Fin.lt_def, jlast] at hne' ⊢; omega
    have hzero := (hzero_for_eY eY).2.2.2 x jlast s (hs.trans heY_last.symm)
    rw [heY_last, hW_last] at hzero
    -- Now use Eq. (11) + four-term identity at (x, y, s)
    let Xm : Finset (X ⊕ Y ⊕ Fin k) := (Finset.univ.erase x).image msInX
    let Ym : Finset (X ⊕ Y ⊕ Fin k) := (Finset.univ.erase y).image msInY
    have hunq : ¬ S.toAccessStructure.qualified (Xm ∪ Ym ∪ {msInH s}) := by
      rintro ⟨t, hBt, hMt⟩
      have hts : S.bundles t ⊆ S.bundles s := by
        intro u hu
        have hmem := hBt (Finset.mem_image_of_mem msInH hu)
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Xm, Ym, msInX, msInY, msInH] at hmem
        rcases hmem with (⟨_, _, h⟩ | ⟨_, _, h⟩) | h
        · cases h
        · cases h
        · rw [hsing s, Finset.mem_singleton]; exact Sum.inr.inj (Sum.inr.inj h)
      have hteq := S.bundles_antichain t s hts; subst hteq
      rcases hMt x with hx | hy
      · simp [Xm, Ym, msInX, msInY, msInH] at hx
      · rw [hs] at hy; simp [Xm, Ym, msInX, msInY, msInH] at hy
    have hqa : S.toAccessStructure.qualified ({msInY y} ∪ (Xm ∪ Ym ∪ {msInH s})) := by
      refine ⟨s, by rw [hsing s, Finset.image_singleton]; exact Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
      by_cases hxx : x' = x
      · subst hxx; right; rw [hs]; simp
      · left; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩))))
    have hqb : S.toAccessStructure.qualified ({msInX x} ∪ (Xm ∪ Ym ∪ {msInH s})) := by
      refine ⟨s, by rw [hsing s, Finset.image_singleton]; exact Finset.subset_union_right.trans Finset.subset_union_right, fun x' => ?_⟩
      by_cases hxx : x' = x
      · subst hxx; left; simp
      · left; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem msInX (Finset.mem_erase.mpr ⟨hxx, Finset.mem_univ x'⟩))))
    have hft := hh.four_term hunq hqa hqb
    simp only [Finset.image_singleton] at hft
    have hI_eta : condI h {some (msInY y)} {some (msInX x)} ((Xm ∪ Ym ∪ {msInH s}).image some) = η := by
      rw [hft, hzero.2, add_zero]
    -- Also H(y | X, Y_{-y}, h_s) ≤ H(y | X, Y_{-y}) = 0, so H(y | X, Y_{-y}, h_s) = 0
    have hHy_sub : condH h {some (msInY y)} ((Finset.univ.image msInX ∪ Ym ∪ {msInH s}).image some) = 0 := by
      have hle := hh.polymatroid.condH_anti {some (msInY y)}
        (Finset.image_subset_image (f := (some : X ⊕ Y ⊕ Fin k → Option (X ⊕ Y ⊕ Fin k)))
          (Finset.subset_union_left : Finset.univ.image msInX ∪ Ym ⊆ Finset.univ.image msInX ∪ Ym ∪ {msInH s}))
      have h0 := (hY_conds y).2
      have hnn := hh.polymatroid.condH_nonneg {some (msInY y)} ((Finset.univ.image msInX ∪ Ym ∪ {msInH s}).image some)
      linarith
    -- Combine Eq. (11) with hzero.1, hI_eta, hHy_sub, and H(x | X_{-x}, Y) = 0
    have hHx0 := (hXres.2.1 x).2
    have hstep11 : condH h {some (msInY y)} ((Xm ∪ Ym).image some) -
        condH h {some (msInY y)} ((Finset.univ.image msInX ∪ Ym ∪ {msInH s}).image some) =
        condI h {some (msInY y)} {some (msInH s)} ((Xm ∪ Ym).image some) +
        condI h {some (msInY y)} {some (msInX x)} ((Xm ∪ Ym ∪ {msInH s}).image some) := by
      have hXsplit : ({some (msInX x)} : Finset _) ∪ (Xm ∪ Ym ∪ {msInH s}).image some =
          (Finset.univ.image msInX ∪ Ym ∪ {msInH s}).image some := by
        ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, true_and, Xm]
        constructor
        · rintro (rfl | ⟨p, (⟨x', _, rfl⟩ | hpY) | rfl, rfl⟩)
          · exact ⟨msInX x, Or.inl (Or.inl ⟨x, rfl⟩), rfl⟩
          · exact ⟨msInX x', Or.inl (Or.inl ⟨x', rfl⟩), rfl⟩
          · exact ⟨p, Or.inl (Or.inr hpY), rfl⟩
          · exact ⟨msInH s, Or.inr rfl, rfl⟩
        · rintro ⟨p, (⟨x', rfl⟩ | hpY) | rfl, rfl⟩
          · by_cases hxx : x' = x
            · subst hxx; exact Or.inl rfl
            · exact Or.inr ⟨msInX x', Or.inl (Or.inl ⟨x', ⟨hxx, trivial⟩, rfl⟩), rfl⟩
          · exact Or.inr ⟨p, Or.inl (Or.inr hpY), rfl⟩
          · exact Or.inr ⟨msInH s, Or.inr rfl, rfl⟩
      have hBsplit : ({some (msInH s)} : Finset _) ∪ (Xm ∪ Ym).image some =
          (Xm ∪ Ym ∪ {msInH s}).image some := by
        simp only [Finset.image_union, Finset.image_singleton]
        ext z; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      have hYB : ({some (msInY y)} : Finset _) ∪ {some (msInH s)} ∪ (Xm ∪ Ym).image some =
          {some (msInY y)} ∪ (Xm ∪ Ym ∪ {msInH s}).image some := by
        rw [Finset.union_assoc, hBsplit]
      have hYX : ({some (msInY y)} : Finset _) ∪ {some (msInX x)} ∪ (Xm ∪ Ym ∪ {msInH s}).image some =
          {some (msInY y)} ∪ (Finset.univ.image msInX ∪ Ym ∪ {msInH s}).image some := by
        rw [Finset.union_assoc, hXsplit]
      unfold condH condI; rw [hBsplit, hYB, hXsplit, hYX]; ring
    have hHy_XmYm : condH h {some (msInY y)} ((Xm ∪ Ym).image some) = η := by
      rw [hHy_sub, hzero.1, hI_eta] at hstep11; linarith
    have hYfull : ({some (msInY y)} : Finset _) ∪ (Xm ∪ Ym).image some =
        (Xm ∪ Finset.univ.image msInY).image some := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, true_and, Ym]
      constructor
      · rintro (rfl | ⟨p, hpX | ⟨y', _, rfl⟩, rfl⟩)
        · exact ⟨msInY y, Or.inr ⟨y, rfl⟩, rfl⟩
        · exact ⟨p, Or.inl hpX, rfl⟩
        · exact ⟨msInY y', Or.inr ⟨y', rfl⟩, rfl⟩
      · rintro ⟨p, hpX | ⟨y', rfl⟩, rfl⟩
        · exact Or.inr ⟨p, Or.inl hpX, rfl⟩
        · by_cases hyy : y' = y
          · subst hyy; exact Or.inl rfl
          · exact Or.inr ⟨msInY y', Or.inr ⟨y', ⟨hyy, trivial⟩, rfl⟩, rfl⟩
    have hXYfull : ({some (msInX x)} : Finset _) ∪ (Xm ∪ Finset.univ.image msInY).image some =
        (Finset.univ.image msInX ∪ Finset.univ.image msInY).image some := by
      ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, true_and, Xm]
      constructor
      · rintro (rfl | ⟨p, ⟨x', _, rfl⟩ | hpY, rfl⟩)
        · exact ⟨msInX x, Or.inl ⟨x, rfl⟩, rfl⟩
        · exact ⟨msInX x', Or.inl ⟨x', rfl⟩, rfl⟩
        · exact ⟨p, Or.inr hpY, rfl⟩
      · rintro ⟨p, ⟨x', rfl⟩ | hpY, rfl⟩
        · by_cases hxx : x' = x
          · subst hxx; exact Or.inl rfl
          · exact Or.inr ⟨msInX x', Or.inl ⟨x', ⟨hxx, trivial⟩, rfl⟩, rfl⟩
        · exact Or.inr ⟨p, Or.inr hpY, rfl⟩
    unfold condH at hHy_XmYm hHx0
    rw [hYfull] at hHy_XmYm
    rw [hXYfull] at hHx0
    linarith
  exact ⟨hall_eq, fun x => (hXres.2.1 x).1, fun y => (hY_conds y).1,
    fun s => ⟨(hXres.2.2.1 s).1, hHY_indep s⟩, fun x => (hXres.2.1 x).2,
    fun y => (hY_conds y).2, fun s => (hXres.2.2.1 s).2, hXY_diff⟩

/-- The `6`-participant structure `Γ₂ = C(2, ZMod 2)`: full factorization of `K_{2,2}`
    with `M_s(x) = x + s` (`x, s ∈ ZMod 2`) and singleton helpers. -/
def gamma2Structure : MatchingSelectorStructure (ZMod 2) (ZMod 2) (Fin 2) 2 where
  card_eq := rfl
  k_pos := by decide
  r_pos := by decide
  matchings s := Equiv.addRight (s.1 : ZMod 2)
  bundles s := {s}
  bundles_nonempty s := Finset.singleton_nonempty s
  bundles_antichain s t h := by
    have := h (Finset.mem_singleton_self s)
    exact Finset.mem_singleton.mp this

/-- **Proposition 1(b) (Lower bounds for `Γ₂`).**
    Every `Γ₂`-polymatroid with secret entropy `η > 0` satisfies
    `max_p H(p) ≥ (3 / 2) η` and `∑_p H(p) ≥ 9 η`. -/
theorem gamma2_lower_bounds {η : ℝ} {h : Finset (Option (ZMod 2 ⊕ ZMod 2 ⊕ Fin 2)) → ℝ}
    (hh : IsGammaPolymatroid gamma2Structure.toAccessStructure η h) :
    (∃ p : ZMod 2 ⊕ ZMod 2 ⊕ Fin 2, (3 / 2 : ℝ) * η ≤ h {some p}) ∧
    (9 : ℝ) * η ≤
      (∑ x : ZMod 2, h {some (msInX x)}) + (∑ y : ZMod 2, h {some (msInY y)}) +
        (∑ s : Fin 2, h {some (msInH s)}) := by
  have hdisj : ∀ (s t : Fin 2) (x : ZMod 2),
      gamma2Structure.matchings s x = gamma2Structure.matchings t x → s = t := by
    intro s t x heq
    fin_cases s <;> fin_cases t <;> fin_cases x <;> simp [gamma2Structure] at heq ⊢ <;>
      revert heq <;> decide
  have htot := total_share_improvement gamma2Structure hdisj (fun _ => rfl) hh
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
  rw [hcard2] at htot
  have h9 : (9 : ℝ) * η ≤
      (∑ x : ZMod 2, h {some (msInX x)}) + (∑ y : ZMod 2, h {some (msInY y)}) +
        (∑ s : Fin 2, h {some (msInH s)}) := by linarith
  refine ⟨?_, h9⟩
  by_contra hall
  push_neg at hall
  have hX : (∑ x : ZMod 2, h {some (msInX x)}) < 2 * ((3 / 2 : ℝ) * η) := by
    have hne : (Finset.univ : Finset (ZMod 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    calc (∑ x : ZMod 2, h {some (msInX x)}) < ∑ _x : ZMod 2, ((3 / 2 : ℝ) * η) :=
          Finset.sum_lt_sum_of_nonempty hne fun x _ => hall (msInX x)
      _ = 2 * ((3 / 2 : ℝ) * η) := by simp
  have hY : (∑ y : ZMod 2, h {some (msInY y)}) < 2 * ((3 / 2 : ℝ) * η) := by
    have hne : (Finset.univ : Finset (ZMod 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    calc (∑ y : ZMod 2, h {some (msInY y)}) < ∑ _y : ZMod 2, ((3 / 2 : ℝ) * η) :=
          Finset.sum_lt_sum_of_nonempty hne fun y _ => hall (msInY y)
      _ = 2 * ((3 / 2 : ℝ) * η) := by simp
  have hH : (∑ s : Fin 2, h {some (msInH s)}) < 2 * ((3 / 2 : ℝ) * η) := by
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    calc (∑ s : Fin 2, h {some (msInH s)}) < ∑ _s : Fin 2, ((3 / 2 : ℝ) * η) :=
          Finset.sum_lt_sum_of_nonempty hne fun s _ => hall (msInH s)
      _ = 2 * ((3 / 2 : ℝ) * η) := by simp
  linarith

end InfoTheory.PaperProofs.SecretSharingCopyLemmaCeilings
