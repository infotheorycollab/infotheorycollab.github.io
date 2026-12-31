import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.RedundancyDualR3D4
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.DeltaBL
import InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoffSupport.CoordConverse

/-!
# Theorem 3 (`thm:redundancy-dual`): Affine-Redundancy Dual Theorem and Sharp `d₀`-Stratified Folding

This file completes Theorem 3:
- Part 1: Unified `CBLInf F S ≤ affDim F S + 2 * r` for `r ∈ {0, 1, 2}` or (`r = 3` and `|S_R| ≤ 9`),
  plus field-independent tightness for `r ∈ {0, 1, 2}` and `d₀ ≥ 2r`.
- Part 2: `CBL F 3 S ≤ 16 - d₀` for `|S| = 9`, `d₀ ∈ {4, 5, 6, 7, 8}`, exact field-independent
  ceiling `CBL(3, 9; 4) = 12`, and the sharp `(3, 2)` folding threshold eq. (14)
  `s ≥ max 15 (3 + ⌈4R / ε⌉)` together with `rhoStar R 3 2 = Phi 3 2 R`.
- Part 3 (parameterized by `CBL(2, 8) ≤ 9`, instantiated unconditionally in `Ell2AndEntropic.lean`):
  `CBL(2, 8; 7) ≤ 7`, `CBL(2, 8; 6) ≤ 8`, exact field-independent ceiling `CBL(2, 8; 5) = 9`,
  and the sharp `(2, 3)` folding threshold eq. (15) `s ≥ max 13 (4 + ⌈9R / (2ε)⌉)`.
-/

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open scoped BigOperators Classical
open Module

noncomputable section

section StdAxes

/-- The standard coordinate axes `K_i = F ∙ e_i` (`i : Fin d`) with weights `w_i = 1`
are BL-feasible on `Fin d → F`. -/
lemma blFeasible_stdAxes (F : Type) [Field F] (d : ℕ) :
    BLFeasible (F := F) (V := Fin d → F)
      (fun i : Fin d => F ∙ Pi.single i (1 : F)) (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ => zero_le_one, fun U => ?_⟩
  simp only [one_mul]
  have hbase : iSupIndep (fun i : Fin d => F ∙ Pi.single i (1 : F)) := by
    rw [iSupIndep_iff_linearIndependent_of_ne_zero]
    · have heq : (fun i : Fin d => Pi.single i (1 : F)) = ⇑(Pi.basisFun F (Fin d)) := by
        funext i; exact (Pi.basisFun_apply F (Fin d) i).symm
      rw [heq]; exact (Pi.basisFun F (Fin d)).linearIndependent
    · intro i h
      have := congrFun h i
      simp [Pi.single_eq_same] at this
  have hind : iSupIndep (fun i : Fin d => (F ∙ Pi.single i (1 : F)) ⊓ U) :=
    hbase.mono fun _ => inf_le_left
  have hsum_finset : ∀ s : Finset (Fin d),
      ∑ i ∈ s, finrank F ↥((F ∙ Pi.single i (1 : F)) ⊓ U) =
      finrank F ↥(⨆ i ∈ s, (F ∙ Pi.single i (1 : F)) ⊓ U) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, show (⨆ i ∈ (∅ : Finset (Fin d)), (F ∙ Pi.single i (1 : F)) ⊓ U) = ⊥ by simp, finrank_bot]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.iSup_insert, ih]
      have hdisj : ((F ∙ Pi.single a (1 : F)) ⊓ U) ⊓ (⨆ i ∈ s, (F ∙ Pi.single i (1 : F)) ⊓ U) = ⊥ := by
        rw [← disjoint_iff]
        exact (hind a).mono_right (iSup₂_le fun i hi => le_iSup₂_of_le i (fun h : i = a => ha (h ▸ hi)) le_rfl)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        ((F ∙ Pi.single a (1 : F)) ⊓ U) (⨆ i ∈ s, (F ∙ Pi.single i (1 : F)) ⊓ U)
      rw [hdisj, finrank_bot, add_zero] at hmod
      exact hmod.symm
  have hsum_eq : ∑ i : Fin d, finrank F ↥((F ∙ Pi.single i (1 : F)) ⊓ U) =
      finrank F ↥(⨆ i : Fin d, (F ∙ Pi.single i (1 : F)) ⊓ U) := by
    have htop : (⨆ i ∈ (Finset.univ : Finset (Fin d)), (F ∙ Pi.single i (1 : F)) ⊓ U) =
        ⨆ i : Fin d, (F ∙ Pi.single i (1 : F)) ⊓ U := by simp
    rw [← htop]; exact hsum_finset Finset.univ
  have hle : finrank F ↥(⨆ i : Fin d, (F ∙ Pi.single i (1 : F)) ⊓ U) ≤ finrank F U :=
    Submodule.finrank_mono (iSup_le fun _ => inf_le_right)
  have hnat : ∑ i : Fin d, finrank F ↥((F ∙ Pi.single i (1 : F)) ⊓ U) ≤ finrank F U := by omega
  exact_mod_cast hnat

/-- `CBLInfSet S` is bounded above by `S.card * finrank F V`. -/
lemma cblInfSet_bddAbove {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Finset V) :
    BddAbove (CBLInfSet (F := F) S) := by
  refine ⟨(S.card : ℝ) * (finrank F V : ℝ), ?_⟩
  rintro _ ⟨N', K', w', hbl', rfl⟩
  have hsum_le : ∑ i : Fin N', w' i * (deltaInf S (K' i) : ℝ) ≤
      ∑ i : Fin N', w' i * ((S.card : ℝ) * (finrank F (K' i) : ℝ)) := by
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hbl'.1 i)
    by_cases h0 : finrank F (K' i) = 0
    · have hbot : K' i = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hbot, deltaInf_eq_card_sub_mk]
      have himg : (S.image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card = S.card :=
        Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
      rw [himg, Nat.sub_self, Nat.cast_zero]; positivity
    · have h1 : (1 : ℝ) ≤ (finrank F (K' i) : ℝ) := by exact_mod_cast (by omega : 1 ≤ finrank F (K' i))
      have hle : (deltaInf S (K' i) : ℝ) ≤ (S.card : ℝ) := by
        rw [deltaInf_eq_card_sub_mk]; exact_mod_cast Nat.sub_le S.card _
      nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  calc _ ≤ _ := hsum_le
    _ = (S.card : ℝ) * ∑ i : Fin N', w' i * (finrank F (K' i) : ℝ) := by
        rw [Finset.mul_sum]; congr 1; ext i; ring
    _ ≤ (S.card : ℝ) * (finrank F (⊤ : Submodule F V) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have htop := hbl'.2 ⊤
        have hinf : ∀ i, finrank F ↥(K' i ⊓ ⊤) = finrank F ↥(K' i) := fun i =>
          congrArg (fun M : Submodule F V => finrank F ↥M) (inf_top_eq (K' i))
        have heq : (∑ i : Fin N', w' i * (finrank F ↥(K' i) : ℝ)) =
            ∑ i : Fin N', w' i * (finrank F ↥(K' i ⊓ ⊤) : ℝ) :=
          Finset.sum_congr rfl fun i _ => by rw [hinf i]
        rw [heq]; exact htop
    _ = (S.card : ℝ) * (finrank F V : ℝ) := by rw [finrank_top]

/-- Lower bound on `CBLInf F S` from any `Fin N`-indexed BL-feasible system. -/
lemma le_cblInf_of_blFeasible {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S : Finset V} {N : ℕ}
    {K : Fin N → Submodule F V} {w : Fin N → ℝ}
    (hbl : BLFeasible (F := F) K w) :
    (∑ i : Fin N, w i * (deltaInf S (K i) : ℝ)) ≤ CBLInf (F := F) S :=
  le_csSup (cblInfSet_bddAbove S) ⟨N, K, w, hbl, rfl⟩

/-- Lower bound on `CBL F ℓ S` from any `Fin N`-indexed BL-feasible system. -/
lemma le_cbl_of_blFeasible {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ℓ : ℕ} {S : Finset V} {N : ℕ}
    {K : Fin N → Submodule F V} {w : Fin N → ℝ}
    (hbl : BLFeasible (F := F) K w) :
    (∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ)) ≤ CBL (F := F) ℓ S := by
  unfold CBL
  apply le_csSup
  · refine ⟨(S.card : ℝ) * (finrank F V : ℝ), ?_⟩
    rintro _ ⟨N', K', w', hbl', rfl⟩
    have hsum_le : ∑ i : Fin N', w' i * (deltaEll ℓ S (K' i) : ℝ) ≤
        ∑ i : Fin N', w' i * ((S.card : ℝ) * (finrank F (K' i) : ℝ)) := by
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_left _ (hbl'.1 i)
      have hdle : deltaEll ℓ S (K' i) ≤ deltaInf S (K' i) := deltaEll_le_deltaInf ℓ S (K' i)
      by_cases h0 : finrank F (K' i) = 0
      · have hbot : K' i = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hd0 : deltaInf S (K' i) = 0 := by
          rw [hbot, deltaInf_eq_card_sub_mk]
          have himg : (S.image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card = S.card :=
            Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
          rw [himg, Nat.sub_self]
        have : deltaEll ℓ S (K' i) = 0 := by omega
        rw [this]; positivity
      · have h1 : (1 : ℝ) ≤ (finrank F (K' i) : ℝ) := by exact_mod_cast (by omega : 1 ≤ finrank F (K' i))
        have hle : (deltaEll ℓ S (K' i) : ℝ) ≤ (S.card : ℝ) := by
          have : deltaInf S (K' i) ≤ S.card := by rw [deltaInf_eq_card_sub_mk]; exact Nat.sub_le S.card _
          exact_mod_cast le_trans hdle this
        nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    calc _ ≤ _ := hsum_le
      _ = (S.card : ℝ) * ∑ i : Fin N', w' i * (finrank F (K' i) : ℝ) := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
      _ ≤ (S.card : ℝ) * (finrank F (⊤ : Submodule F V) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have htop := hbl'.2 ⊤
          have hfr : ∀ i, finrank F ↥(K' i ⊓ (⊤ : Submodule F V)) = finrank F ↥(K' i) := by
            intro i; rw [inf_top_eq]
          simp_rw [hfr] at htop
          exact htop
      _ = (S.card : ℝ) * (finrank F V : ℝ) := by rw [finrank_top]
  · exact ⟨N, K, w, hbl, rfl⟩

/-- If `(S.image K.mkQ).card ≤ ℓ`, then `deltaEll ℓ S K = deltaInf S K`. -/
lemma deltaEll_eq_deltaInf_of_card_le {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] {ℓ : ℕ} {S : Finset V} {K : Submodule F V}
    (hle : (S.image (Submodule.Quotient.mk (p := K))).card ≤ ℓ) :
    deltaEll ℓ S K = deltaInf S K := by
  apply le_antisymm (deltaEll_le_deltaInf ℓ S K)
  unfold deltaEll
  have hmem : S.image K.mkQ ∈ (S.image K.mkQ).powerset.filter (fun T => T.card ≤ ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hle⟩
  have hle_sup := Finset.le_sup (f := fun T => ∑ q ∈ T, (fiberCard S K q - 1)) hmem
  have hsum : ∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1) = deltaInf S K := by
    unfold deltaInf
    have hcard := Finset.card_eq_sum_card_fiberwise (s := S) (f := K.mkQ)
      (t := S.image K.mkQ) (fun _ hp => Finset.mem_image_of_mem _ hp)
    have hpos : ∀ q ∈ S.image K.mkQ, 1 ≤ fiberCard S K q := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact Finset.Nonempty.card_pos ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hones : (S.image K.mkQ).card = ∑ _ ∈ S.image K.mkQ, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hadd : (∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1)) + (S.image K.mkQ).card = S.card := by
      rw [hones, ← Finset.sum_add_distrib, hcard]
      exact Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hpos q hq)
    change (∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1)) = S.card - (S.image K.mkQ).card
    omega
  omega

/-- Lower bound on `deltaEll ℓ S K` from a single occupied coset `y` (when `1 ≤ ℓ`). -/
lemma deltaEll_ge_single {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Finset V} {K : Submodule F V}
    {y : V ⧸ K} (hy : y ∈ S.image K.mkQ) :
    fiberCard S K y - 1 ≤ deltaEll ℓ S K := by
  unfold deltaEll
  have hmem : ({y} : Finset (V ⧸ K)) ∈ (S.image K.mkQ).powerset.filter (fun T => T.card ≤ ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hy), by simpa⟩
  simpa using Finset.le_sup (f := fun T => ∑ q ∈ T, (fiberCard S K q - 1)) hmem

/-- Lower bound on `deltaEll ℓ S K` from two distinct occupied cosets `y₁ ≠ y₂` (when `2 ≤ ℓ`). -/
lemma deltaEll_ge_pair {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {S : Finset V} {K : Submodule F V}
    {y₁ y₂ : V ⧸ K} (hy₁ : y₁ ∈ S.image K.mkQ) (hy₂ : y₂ ∈ S.image K.mkQ) (hne : y₁ ≠ y₂) :
    (fiberCard S K y₁ - 1) + (fiberCard S K y₂ - 1) ≤ deltaEll ℓ S K := by
  unfold deltaEll
  have hmem : ({y₁, y₂} : Finset (V ⧸ K)) ∈ (S.image K.mkQ).powerset.filter (fun T => T.card ≤ ℓ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy₁ (Finset.singleton_subset_iff.mpr hy₂)),
      by rw [Finset.card_pair hne]; exact hℓ⟩
  simpa [Finset.sum_pair hne] using Finset.le_sup (f := fun T => ∑ q ∈ T, (fiberCard S K q - 1)) hmem

end StdAxes

/-! ### Theorem 3(1): Unified Statement and Tightness -/

section Theorem3Part1

variable {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Theorem 3(1)** (`thm:redundancy-dual`, upper bound):
If `r := affRedundancy F S` satisfies `r ≤ 2`, OR (`r = 3` and `|relSupportUnion S| ≤ 9`), then
`CBLInf F S ≤ affDim F S + 2 * r`. -/
theorem theorem_redundancy_dual_part1 {S : Finset V} (hSne : S.Nonempty)
    (hcase : affRedundancy F S ≤ 2 ∨ (affRedundancy F S = 3 ∧ (relSupportUnion (F := F) S).card ≤ 9)) :
    CBLInf (F := F) S ≤ (affDim F S : ℝ) + 2 * (affRedundancy F S : ℝ) := by
  rcases hcase with hle2 | ⟨hr3, hSR9⟩
  · obtain ⟨D, hD⟩ := theorem_redundancy_dual_r_le_2 S hle2
    exact le_trans (cblInf_le_of_dual D) hD
  · rw [hr3]; push_cast
    have := theorem_redundancy_dual_r3 hSne hr3 hSR9
    linarith

/-- **Theorem 3(1)** (`thm:redundancy-dual`, tightness):
For `r ∈ {0, 1, 2}` and `d₀ ≥ 2r`, over every field `F`, there exists a nonempty finite set
`S ⊂ F^{d₀}` with `affDim F S = d₀`, `affRedundancy F S = r`, and `CBLInf F S = d₀ + 2r`. -/
theorem theorem_redundancy_dual_tight (F : Type) [Field F] (r d₀ : ℕ)
    (hr : r ≤ 2) (hd₀ : 2 * r ≤ d₀) :
    ∃ S : Finset (Fin d₀ → F), S.Nonempty ∧
      affDim F S = d₀ ∧ affRedundancy F S = r ∧
      CBLInf (F := F) S = (d₀ : ℝ) + 2 * (r : ℝ) := by
  let e : Fin d₀ → (Fin d₀ → F) := fun i => Pi.single i (1 : F)
  let pairSum : Fin r → (Fin d₀ → F) := fun j =>
    e ⟨2 * j.val, by omega⟩ + e ⟨2 * j.val + 1, by omega⟩
  let S₀ : Finset (Fin d₀ → F) := {0}
  let S₁ : Finset (Fin d₀ → F) := Finset.univ.image e
  let S₂ : Finset (Fin d₀ → F) := Finset.univ.image pairSum
  let S : Finset (Fin d₀ → F) := S₀ ∪ S₁ ∪ S₂
  have h0S : (0 : Fin d₀ → F) ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have he_S : ∀ i : Fin d₀, e i ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hp_S : ∀ j : Fin r, pairSum j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have he_ne0 : ∀ i : Fin d₀, e i ≠ 0 := fun i h => by
    have := congrFun h i; simp [e, Pi.single_eq_same] at this
  have he_inj : Function.Injective e := fun i j h => by
    by_contra hne
    have := congrFun h i
    simp [e, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  have hp_inj : Function.Injective pairSum := fun j₁ j₂ h => by
    by_contra hne
    have := congrFun h ⟨2 * j₁.val, by omega⟩
    have h1 : (⟨2 * j₁.val, by omega⟩ : Fin d₀) ≠ ⟨2 * j₂.val, by omega⟩ := fun heq => hne (Fin.ext (by have := Fin.mk.inj heq; omega))
    have h2 : (⟨2 * j₁.val, by omega⟩ : Fin d₀) ≠ ⟨2 * j₂.val + 1, by omega⟩ := fun heq => by have := Fin.mk.inj heq; omega
    have h3 : (⟨2 * j₁.val, by omega⟩ : Fin d₀) ≠ ⟨2 * j₁.val + 1, by omega⟩ := fun heq => by have := Fin.mk.inj heq; omega
    simp [pairSum, e, Pi.single_eq_same, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3] at this
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rw [Finset.mem_singleton.mp hx0] at hx1
    rcases Finset.mem_image.mp hx1 with ⟨i, _, hi⟩
    exact he_ne0 i hi
  have hdisj012 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]; intro x hx01 hx2
    rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1
    · have h0 : pairSum j = 0 := Finset.mem_singleton.mp hx0
      have := congrFun h0 ⟨2 * j.val, by omega⟩
      have h3 : (⟨2 * j.val, by omega⟩ : Fin d₀) ≠ ⟨2 * j.val + 1, by omega⟩ := fun h => by have := Fin.mk.inj h; omega
      simp [pairSum, e, Pi.single_eq_same, Pi.single_eq_of_ne h3] at this
    · rcases Finset.mem_image.mp hx1 with ⟨i, _, hi⟩
      have hj_lt : j.val < r := j.isLt
      by_cases h : i.val = 2 * j.val
      · have hne : (⟨2 * j.val + 1, by omega⟩ : Fin d₀) ≠ i := fun heq => by
          have hval : 2 * j.val + 1 = i.val := congrArg Fin.val heq
          omega
        have := congrFun hi ⟨2 * j.val + 1, by omega⟩
        simp [pairSum, e, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      · have hne : (⟨2 * j.val, by omega⟩ : Fin d₀) ≠ i := fun heq => h (congrArg Fin.val heq).symm
        have := congrFun hi ⟨2 * j.val, by omega⟩
        simp [pairSum, e, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  have hScard : S.card = 1 + d₀ + r := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
    rw [Finset.card_singleton, Finset.card_image_of_injective _ he_inj,
      Finset.card_image_of_injective _ hp_inj, Finset.card_fin, Finset.card_fin]
  have haffDim : affDim F S = d₀ := by
    unfold affDim
    have htop : affDiffSpan F S = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v = ∑ i : Fin d₀, v i • e i := by
        ext k; simp [e, Finset.sum_apply, Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨e i, he_S i, 0, h0S, (sub_zero (e i)).symm⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have haffRed : affRedundancy F S = r := by
    unfold affRedundancy; rw [hScard, haffDim]; omega
  have hup : CBLInf (F := F) S ≤ (d₀ : ℝ) + 2 * (r : ℝ) := by
    have h := theorem_redundancy_dual_part1 (F := F) hSne (Or.inl (by omega))
    rw [haffDim, haffRed] at h; exact h
  have hlow : (d₀ : ℝ) + 2 * (r : ℝ) ≤ CBLInf (F := F) S := by
    have hbl := blFeasible_stdAxes F d₀
    have hle := le_cblInf_of_blFeasible (S := S) hbl
    simp only [one_mul] at hle
    have hdelta_ge : ∀ i : Fin d₀, (if i.val < 2 * r then 2 else 1) ≤ deltaInf S (F ∙ e i) := by
      intro i
      rw [deltaInf_eq_card_sub_mk]
      have h0_eq : Submodule.Quotient.mk (p := F ∙ e i) (e i) = Submodule.Quotient.mk (p := F ∙ e i) 0 :=
        (Submodule.Quotient.eq _).mpr (by rw [sub_zero]; exact Submodule.mem_span_singleton_self (e i))
      split_ifs with hi
      · let j : Fin r := ⟨i.val / 2, by omega⟩
        let i' : Fin d₀ := if i.val % 2 = 0 then ⟨2 * j.val + 1, by omega⟩ else ⟨2 * j.val, by omega⟩
        have hp_eq : Submodule.Quotient.mk (p := F ∙ e i) (pairSum j) = Submodule.Quotient.mk (p := F ∙ e i) (e i') := by
          rw [Submodule.Quotient.eq]
          have hsub : pairSum j - e i' = e i := by
            dsimp [pairSum, i', j]
            split_ifs with hmod
            · have hi_eq : (⟨2 * (i.val / 2), by omega⟩ : Fin d₀) = i := Fin.ext (by simp; omega)
              rw [hi_eq]; abel
            · have hi_eq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin d₀) = i := Fin.ext (by simp; omega)
              rw [hi_eq]; abel
          rw [hsub]; exact Submodule.mem_span_singleton_self (e i)
        have hsub_img : S.image (Submodule.Quotient.mk (p := F ∙ e i)) ⊆
            (S \ {e i, pairSum j}).image (Submodule.Quotient.mk (p := F ∙ e i)) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          by_cases h1 : p = e i
          · subst h1; rw [h0_eq]
            refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨h0S, ?_⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨(he_ne0 i).symm, fun h => ?_⟩
            exact (Finset.disjoint_left.mp hdisj012 (Finset.mem_union_left _ (Finset.mem_singleton_self 0)))
              (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
          · by_cases h2 : p = pairSum j
            · subst h2; rw [hp_eq]
              refine Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨he_S i', ?_⟩)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => ?_, fun h => ?_⟩
              · have hii' : i' = i := he_inj h
                have : i'.val = i.val := congrArg Fin.val hii'
                dsimp [i', j] at this; split_ifs at this <;> simp at this <;> omega
              · exact (Finset.disjoint_left.mp hdisj012 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i'))))
                  (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
            · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hp, by simp [h1, h2]⟩)
        have hne_ep : e i ≠ pairSum j := fun h =>
          (Finset.disjoint_left.mp hdisj012 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
            (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hpair_sub : ({e i, pairSum j} : Finset _) ⊆ S :=
          Finset.insert_subset (he_S i) (Finset.singleton_subset_iff.mpr (hp_S j))
        have hcard_le : (S.image (Submodule.Quotient.mk (p := F ∙ e i))).card ≤ S.card - 2 := by
          calc _ ≤ ((S \ {e i, pairSum j}).image (Submodule.Quotient.mk (p := F ∙ e i))).card := Finset.card_le_card hsub_img
            _ ≤ (S \ {e i, pairSum j}).card := Finset.card_image_le
            _ = S.card - 2 := by rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne_ep]
        have hS2 : 2 ≤ S.card := by omega
        omega
      · have hsub_img : S.image (Submodule.Quotient.mk (p := F ∙ e i)) ⊆
            (S.erase (e i)).image (Submodule.Quotient.mk (p := F ∙ e i)) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          by_cases h1 : p = e i
          · subst h1; rw [h0_eq]
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨(he_ne0 i).symm, h0S⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h1, hp⟩)
        have hcard_le : (S.image (Submodule.Quotient.mk (p := F ∙ e i))).card ≤ S.card - 1 := by
          calc _ ≤ ((S.erase (e i)).image (Submodule.Quotient.mk (p := F ∙ e i))).card := Finset.card_le_card hsub_img
            _ ≤ (S.erase (e i)).card := Finset.card_image_le
            _ = S.card - 1 := Finset.card_erase_of_mem (he_S i)
        have hS1 : 1 ≤ S.card := by omega
        omega
    have hsum_nat : d₀ + 2 * r ≤ ∑ i : Fin d₀, deltaInf S (F ∙ e i) := by
      have h1 : (∑ i : Fin d₀, if i.val < 2 * r then 2 else 1) ≤ ∑ i : Fin d₀, deltaInf S (F ∙ e i) :=
        Finset.sum_le_sum fun i _ => hdelta_ge i
      have h2 : (∑ i : Fin d₀, if i.val < 2 * r then 2 else 1) = d₀ + 2 * r := by
        have hsplit : ∀ i : Fin d₀, (if i.val < 2 * r then 2 else 1) = 1 + (if i.val < 2 * r then 1 else 0) := by
          intro i; split_ifs <;> rfl
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_boole, Nat.cast_id]
        have hcard : (Finset.univ.filter fun i : Fin d₀ => i.val < 2 * r).card = 2 * r := by
          have heq : (Finset.univ.filter fun i : Fin d₀ => i.val < 2 * r) =
              (Finset.univ : Finset (Fin (2 * r))).image (fun j => ⟨j.val, by omega⟩) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact j.isLt
          rw [heq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (Fin.mk.inj h)), Finset.card_fin]
        exact hcard
      omega
    have hsum_real : (d₀ : ℝ) + 2 * (r : ℝ) ≤ ∑ i : Fin d₀, (deltaInf S (F ∙ e i) : ℝ) := by
      exact_mod_cast hsum_nat
    exact le_trans hsum_real hle
  exact ⟨S, hSne, haffDim, haffRed, le_antisymm hup hlow⟩

end Theorem3Part1

/-! ### Theorem 3(2): Sharp `(3, 2)` Bounds, Tightness at `d₀ = 4`, and Folding Threshold eq. (14) -/

section Theorem3Part2

/-- **Theorem 3(2), dimension-stratified CBL bound for `(3, 2)` (`m = 9`)**:
For any 9-point set `S` over an arbitrary field `F` with `d₀ := affDim F S`,
if `d₀ ∈ {4, 5, 6, 7, 8}` then `CBL F 3 S ≤ 16 - d₀` (and for `d₀ ≤ 4`, `CBL F 3 S ≤ 12`). -/
theorem theorem_redundancy_dual_cbl39 {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {S : Finset V} (hS9 : S.card = 9) :
    (affDim F S ≤ 4 → CBL (F := F) 3 S ≤ 12) ∧
    (4 ≤ affDim F S → CBL (F := F) 3 S ≤ 16 - (affDim F S : ℝ)) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hd_le8 : affDim F S ≤ 8 := by
    have h4 := image_mkQ_card_ge_affDim_sub hSne (⊥ : Submodule F V)
    have hbot : finrank F ↥((⊥ : Submodule F V) ⊓ affDiffSpan F S) = 0 := by rw [bot_inf_eq, finrank_bot]
    have himg : (S.image (Submodule.Quotient.mk (p := (⊥ : Submodule F V)))).card = S.card :=
      Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
    rw [hbot, Nat.sub_zero, himg] at h4; unfold affDim; omega
  have h12 : CBL (F := F) 3 S ≤ 12 := by
    unfold CBL
    apply csSup_le
    · refine ⟨0, 0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun _ => by simp⟩, by simp⟩
    · rintro _ ⟨N, K, w, hbl, rfl⟩
      have h := theorem_delta_bl_bound (F := F) 3 (by omega) S K w hbl
      rw [hS9, F_rec_3_9] at h; exact_mod_cast h
  refine ⟨fun _ => h12, fun hd4 => ?_⟩
  by_cases heq4 : affDim F S = 4
  · rw [heq4]; norm_num; exact h12
  · have hge5 : 5 ≤ affDim F S := by omega
    have hr_le3 : affRedundancy F S ≤ 3 := by unfold affRedundancy; omega
    have hSR_le9 : (relSupportUnion (F := F) S).card ≤ 9 :=
      le_trans (Finset.card_le_card (relSupportUnion_subset S)) (le_of_eq hS9)
    have hcase : affRedundancy F S ≤ 2 ∨ (affRedundancy F S = 3 ∧ (relSupportUnion (F := F) S).card ≤ 9) := by
      by_cases h2 : affRedundancy F S ≤ 2
      · exact Or.inl h2
      · exact Or.inr ⟨by omega, hSR_le9⟩
    have hinf := theorem_redundancy_dual_part1 hSne hcase
    have hle := le_trans (cbl_le_cblInf 3 S (cblInfSet_bddAbove S)) hinf
    have hred_eq : affDim F S + affRedundancy F S = 8 := by unfold affRedundancy; omega
    have hred_r : (affDim F S : ℝ) + (affRedundancy F S : ℝ) = 8 := by exact_mod_cast hred_eq
    linarith

/-- **Theorem 3(2), field-independent tightness ceiling `CBL(3, 9; 4) = 12`**:
Over every field `F`, the 9-point grid `S = {0, e₀, e₁} + {0, e₂, e₃} ⊂ F⁴` has
`|S| = 9`, `affDim F S = 4`, and `CBL F 3 S = 12`. -/
theorem theorem_redundancy_dual_cbl39_tight (F : Type) [Field F] :
    ∃ S : Finset (Fin 4 → F), S.card = 9 ∧ affDim F S = 4 ∧ CBL (F := F) 3 S = 12 := by
  let e : Fin 4 → (Fin 4 → F) := fun i => Pi.single i (1 : F)
  let a : Fin 3 → (Fin 4 → F) := fun i =>
    if i = 0 then 0 else if i = 1 then e 0 else e 1
  let b : Fin 3 → (Fin 4 → F) := fun j =>
    if j = 0 then 0 else if j = 1 then e 2 else e 3
  let g : Fin 3 × Fin 3 → (Fin 4 → F) := fun p => a p.1 + b p.2
  have hg_inj : Function.Injective g := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hc0 := congrFun h 0; have hc1 := congrFun h 1
    have hc2 := congrFun h 2; have hc3 := congrFun h 3
    have hi : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [g, a, b, e, Pi.single_apply] at hc0 hc1 ⊢
    have hj : j₁ = j₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [g, a, b, e, Pi.single_apply] at hc2 hc3 ⊢
    exact Prod.ext hi hj
  let S : Finset (Fin 4 → F) := Finset.univ.image g
  have hS9 : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have haffDim : affDim F S = 4 := by
    unfold affDim
    have h0S : (0 : Fin 4 → F) ∈ S := Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by simp [g, a, b]⟩
    have he_S : ∀ k : Fin 4, e k ∈ S := fun k => by
      fin_cases k
      · exact Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, by simp [g, a, b]⟩
      · exact Finset.mem_image.mpr ⟨(2, 0), Finset.mem_univ _, by simp [g, a, b]⟩
      · exact Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, by simp [g, a, b]⟩
      · exact Finset.mem_image.mpr ⟨(0, 2), Finset.mem_univ _, by simp [g, a, b]⟩
    have htop : affDiffSpan F S = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v = ∑ k : Fin 4, v k • e k := by ext i; simp [e, Finset.sum_apply, Pi.single_apply]
      rw [hv]; refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨e k, he_S k, 0, h0S, (sub_zero (e k)).symm⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hup : CBL (F := F) 3 S ≤ 12 := (theorem_redundancy_dual_cbl39 hS9).1 (by omega)
  let K₀ : Submodule F (Fin 4 → F) := Submodule.span F {e 0, e 1}
  let K₁ : Submodule F (Fin 4 → F) := Submodule.span F {e 2, e 3}
  have hK_disj : K₀ ⊓ K₁ = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv0, hv1⟩
    dsimp [K₀, K₁] at hv0 hv1
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hv0 hv1
    rcases hv0 with ⟨c0, c1, hv0⟩; rcases hv1 with ⟨c2, c3, hv1⟩
    ext k; fin_cases k
    · have := congrFun hv1 0; simp [e] at this; exact this.symm
    · have := congrFun hv1 1; simp [e] at this; exact this.symm
    · have := congrFun hv0 2; simp [e] at this; exact this.symm
    · have := congrFun hv0 3; simp [e] at this; exact this.symm
  have hbl : BLFeasible (F := F) (fun j : Fin 2 => if j = 0 then K₀ else K₁) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, fun U => ?_⟩
    rw [Fin.sum_univ_two]; simp only [one_mul, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (K₀ ⊓ U) (K₁ ⊓ U)
    have hinf : (K₀ ⊓ U) ⊓ (K₁ ⊓ U) = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨⟨h0, _⟩, ⟨h1, _⟩⟩
      exact hK_disj ▸ (⟨h0, h1⟩ : v ∈ K₀ ⊓ K₁)
    have hsup : finrank F ↥((K₀ ⊓ U) ⊔ (K₁ ⊓ U)) ≤ finrank F U :=
      Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
    rw [hinf, finrank_bot, add_zero] at h
    exact_mod_cast (by omega : finrank F ↥(K₀ ⊓ U) + finrank F ↥(K₁ ⊓ U) ≤ finrank F U)
  have hd0 : deltaEll 3 S K₀ = 6 := by
    have hle : (S.image (Submodule.Quotient.mk (p := K₀))).card ≤ 3 := by
      have hsub : S.image (Submodule.Quotient.mk (p := K₀)) ⊆ Finset.univ.image (fun j : Fin 3 => Submodule.Quotient.mk (p := K₀) (b j)) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, _, rfl⟩
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
        rw [Submodule.Quotient.eq]; change b j - (a i + b j) ∈ K₀
        have : b j - (a i + b j) = -a i := by abel
        rw [this]; apply K₀.neg_mem
        fin_cases i
        · exact K₀.zero_mem
        · exact Submodule.subset_span (by simp [a])
        · exact Submodule.subset_span (by simp [a])
      calc _ ≤ (Finset.univ.image (fun j : Fin 3 => Submodule.Quotient.mk (p := K₀) (b j))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := Finset.card_fin 3
    have heq := deltaEll_eq_deltaInf_of_card_le (ℓ := 3) (S := S) (K := K₀) hle
    rw [heq, deltaInf_eq_card_sub_mk, hS9]
    have hge : 3 ≤ (S.image (Submodule.Quotient.mk (p := K₀))).card := by
      have hinj : Function.Injective (fun j : Fin 3 => Submodule.Quotient.mk (p := K₀) (b j)) := by
        intro j₁ j₂ hj
        have hmem : b j₁ - b j₂ ∈ K₀ := (Submodule.Quotient.eq K₀).mp hj
        rw [Submodule.mem_span_pair] at hmem; rcases hmem with ⟨c0, c1, hc⟩
        have hc2 := congrFun hc 2; have hc3 := congrFun hc 3
        fin_cases j₁ <;> fin_cases j₂ <;> simp [b, e] at hc2 hc3 ⊢
      calc 3 = (Finset.univ.image (fun j : Fin 3 => Submodule.Quotient.mk (p := K₀) (b j))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ (S.image (Submodule.Quotient.mk (p := K₀))).card := by
            apply Finset.card_le_card; intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            exact Finset.mem_image.mpr ⟨g (0, j), Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [g, a]⟩
    omega
  have hd1 : deltaEll 3 S K₁ = 6 := by
    have hle : (S.image (Submodule.Quotient.mk (p := K₁))).card ≤ 3 := by
      have hsub : S.image (Submodule.Quotient.mk (p := K₁)) ⊆ Finset.univ.image (fun i : Fin 3 => Submodule.Quotient.mk (p := K₁) (a i)) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hp with ⟨⟨i, j⟩, _, rfl⟩
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
        rw [Submodule.Quotient.eq]; change a i - (a i + b j) ∈ K₁
        have : a i - (a i + b j) = -b j := by abel
        rw [this]; apply K₁.neg_mem
        fin_cases j
        · exact K₁.zero_mem
        · exact Submodule.subset_span (by simp [b])
        · exact Submodule.subset_span (by simp [b])
      calc _ ≤ (Finset.univ.image (fun i : Fin 3 => Submodule.Quotient.mk (p := K₁) (a i))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := Finset.card_fin 3
    have heq := deltaEll_eq_deltaInf_of_card_le (ℓ := 3) (S := S) (K := K₁) hle
    rw [heq, deltaInf_eq_card_sub_mk, hS9]
    have hge : 3 ≤ (S.image (Submodule.Quotient.mk (p := K₁))).card := by
      have hinj : Function.Injective (fun i : Fin 3 => Submodule.Quotient.mk (p := K₁) (a i)) := by
        intro i₁ i₂ hi
        have hmem : a i₁ - a i₂ ∈ K₁ := (Submodule.Quotient.eq K₁).mp hi
        rw [Submodule.mem_span_pair] at hmem; rcases hmem with ⟨c2, c3, hc⟩
        have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
        fin_cases i₁ <;> fin_cases i₂ <;> simp [a, e] at hc0 hc1 ⊢
      calc 3 = (Finset.univ.image (fun i : Fin 3 => Submodule.Quotient.mk (p := K₁) (a i))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ (S.image (Submodule.Quotient.mk (p := K₁))).card := by
            apply Finset.card_le_card; intro y hy
            rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
            exact Finset.mem_image.mpr ⟨g (i, 0), Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [g, b]⟩
    omega
  have hlow : (12 : ℝ) ≤ CBL (F := F) 3 S := by
    have h := le_cbl_of_blFeasible (ℓ := 3) (S := S) hbl
    rw [Fin.sum_univ_two] at h
    simp only [one_mul, ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false] at h
    rw [hd0, hd1] at h; norm_num at h; exact h
  exact ⟨S, hS9, haffDim, le_antisymm hup hlow⟩

/-- Helper: translating a finite set `S` by `-p₀` into `affDiffSpan F S` preserves cardinality,
has `affDim` equal to `finrank F (affDiffSpan F S)`, and satisfies `finrank ≤ S.card - 1`. -/
private lemma translated_subset_props {F : Type} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [DecidableEq V] {S : Finset V} {p₀ : V} (hp₀ : p₀ ∈ S)
    [FiniteDimensional F ↥(affDiffSpan F S)] :
    let S_sub : Finset ↥(affDiffSpan F S) :=
      S.attach.image fun f => ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
    S_sub.card = S.card ∧ affDim F S_sub = finrank F ↥(affDiffSpan F S) ∧
    finrank F ↥(affDiffSpan F S) ≤ S.card - 1 := by
  intro S_sub
  have hinj : Function.Injective (fun f : S => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)) := by
    intro a b h
    have hv : a.val - p₀ = b.val - p₀ := congrArg Subtype.val h
    exact Subtype.ext (sub_left_inj.mp hv)
  have hcard : S_sub.card = S.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have htop : affDiffSpan F S_sub = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem : ∀ w (hw : w ∈ affDiffSpan F S), (⟨w, hw⟩ : affDiffSpan F S) ∈ affDiffSpan F S_sub := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        let a' : affDiffSpan F S := ⟨a - p₀, Submodule.subset_span ⟨a, ha, p₀, hp₀, rfl⟩⟩
        let b' : affDiffSpan F S := ⟨b - p₀, Submodule.subset_span ⟨b, hb, p₀, hp₀, rfl⟩⟩
        have ha' : a' ∈ S_sub := Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
        have hb' : b' ∈ S_sub := Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
        have heq : (⟨a - b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩⟩ : affDiffSpan F S) = a' - b' := by
          apply Subtype.ext; dsimp [a', b']; abel
        rw [heq]; exact Submodule.subset_span ⟨a', ha', b', hb', rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ ihx ihy; exact Submodule.add_mem _ ihx ihy
      · intro c x _ ihx; exact Submodule.smul_mem _ c ihx
    exact hmem v.val v.property
  have hdim : affDim F S_sub = finrank F ↥(affDiffSpan F S) := by
    unfold affDim; rw [htop, finrank_top]
  have hle : finrank F ↥(affDiffSpan F S) ≤ S.card - 1 := by
    have hSne : S_sub.Nonempty := ⟨⟨p₀ - p₀, Submodule.subset_span ⟨p₀, hp₀, p₀, hp₀, rfl⟩⟩,
      Finset.mem_image.mpr ⟨⟨p₀, hp₀⟩, Finset.mem_attach _ _, rfl⟩⟩
    have h4 := image_mkQ_card_ge_affDim_sub (F := F) hSne (⊥ : Submodule F ↥(affDiffSpan F S))
    have hbot : finrank F ↥((⊥ : Submodule F ↥(affDiffSpan F S)) ⊓ affDiffSpan F S_sub) = 0 := by rw [bot_inf_eq, finrank_bot]
    have himg : (S_sub.image (Submodule.Quotient.mk (p := (⊥ : Submodule F ↥(affDiffSpan F S))))).card = S_sub.card :=
      Finset.card_image_of_injective _ fun a b h => sub_eq_zero.mp ((Submodule.Quotient.eq ⊥).mp h)
    rw [hbot, Nat.sub_zero, himg, hcard] at h4
    unfold affDim at hdim; omega
  exact ⟨hcard, hdim, hle⟩

/-- **Theorem 3(2), sharp folding threshold eq. (14)** for `(3, 2)`:
For every `0 < R < 1/2`, `0 < ε < Phi 3 2 R`, `s ≥ max 15 (3 + ⌈4R / ε⌉)`, every `ValidFRS`
with `k = ⌊R * s * n⌋ ≥ 1`, the FRS code is `(Phi 3 2 R - ε, 3, 8)`-list-recoverable. -/
theorem theorem_redundancy_dual_fold_32 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {R ε : ℝ} (hR0 : 0 < R) (hR : R < 1 / 2) (hε0 : 0 < ε) (hε : ε < Phi 3 2 R)
    {s n : ℕ} (hs15 : 15 ≤ s) (hs_eps : (3 : ℝ) + 4 * R / ε ≤ (s : ℝ))
    {γ : F} {α : Fin n → F} (hvalid : ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α) :
    IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α (Phi 3 2 R - ε) 3 8 := by
  let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
  have hn_pos : 0 < n := hvalid.hn
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs_r : (15 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs15
  intro Slist hSlist Mset hMset_deg hMset_miss
  by_contra hgt; push Not at hgt
  obtain ⟨S, hS_sub, hS9⟩ := Finset.exists_subset_card_eq (show 9 ≤ Mset.card by omega)
  have hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k := fun f hf => hMset_deg f (hS_sub hf)
  have hS_miss : ∀ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) ≤ (Phi 3 2 R - ε) * (n : ℝ) :=
    fun f hf => hMset_miss f (hS_sub hf)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hSne
  by_cases hk1 : k = 1
  · -- k = 1: constant polynomials give pairwise distinct codewords at every block!
    have hsum_hits : ∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist ≤ 3 * n := by
      have hrew : ∀ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist =
          ∑ i : Fin n, (if frsCodeword (s := s) γ α f i ∈ Slist i then 1 else 0) := fun f _ => by
        unfold frsHitCount; rw [Finset.sum_boole, Nat.cast_id]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      calc ∑ i : Fin n, ∑ f ∈ S, (if frsCodeword (s := s) γ α f i ∈ Slist i then 1 else 0)
          ≤ ∑ i : Fin n, 3 := by
            apply Finset.sum_le_sum; intro i _
            have hcard_le : (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card ≤ (Slist i).card := by
              have hinj : Set.InjOn (fun f : Polynomial F => frsCodeword (s := s) γ α f i)
                  ((S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i) : Set _) := by
                intro f₁ hf₁ f₂ hf₂ heq
                have hf1 := hS_deg f₁ (Finset.mem_filter.mp hf₁).1
                have hf2 := hS_deg f₂ (Finset.mem_filter.mp hf₂).1
                have h1 : f₁.natDegree = 0 := by
                  have := Polynomial.mem_degreeLT.mp hf1; rw [hk1] at this
                  by_cases hz : f₁ = 0; · simp [hz]
                  · exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hz] at this))
                have h2 : f₂.natDegree = 0 := by
                  have := Polynomial.mem_degreeLT.mp hf2; rw [hk1] at this
                  by_cases hz : f₂ = 0; · simp [hz]
                  · exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hz] at this))
                have hev : f₁.eval (α i) = f₂.eval (α i) := by
                  have := congrFun heq ⟨0, by omega⟩; simpa [frsCodeword] using this
                rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.eq_C_of_natDegree_eq_zero h2] at hev ⊢
                simpa using hev
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
                exact (Finset.mem_filter.mp hf).2
            rw [Finset.sum_boole, Nat.cast_id]; exact le_trans hcard_le (hSlist i)
        _ = 3 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hsum_miss : 6 * n ≤ ∑ f ∈ S, frsMissCount (frsCodeword (s := s) γ α f) Slist := by
      have htot : ∑ f ∈ S, (frsHitCount (frsCodeword (s := s) γ α f) Slist + frsMissCount (frsCodeword (s := s) γ α f) Slist) = 9 * n := by
        have hper : ∀ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist + frsMissCount (frsCodeword (s := s) γ α f) Slist = n := fun f _ => by
          unfold frsHitCount frsMissCount
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl hper, Finset.sum_const, hS9, smul_eq_mul]
      rw [Finset.sum_add_distrib] at htot; omega
    have hsum_ub : (∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ)) ≤ 9 * ((Phi 3 2 R - ε) * (n : ℝ)) := by
      calc _ ≤ ∑ _ ∈ S, ((Phi 3 2 R - ε) * (n : ℝ)) := Finset.sum_le_sum hS_miss
        _ = 9 * ((Phi 3 2 R - ε) * (n : ℝ)) := by rw [Finset.sum_const, hS9, nsmul_eq_mul]; norm_num
    have hsum_lb : (6 : ℝ) * (n : ℝ) ≤ ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) := by exact_mod_cast hsum_miss
    have hPhi : Phi 3 2 R = 2 / 3 - 4 / 3 * R := by unfold Phi; ring
    nlinarith
  · have hk2 : 2 ≤ k := by have := hvalid.hk_pos; omega
    haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
    haveI : FiniteDimensional F ↥(affDiffSpan F S) :=
      Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
    let d₀ := finrank F ↥(affDiffSpan F S)
    obtain ⟨hSub_card, hSub_dim, hd₀_le⟩ := translated_subset_props (F := F) hp₀
    have hd₀_le8 : d₀ ≤ 8 := by dsimp [d₀]; omega
    let B : ℝ := if d₀ ≤ 4 then 12 else 16 - (d₀ : ℝ)
    have hB_bound : ∀ (N : ℕ) (K : Fin N → Submodule F ↥(affDiffSpan F S)) (w : Fin N → ℝ),
        BLFeasible K w →
        ∑ i : Fin N, w i *
          (deltaEll 3 (S.attach.image fun f => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)) (K i) : ℝ) ≤ B := by
      intro N K w hbl
      let T_sub : Finset ↥(affDiffSpan F S) := S.attach.image fun f => ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
      have h1 := le_cbl_of_blFeasible (ℓ := 3) (S := T_sub) hbl
      have hSub9 : T_sub.card = 9 := by convert hSub_card.trans hS9
      have hSub_dim' : affDim F T_sub = d₀ := by convert hSub_dim
      dsimp [B]
      split_ifs with hd4
      · exact le_trans h1 ((theorem_redundancy_dual_cbl39 (F := F) hSub9).1 (hSub_dim'.trans_le hd4))
      · have h2 := (theorem_redundancy_dual_cbl39 (F := F) hSub9).2 (by omega)
        have hdim_r : (affDim F T_sub : ℝ) = (d₀ : ℝ) := by exact_mod_cast hSub_dim'
        linarith
    have hwr := (lemma_wronskian_hit_miss_bound (F := F) (ℓ := 3) hvalid hk2 S hS_deg p₀ hp₀ (by omega) B hB_bound Slist hSlist).2
    rcases hwr with ⟨f, hfS, hmiss_lb⟩
    have hf_ub := hS_miss f hfS
    have hratio : B / ((s - d₀ + 1 : ℕ) : ℝ) ≤ 12 / ((s : ℝ) - 3) := by
      have hden_pos : (0 : ℝ) < ((s - d₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - d₀ + 1)
      have hs3_pos : (0 : ℝ) < (s : ℝ) - 3 := by linarith
      rw [div_le_div_iff₀ hden_pos hs3_pos]
      have hden_eq : ((s - d₀ + 1 : ℕ) : ℝ) = (s : ℝ) - (d₀ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : d₀ ≤ s), Nat.cast_one]
      rw [hden_eq]; dsimp [B]
      split_ifs with hd4
      · have hd_r : (d₀ : ℝ) ≤ 4 := by exact_mod_cast hd4
        nlinarith
      · have hd_r : (4 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ d₀)
        nlinarith
    have hk_lt : ((k - 1 : ℕ) : ℝ) < R * (s : ℝ) * (n : ℝ) := by
      have h1 : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hterm_lt : ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B <
        12 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 3) := by
      have h1 : ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B =
          (B / ((s - d₀ + 1 : ℕ) : ℝ)) * ((k - 1 : ℕ) : ℝ) := by ring
      have h2 : 12 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 3) =
          (12 / ((s : ℝ) - 3)) * (R * (s : ℝ) * (n : ℝ)) := by ring
      rw [h1, h2]
      calc _ ≤ (12 / ((s : ℝ) - 3)) * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        _ < (12 / ((s : ℝ) - 3)) * (R * (s : ℝ) * (n : ℝ)) := mul_lt_mul_of_pos_left hk_lt (div_pos (by norm_num) (by linarith))
    have h4R_le : 4 * R / ((s : ℝ) - 3) ≤ ε := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (s : ℝ) - 3)]
      have h1 : 4 * R / ε ≤ (s : ℝ) - 3 := by linarith
      linarith [(div_le_iff₀ hε0).mp h1]
    have h9eps : 36 * R / ((s : ℝ) - 3) ≤ 9 * ε := by
      have : 36 * R / ((s : ℝ) - 3) = 9 * (4 * R / ((s : ℝ) - 3)) := by ring
      linarith
    have h12_eq : 12 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 3) =
        (12 * R + 36 * R / ((s : ℝ) - 3)) * (n : ℝ) := by
      have hs3 : (s : ℝ) - 3 ≠ 0 := by linarith
      field_simp [hs3]; ring
    have hPhi : Phi 3 2 R = 2 / 3 - 4 / 3 * R := by unfold Phi; ring
    rw [hS9] at hmiss_lb
    dsimp [k, d₀] at hterm_lt
    push_cast at hmiss_lb hterm_lt
    nlinarith

/-- **Corollary**: `rhoStar R 3 2 = Phi 3 2 R` for every `0 < R < 1/2`. -/
theorem rhoStar_3_2_eq_Phi {R : ℝ} (hR0 : 0 < R) (hR : R < 1 / 2) :
    rhoStar R 3 2 = Phi 3 2 R := by
  have hPhi_pos : 0 < Phi 3 2 R := by unfold Phi; linarith
  have hPhi_lt1 : Phi 3 2 R < 1 := by unfold Phi; linarith
  have hle : rhoStar R 3 2 ≤ Phi 3 2 R :=
    rhoStar_le_Phi 3 2 (by omega) (by omega) R hR0 (by norm_num; linarith)
  have hge : Phi 3 2 R ≤ rhoStar R 3 2 := by
    have hmin : min (Phi 3 2 R) 1 = Phi 3 2 R := min_eq_left (le_of_lt hPhi_lt1)
    rw [← hmin]
    apply le_rhoStar_of_forall_lt (le_of_lt hPhi_pos)
    intro ρ hρ0 hρlt hρ1
    let ε := Phi 3 2 R - ρ
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hε_lt : ε ≤ Phi 3 2 R := by dsimp [ε]; linarith
    -- Use ε' = min (ε) (Phi 3 2 R / 2) so 0 < ε' < Phi 3 2 R and ρ ≤ Phi 3 2 R - ε'
    let ε' := min ε (Phi 3 2 R / 2)
    have hε'0 : 0 < ε' := lt_min hε0 (by linarith)
    have hε'_lt : ε' < Phi 3 2 R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨hρ0, hρ1, max 15 (3 + Nat.ceil (4 * R / ε')), fun s hs => ?_⟩
    refine ⟨Nat.ceil (1 / (R * (s : ℝ))), fun n hn F _ _ _ γ α hvalid => ?_⟩
    have h15 : 15 ≤ s := le_trans (le_max_left _ _) hs
    have hs_eps : (3 : ℝ) + 4 * R / ε' ≤ (s : ℝ) := by
      have h1 : 3 + Nat.ceil (4 * R / ε') ≤ s := le_trans (le_max_right _ _) hs
      have h2 : (3 : ℝ) + (Nat.ceil (4 * R / ε') : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
      have h3 : 4 * R / ε' ≤ (Nat.ceil (4 * R / ε') : ℝ) := Nat.le_ceil _
      linarith
    have hlr := theorem_redundancy_dual_fold_32 hR0 hR hε'0 hε'_lt h15 hs_eps hvalid
    intro Slist hSlist Mset hMset_deg hMset_miss
    refine hlr Slist hSlist Mset hMset_deg fun f hf => le_trans (hMset_miss f hf) ?_
    have hρ_le : ρ ≤ Phi 3 2 R - ε' := by
      have : ε' ≤ ε := min_le_left _ _
      dsimp [ε] at this; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_antisymm hle hge

end Theorem3Part2

/-! ### Theorem 3(3): Sharp `(2, 3)` Bounds, Tightness at `d₀ = 5`, and Folding Threshold eq. (15) -/

section Theorem3Part3

/-- **Theorem 3(3), field-independent tightness witness `9 ≤ CBL(2, 8; 5)`**:
Over every field `F`, the 8-point set `{0, e₀, e₁, e₀+e₁, e₂, e₃, e₂+e₃, e₄} ⊂ F⁵` has
`|S| = 8`, `affDim F S = 5`, and `9 ≤ CBL F 2 S`. -/
theorem theorem_redundancy_dual_cbl28_lb (F : Type) [Field F] :
    ∃ S : Finset (Fin 5 → F), S.card = 8 ∧ affDim F S = 5 ∧ (9 : ℝ) ≤ CBL (F := F) 2 S := by
  let e : Fin 5 → (Fin 5 → F) := fun i => Pi.single i (1 : F)
  let pts : Fin 8 → (Fin 5 → F) := ![0, e 0, e 1, e 0 + e 1, e 2, e 3, e 2 + e 3, e 4]
  have hpts_inj : Function.Injective pts := by
    intro i j h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
    fin_cases i <;> fin_cases j <;> simp [pts, e] at h0 h1 h2 h3 h4 ⊢
  let S : Finset (Fin 5 → F) := Finset.univ.image pts
  have hS8 : S.card = 8 := by rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have h0S : (0 : Fin 5 → F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have he_S : ∀ k : Fin 5, e k ∈ S := fun k => by
    fin_cases k
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨7, Finset.mem_univ _, rfl⟩
  have haffDim : affDim F S = 5 := by
    unfold affDim
    have htop : affDiffSpan F S = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v = ∑ k : Fin 5, v k • e k := by ext i; simp [e, Finset.sum_apply, Pi.single_apply]
      rw [hv]; refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨e k, he_S k, 0, h0S, (sub_zero (e k)).symm⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
  have hbl := blFeasible_stdAxes F 5
  have hle := le_cbl_of_blFeasible (ℓ := 2) (S := S) hbl
  simp only [one_mul] at hle
  have hpair2 : ∀ (k : Fin 5) (a₁ b₁ a₂ b₂ : Fin 8),
      a₁ ≠ b₁ → a₂ ≠ b₂ →
      Submodule.Quotient.mk (p := F ∙ e k) (pts a₁) = Submodule.Quotient.mk (p := F ∙ e k) (pts b₁) →
      Submodule.Quotient.mk (p := F ∙ e k) (pts a₂) = Submodule.Quotient.mk (p := F ∙ e k) (pts b₂) →
      Submodule.Quotient.mk (p := F ∙ e k) (pts a₁) ≠ Submodule.Quotient.mk (p := F ∙ e k) (pts a₂) →
      2 ≤ deltaEll 2 S (F ∙ e k) := by
    intro k a₁ b₁ a₂ b₂ hab1 hab2 hmk1 hmk2 hne12
    let y₁ := Submodule.Quotient.mk (p := F ∙ e k) (pts a₁)
    let y₂ := Submodule.Quotient.mk (p := F ∙ e k) (pts a₂)
    have hy₁ : y₁ ∈ S.image (F ∙ e k).mkQ := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hy₂ : y₂ ∈ S.image (F ∙ e k).mkQ := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hf1 : 2 ≤ fiberCard S (F ∙ e k) y₁ := by
      have hsub : ({pts a₁, pts b₁} : Finset _) ⊆ S.filter fun p => (F ∙ e k).mkQ p = y₁ := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hmk1.symm⟩
      calc 2 = ({pts a₁, pts b₁} : Finset _).card := (Finset.card_pair (hpts_inj.ne hab1)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hf2 : 2 ≤ fiberCard S (F ∙ e k) y₂ := by
      have hsub : ({pts a₂, pts b₂} : Finset _) ⊆ S.filter fun p => (F ∙ e k).mkQ p = y₂ := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hmk2.symm⟩
      calc 2 = ({pts a₂, pts b₂} : Finset _).card := (Finset.card_pair (hpts_inj.ne hab2)).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsup := deltaEll_ge_pair (ℓ := 2) (by omega) hy₁ hy₂ hne12
    omega
  have hd0 : 2 ≤ deltaEll 2 S (F ∙ e 0) :=
    hpair2 0 0 1 2 3 (by decide) (by decide)
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      (fun h => by
        have hm := (Submodule.Quotient.eq _).mp h
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
        have := congrFun hc 1; simp [pts, e] at this)
  have hd1 : 2 ≤ deltaEll 2 S (F ∙ e 1) :=
    hpair2 1 0 2 1 3 (by decide) (by decide)
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      (fun h => by
        have hm := (Submodule.Quotient.eq _).mp h
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
        have := congrFun hc 0; simp [pts, e] at this)
  have hd2 : 2 ≤ deltaEll 2 S (F ∙ e 2) :=
    hpair2 2 0 4 5 6 (by decide) (by decide)
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      (fun h => by
        have hm := (Submodule.Quotient.eq _).mp h
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
        have := congrFun hc 3; simp [pts, e] at this)
  have hd3 : 2 ≤ deltaEll 2 S (F ∙ e 3) :=
    hpair2 3 0 5 4 6 (by decide) (by decide)
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      ((Submodule.Quotient.eq _).mpr (by simp [pts]))
      (fun h => by
        have hm := (Submodule.Quotient.eq _).mp h
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
        have := congrFun hc 2; simp [pts, e] at this)
  have hd4 : 1 ≤ deltaEll 2 S (F ∙ e 4) := by
    let y₁ := Submodule.Quotient.mk (p := F ∙ e 4) (pts 0)
    have hy₁ : y₁ ∈ S.image (F ∙ e 4).mkQ := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hf1 : 2 ≤ fiberCard S (F ∙ e 4) y₁ := by
      have hsub : ({pts 0, pts 7} : Finset _) ⊆ S.filter fun p => (F ∙ e 4).mkQ p = y₁ := by
        intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
        · rw [Finset.mem_singleton.mp hp']
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Submodule.Quotient.eq _).mpr ?_⟩
          simp [pts]
      calc 2 = ({pts 0, pts 7} : Finset _).card := (Finset.card_pair (hpts_inj.ne (by decide))).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsup := deltaEll_ge_single (ℓ := 2) (by omega) hy₁
    omega
  have hsum9 : (9 : ℝ) ≤ ∑ i : Fin 5, (deltaEll 2 S (F ∙ e i) : ℝ) := by
    rw [Fin.sum_univ_five]
    have h0 : (2 : ℝ) ≤ deltaEll 2 S (F ∙ e 0) := by exact_mod_cast hd0
    have h1 : (2 : ℝ) ≤ deltaEll 2 S (F ∙ e 1) := by exact_mod_cast hd1
    have h2 : (2 : ℝ) ≤ deltaEll 2 S (F ∙ e 2) := by exact_mod_cast hd2
    have h3 : (2 : ℝ) ≤ deltaEll 2 S (F ∙ e 3) := by exact_mod_cast hd3
    have h4 : (1 : ℝ) ≤ deltaEll 2 S (F ∙ e 4) := by exact_mod_cast hd4
    linarith
  exact ⟨S, hS8, haffDim, le_trans hsum9 hle⟩

/-- **Theorem 3(3), sharp folding threshold eq. (15)** for `(2, 3)` (parameterized by `CBL(2, 8) ≤ 9`,
which is proved unconditionally in `Ell2AndEntropic.lean`). -/
theorem theorem_redundancy_dual_fold_23_of_cbl28 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hCBL28 : ∀ {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (S_v : Finset V), S_v.card = 8 → CBL (F := F) 2 S_v ≤ 9)
    {R ε : ℝ} (hR0 : 0 < R) (hR : R < 2 / 3) (hε0 : 0 < ε) (hε : ε < Phi 2 3 R)
    {s n : ℕ} (hs13 : 13 ≤ s) (hs_eps : (4 : ℝ) + 9 * R / (2 * ε) ≤ (s : ℝ))
    {γ : F} {α : Fin n → F} (hvalid : ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α) :
    IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α (Phi 2 3 R - ε) 2 7 := by
  let k := ⌊R * (s : ℝ) * (n : ℝ)⌋₊
  have hn_pos : 0 < n := hvalid.hn
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs_r : (13 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs13
  intro Slist hSlist Mset hMset_deg hMset_miss
  by_contra hgt; push Not at hgt
  obtain ⟨S, hS_sub, hS8⟩ := Finset.exists_subset_card_eq (show 8 ≤ Mset.card by omega)
  have hS_deg : ∀ f ∈ S, f ∈ Polynomial.degreeLT F k := fun f hf => hMset_deg f (hS_sub hf)
  have hS_miss : ∀ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) ≤ (Phi 2 3 R - ε) * (n : ℝ) :=
    fun f hf => hMset_miss f (hS_sub hf)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hSne
  by_cases hk1 : k = 1
  · have hsum_hits : ∑ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist ≤ 2 * n := by
      have hrew : ∀ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist =
          ∑ i : Fin n, (if frsCodeword (s := s) γ α f i ∈ Slist i then 1 else 0) := fun f _ => by
        unfold frsHitCount; rw [Finset.sum_boole, Nat.cast_id]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      calc ∑ i : Fin n, ∑ f ∈ S, (if frsCodeword (s := s) γ α f i ∈ Slist i then 1 else 0)
          ≤ ∑ i : Fin n, 2 := by
            apply Finset.sum_le_sum; intro i _
            have hcard_le : (S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i).card ≤ (Slist i).card := by
              have hinj : Set.InjOn (fun f : Polynomial F => frsCodeword (s := s) γ α f i)
                  ((S.filter fun f => frsCodeword (s := s) γ α f i ∈ Slist i) : Set _) := by
                intro f₁ hf₁ f₂ hf₂ heq
                have hf1 := hS_deg f₁ (Finset.mem_filter.mp hf₁).1
                have hf2 := hS_deg f₂ (Finset.mem_filter.mp hf₂).1
                have h1 : f₁.natDegree = 0 := by
                  have := Polynomial.mem_degreeLT.mp hf1; rw [hk1] at this
                  by_cases hz : f₁ = 0; · simp [hz]
                  · exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hz] at this))
                have h2 : f₂.natDegree = 0 := by
                  have := Polynomial.mem_degreeLT.mp hf2; rw [hk1] at this
                  by_cases hz : f₂ = 0; · simp [hz]
                  · exact Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hz] at this))
                have hev : f₁.eval (α i) = f₂.eval (α i) := by
                  have := congrFun heq ⟨0, by omega⟩; simpa [frsCodeword] using this
                rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.eq_C_of_natDegree_eq_zero h2] at hev ⊢
                simpa using hev
              rw [← Finset.card_image_of_injOn hinj]
              exact Finset.card_le_card fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨f, hf, rfl⟩
                exact (Finset.mem_filter.mp hf).2
            rw [Finset.sum_boole, Nat.cast_id]; exact le_trans hcard_le (hSlist i)
        _ = 2 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hsum_miss : 6 * n ≤ ∑ f ∈ S, frsMissCount (frsCodeword (s := s) γ α f) Slist := by
      have htot : ∑ f ∈ S, (frsHitCount (frsCodeword (s := s) γ α f) Slist + frsMissCount (frsCodeword (s := s) γ α f) Slist) = 8 * n := by
        have hper : ∀ f ∈ S, frsHitCount (frsCodeword (s := s) γ α f) Slist + frsMissCount (frsCodeword (s := s) γ α f) Slist = n := fun f _ => by
          unfold frsHitCount frsMissCount
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_congr rfl hper, Finset.sum_const, hS8, smul_eq_mul]
      rw [Finset.sum_add_distrib] at htot; omega
    have hsum_ub : (∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ)) ≤ 8 * ((Phi 2 3 R - ε) * (n : ℝ)) := by
      calc _ ≤ ∑ _ ∈ S, ((Phi 2 3 R - ε) * (n : ℝ)) := Finset.sum_le_sum hS_miss
        _ = 8 * ((Phi 2 3 R - ε) * (n : ℝ)) := by rw [Finset.sum_const, hS8, nsmul_eq_mul]; norm_num
    have hsum_lb : (6 : ℝ) * (n : ℝ) ≤ ∑ f ∈ S, (frsMissCount (frsCodeword (s := s) γ α f) Slist : ℝ) := by exact_mod_cast hsum_miss
    have hPhi : Phi 2 3 R = 3 / 4 - 9 / 8 * R := by unfold Phi; ring
    nlinarith
  · have hk2 : 2 ≤ k := by have := hvalid.hk_pos; omega
    haveI : FiniteDimensional F (Polynomial.degreeLT F k) := finiteDimensional_degreeLT F k
    haveI : FiniteDimensional F ↥(affDiffSpan F S) :=
      Submodule.finiteDimensional_of_le (affDiffSpan_le_degreeLT hS_deg)
    let d₀ := finrank F ↥(affDiffSpan F S)
    obtain ⟨hSub_card, hSub_dim, hd₀_le⟩ := translated_subset_props (F := F) hp₀
    have hd₀_le7 : d₀ ≤ 7 := by dsimp [d₀]; omega
    let B : ℝ := if d₀ ≤ 5 then 9 else 14 - (d₀ : ℝ)
    have hB_bound : ∀ (N : ℕ) (K : Fin N → Submodule F ↥(affDiffSpan F S)) (w : Fin N → ℝ),
        BLFeasible K w →
        ∑ i : Fin N, w i *
          (deltaEll 2 (S.attach.image fun f => (⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩ : affDiffSpan F S)) (K i) : ℝ) ≤ B := by
      intro N K w hbl
      let T_sub : Finset ↥(affDiffSpan F S) := S.attach.image fun f => ⟨f.val - p₀, Submodule.subset_span ⟨f.val, f.property, p₀, hp₀, rfl⟩⟩
      have h1 := le_cbl_of_blFeasible (ℓ := 2) (S := T_sub) hbl
      have hSub8 : T_sub.card = 8 := by convert hSub_card.trans hS8
      have hSub_dim' : affDim F T_sub = d₀ := by convert hSub_dim
      dsimp [B]
      split_ifs with hd5
      · exact le_trans h1 (hCBL28 T_sub hSub8)
      · have hSne' : T_sub.Nonempty := Finset.card_pos.mp (by omega)
        have hred : affDim F T_sub + affRedundancy F T_sub = 7 := by
          unfold affRedundancy; rw [hSub8, hSub_dim']; omega
        have hr1 : affRedundancy F T_sub ≤ 1 := by omega
        have hinf := theorem_redundancy_dual_part1 (F := F) hSne' (Or.inl (by omega))
        have hcbl := le_trans (cbl_le_cblInf 2 T_sub (cblInfSet_bddAbove T_sub)) hinf
        have hdim_r : (affDim F T_sub : ℝ) = (d₀ : ℝ) := by exact_mod_cast hSub_dim'
        have hred_r : (d₀ : ℝ) + (affRedundancy F T_sub : ℝ) = 7 := by
          rw [← hdim_r]; exact_mod_cast hred
        linarith
    have hwr := (lemma_wronskian_hit_miss_bound (F := F) (ℓ := 2) hvalid hk2 S hS_deg p₀ hp₀ (by omega) B hB_bound Slist hSlist).2
    rcases hwr with ⟨f, hfS, hmiss_lb⟩
    have hf_ub := hS_miss f hfS
    have hratio : B / ((s - d₀ + 1 : ℕ) : ℝ) ≤ 9 / ((s : ℝ) - 4) := by
      have hden_pos : (0 : ℝ) < ((s - d₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - d₀ + 1)
      have hs4_pos : (0 : ℝ) < (s : ℝ) - 4 := by linarith
      rw [div_le_div_iff₀ hden_pos hs4_pos]
      have hden_eq : ((s - d₀ + 1 : ℕ) : ℝ) = (s : ℝ) - (d₀ : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : d₀ ≤ s), Nat.cast_one]
      rw [hden_eq]; dsimp [B]
      split_ifs with hd5
      · have hd_r : (d₀ : ℝ) ≤ 5 := by exact_mod_cast hd5
        nlinarith
      · have hd_r : (5 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (by omega : 5 ≤ d₀)
        nlinarith
    have hk_lt : ((k - 1 : ℕ) : ℝ) < R * (s : ℝ) * (n : ℝ) := by
      have h1 : (k : ℝ) ≤ R * (s : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have hterm_lt : ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B <
        9 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 4) := by
      have h1 : ((k - 1 : ℕ) : ℝ) / ((s - d₀ + 1 : ℕ) : ℝ) * B =
          (B / ((s - d₀ + 1 : ℕ) : ℝ)) * ((k - 1 : ℕ) : ℝ) := by ring
      have h2 : 9 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 4) =
          (9 / ((s : ℝ) - 4)) * (R * (s : ℝ) * (n : ℝ)) := by ring
      rw [h1, h2]
      calc _ ≤ (9 / ((s : ℝ) - 4)) * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
        _ < (9 / ((s : ℝ) - 4)) * (R * (s : ℝ) * (n : ℝ)) := mul_lt_mul_of_pos_left hk_lt (div_pos (by norm_num) (by linarith))
    have h9R_le : 9 * R / (2 * ((s : ℝ) - 4)) ≤ ε := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * ((s : ℝ) - 4))]
      have h1 : 9 * R / (2 * ε) ≤ (s : ℝ) - 4 := by linarith
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * ε)).mp h1]
    have h8eps : 36 * R / ((s : ℝ) - 4) ≤ 8 * ε := by
      have hs4 : (s : ℝ) - 4 ≠ 0 := by linarith
      have : 36 * R / ((s : ℝ) - 4) = 8 * (9 * R / (2 * ((s : ℝ) - 4))) := by field_simp [hs4]; ring
      linarith
    have h9_eq : 9 * R * (s : ℝ) * (n : ℝ) / ((s : ℝ) - 4) =
        (9 * R + 36 * R / ((s : ℝ) - 4)) * (n : ℝ) := by
      have hs4 : (s : ℝ) - 4 ≠ 0 := by linarith
      field_simp [hs4]; ring
    have hPhi : Phi 2 3 R = 3 / 4 - 9 / 8 * R := by unfold Phi; ring
    rw [hS8] at hmiss_lb
    dsimp [k, d₀] at hterm_lt
    push_cast at hmiss_lb hterm_lt
    nlinarith

end Theorem3Part3

end

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
