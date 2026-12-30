import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model

/-!
# Theorem 2 (Part A): Matroid Combinatorics and 5-Step Polymatroid Extraction

Provides the matroid basis/extension lemmas and the exact 5-step polymatroid extraction
inequality (`1, 2, 3, 5, 6, 7, 14`) for Theorem 2 (`thm:matroid`) of
*Secure Network Coding for General Wiretap Collections*:
For any loopless rank-`r` matroid `M` on `Fin a` and any polymatroid `H` satisfying the
width, deterministic-relay, sink-decoding, and secrecy constraints of `G_M` with deficit
`δ = (r + 1) - H(M)`, the marginal polymatroid `h_V(S) = H(V_S)` satisfies
`∀ S, |h_V(S) - ρ(S)| ≤ 14 * a * δ`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory

/-! ### 1. Basic Matroid Combinatorics -/

section MatroidCombinatorics

variable {a : ℕ} (M : FiniteMatroid a)

lemma FiniteMatroid.rank_le_card (S : Finset (Fin a)) : M.rank S ≤ S.card := by
  induction S using Finset.induction with
  | empty => simp [M.rank_empty]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have hsm := M.rank_submod {i} s
    have hu : ({i} : Finset (Fin a)) ∪ s = insert i s := Finset.singleton_union _ _
    have hint : ({i} : Finset (Fin a)) ∩ s = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hi
    rw [hu, hint, M.rank_empty, add_zero] at hsm
    have h1 := M.rank_singleton_le i
    omega

lemma FiniteMatroid.rank_insert_le (i : Fin a) (S : Finset (Fin a)) :
    M.rank (insert i S) ≤ M.rank S + 1 := by
  have hsm := M.rank_submod {i} S
  have hu : ({i} : Finset (Fin a)) ∪ S = insert i S := Finset.singleton_union _ _
  rw [hu] at hsm
  have h1 := M.rank_singleton_le i
  omega

/-- Submodular closure property: if `M.rank (insert i J) = M.rank J` for all `i ∈ S`,
then `M.rank (S ∪ J) = M.rank J`. -/
lemma FiniteMatroid.rank_union_eq_of_insert_eq (S J : Finset (Fin a))
    (h : ∀ i ∈ S, M.rank (insert i J) = M.rank J) :
    M.rank (S ∪ J) = M.rank J := by
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hs : M.rank (s ∪ J) = M.rank J := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hiJ : M.rank (insert i J) = M.rank J := h i (Finset.mem_insert_self i s)
    have hsm := M.rank_submod (insert i J) (s ∪ J)
    have hu : insert i J ∪ (s ∪ J) = insert i s ∪ J := by
      ext x; simp [or_left_comm, or_assoc]
    have hsub : J ⊆ insert i J ∩ (s ∪ J) := by
      intro x hx; exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, Finset.mem_union_right _ hx⟩
    have hmono1 := M.rank_mono hsub
    have hmono2 : M.rank J ≤ M.rank (insert i s ∪ J) := M.rank_mono Finset.subset_union_right
    rw [hu] at hsm
    omega

/-- Every independent subset `J ⊆ S` extends to a maximal independent subset `J' ⊆ S`
with `J'.card = M.rank S` and `(i, J') ∈ M.depPairs` for all `i ∈ S \ J'`. -/
lemma FiniteMatroid.exists_max_indep_subset_from (S J : Finset (Fin a))
    (hJS : J ⊆ S) (hJ : M.IsIndependent J) :
    ∃ J' : Finset (Fin a), J ⊆ J' ∧ J' ⊆ S ∧ M.IsIndependent J' ∧
      J'.card = M.rank S ∧ ∀ i ∈ S \ J', (i, J') ∈ M.depPairs := by
  -- Induct on (S \ J).card
  induction hk : (S \ J).card generalizing J with
  | zero =>
    have hSJ : S ⊆ J := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have hEq : J = S := Finset.Subset.antisymm hJS hSJ
    subst hEq
    refine ⟨J, Finset.Subset.refl _, Finset.Subset.refl _, hJ, hJ.symm, fun i hi => ?_⟩
    simp at hi
  | succ k ih =>
    by_cases hex : ∃ i ∈ S \ J, M.rank (insert i J) = J.card + 1
    · obtain ⟨i, hi, hrank⟩ := hex
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
      have hJ'S : insert i J ⊆ S := Finset.insert_subset_iff.mpr ⟨hiS, hJS⟩
      have hJ'ind : M.IsIndependent (insert i J) := by
        unfold FiniteMatroid.IsIndependent
        rw [Finset.card_insert_of_notMem hiJ, hrank]
      have hcard : (S \ insert i J).card = k := by
        have hsd : S \ insert i J = (S \ J).erase i := by
          ext x; simp [and_comm, and_left_comm]
        rw [hsd, Finset.card_erase_of_mem hi, hk]; omega
      obtain ⟨J', h1, h2, h3, h4, h5⟩ := ih (insert i J) hJ'S hJ'ind hcard
      exact ⟨J', Finset.Subset.trans (Finset.subset_insert i J) h1, h2, h3, h4, h5⟩
    · push_neg at hex
      have hdep : ∀ i ∈ S, M.rank (insert i J) = M.rank J := by
        intro i hiS
        by_cases hiJ : i ∈ J
        · rw [Finset.insert_eq_of_mem hiJ]
        · have hle := M.rank_insert_le i J
          have hge := M.rank_mono (Finset.subset_insert i J)
          have hne := hex i (Finset.mem_sdiff.mpr ⟨hiS, hiJ⟩)
          unfold FiniteMatroid.IsIndependent at hJ
          omega
      have hrankS : M.rank S = J.card := by
        have hu : S ∪ J = S := Finset.union_eq_left.mpr hJS
        have h1 := M.rank_union_eq_of_insert_eq S J hdep
        rw [hu] at h1
        rw [h1, hJ]
      refine ⟨J, Finset.Subset.refl _, hJS, hJ, hrankS.symm, fun i hi => ?_⟩
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
      have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp only [FiniteMatroid.depPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hJ, hiJ, by rw [hdep i hiS, hJ]⟩

lemma FiniteMatroid.exists_max_indep_subset (S : Finset (Fin a)) :
    ∃ J : Finset (Fin a), J ⊆ S ∧ M.IsIndependent J ∧
      J.card = M.rank S ∧ ∀ i ∈ S \ J, (i, J) ∈ M.depPairs := by
  have hemp : M.IsIndependent ∅ := by unfold FiniteMatroid.IsIndependent; simp [M.rank_empty]
  obtain ⟨J, _, h1, h2, h3, h4⟩ := M.exists_max_indep_subset_from S ∅ (Finset.empty_subset S) hemp
  exact ⟨J, h1, h2, h3, h4⟩

lemma FiniteMatroid.exists_basis_superset {J : Finset (Fin a)} (hJ : M.IsIndependent J) :
    ∃ F : Finset (Fin a), J ⊆ F ∧ M.IsBasis F := by
  obtain ⟨F, hJF, _, hFind, hFcard, _⟩ :=
    M.exists_max_indep_subset_from Finset.univ J (Finset.subset_univ J) hJ
  exact ⟨F, hJF, hFind, hFcard⟩

lemma FiniteMatroid.exists_basis_mem (hLoopless : M.IsLoopless) (i : Fin a) :
    ∃ F : Finset (Fin a), i ∈ F ∧ M.IsBasis F := by
  have hind : M.IsIndependent {i} := by
    unfold FiniteMatroid.IsIndependent; simp [hLoopless i]
  obtain ⟨F, hsub, hF⟩ := M.exists_basis_superset hind
  exact ⟨F, Finset.singleton_subset_iff.mp hsub, hF⟩

lemma FiniteMatroid.depPairs_of_basis {F : Finset (Fin a)} (hF : M.IsBasis F)
    {i : Fin a} (hi : i ∉ F) : (i, F) ∈ M.depPairs := by
  simp only [FiniteMatroid.depPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle : M.rank (insert i F) ≤ M.totalRank := M.rank_mono (Finset.subset_univ _)
  have hge : M.rank F ≤ M.rank (insert i F) := M.rank_mono (Finset.subset_insert i F)
  have h1 : M.rank F = F.card := hF.1
  have h2 : F.card = M.totalRank := hF.2
  exact ⟨h1, hi, by omega⟩

end MatroidCombinatorics

/-! ### 2. Polymatroid Helpers and 5-Step Extraction (`1, 2, 3, 5, 6, 7, 14`) -/

section PolymatroidExtraction

variable {ι : Type*} [DecidableEq ι]

/-- Abstract polymatroid predicate on any finite-set type `Finset ι → ℝ`. -/
structure AbstractPolymatroid (H : Finset ι → ℝ) : Prop where
  empty : H ∅ = 0
  mono : ∀ {S T : Finset ι}, S ⊆ T → H S ≤ H T
  submod : ∀ S T : Finset ι, H (S ∪ T) + H (S ∩ T) ≤ H S + H T

namespace AbstractPolymatroid

variable {H : Finset ι → ℝ} (hp : AbstractPolymatroid H)
include hp

lemma nonneg (S : Finset ι) : 0 ≤ H S := by
  have := hp.mono (Finset.empty_subset S); rwa [hp.empty] at this

lemma subadd (S T : Finset ι) : H (S ∪ T) ≤ H S + H T := by
  linarith [hp.submod S T, hp.nonneg (S ∩ T)]

lemma cond_nonneg (A B : Finset ι) : 0 ≤ condSetFn H A B := by
  unfold condSetFn; linarith [hp.mono (Finset.subset_union_right (s₁ := A) (s₂ := B))]

lemma cond_anti {A B₁ B₂ : Finset ι} (hB : B₁ ⊆ B₂) :
    condSetFn H A B₂ ≤ condSetFn H A B₁ := by
  unfold condSetFn
  have hsm := hp.submod (A ∪ B₁) B₂
  have hu : (A ∪ B₁) ∪ B₂ = A ∪ B₂ := by
    ext x; simp only [Finset.mem_union]; tauto
  have hi : B₁ ⊆ (A ∪ B₁) ∩ B₂ := fun x hx =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hB hx⟩
  have hm := hp.mono hi
  rw [hu] at hsm
  linarith

lemma cond_le_self (A B : Finset ι) : condSetFn H A B ≤ H A := by
  unfold condSetFn; linarith [hp.subadd A B]

lemma cond_mono_left {A₁ A₂ B : Finset ι} (hA : A₁ ⊆ A₂) :
    condSetFn H A₁ B ≤ condSetFn H A₂ B := by
  unfold condSetFn
  linarith [hp.mono (Finset.union_subset_union_left hA (t := B))]

lemma cond_chain (A B C : Finset ι) :
    condSetFn H (A ∪ B) C = condSetFn H B C + condSetFn H A (B ∪ C) := by
  unfold condSetFn
  have hu : A ∪ B ∪ C = A ∪ (B ∪ C) := Finset.union_assoc A B C
  rw [hu]; ring

lemma cond_subadd (A B C : Finset ι) :
    condSetFn H (A ∪ B) C ≤ condSetFn H A C + condSetFn H B C := by
  rw [hp.cond_chain A B C]
  linarith [hp.cond_anti (A := A) (Finset.subset_union_right (s₁ := B) (s₂ := C))]

lemma cond_zero_of_subset {A B : Finset ι} (h : A ⊆ B) : condSetFn H A B = 0 := by
  unfold condSetFn; rw [Finset.union_eq_right.mpr h, sub_self]

lemma cmi_nonneg (A B C : Finset ι) : 0 ≤ cmiSetFn H A B C := by
  unfold cmiSetFn
  have hsm := hp.submod (A ∪ C) (B ∪ C)
  have hu : (A ∪ C) ∪ (B ∪ C) = A ∪ B ∪ C := by ext x; simp only [Finset.mem_union]; tauto
  have hi : C ⊆ (A ∪ C) ∩ (B ∪ C) := fun x hx =>
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hx⟩
  rw [hu] at hsm
  linarith [hp.mono hi]

lemma mi_nonneg (A B : Finset ι) : 0 ≤ miSetFn H A B := by
  unfold miSetFn; linarith [hp.subadd A B]

lemma mi_mono_right {A B₁ B₂ : Finset ι} (hB : B₁ ⊆ B₂) :
    miSetFn H A B₁ ≤ miSetFn H A B₂ := by
  unfold miSetFn
  have h := hp.cond_anti (A := A) hB
  unfold condSetFn at h; linarith

lemma mi_mono_left {A₁ A₂ B : Finset ι} (hA : A₁ ⊆ A₂) :
    miSetFn H A₁ B ≤ miSetFn H A₂ B := by
  have h1 : miSetFn H A₁ B = miSetFn H B A₁ := by unfold miSetFn; rw [Finset.union_comm]; ring
  have h2 : miSetFn H A₂ B = miSetFn H B A₂ := by unfold miSetFn; rw [Finset.union_comm]; ring
  rw [h1, h2]; exact hp.mi_mono_right hA

lemma cond_drop_of_det {A B D : Finset ι} (hdet : condSetFn H D B = 0) :
    condSetFn H A (B ∪ D) = condSetFn H A B := by
  have h1 : condSetFn H A (B ∪ D) ≤ condSetFn H A B := hp.cond_anti Finset.subset_union_left
  have h2 : condSetFn H A B ≤ condSetFn H (A ∪ D) B := hp.cond_mono_left Finset.subset_union_left
  have h3 : condSetFn H (A ∪ D) B = condSetFn H D B + condSetFn H A (D ∪ B) := hp.cond_chain A D B
  rw [hdet, zero_add, Finset.union_comm D B] at h3
  linarith

lemma mi_le_of_det {A B D : Finset ι} (hdet : condSetFn H D A = 0) :
    miSetFn H D B ≤ miSetFn H A B := by
  have h1 : miSetFn H D B ≤ miSetFn H (A ∪ D) B := hp.mi_mono_left Finset.subset_union_right
  have h2 : miSetFn H (A ∪ D) B = miSetFn H A B + cmiSetFn H D B A := by
    unfold miSetFn cmiSetFn
    have hu0 : A ∪ D = D ∪ A := Finset.union_comm _ _
    have hu1 : A ∪ B = B ∪ A := Finset.union_comm _ _
    have hu : A ∪ D ∪ B = D ∪ B ∪ A := by ext x; simp only [Finset.mem_union]; tauto
    rw [hu, hu0, hu1]; ring
  have h3 : cmiSetFn H D B A ≤ condSetFn H D A := by
    unfold cmiSetFn condSetFn
    have h4 := hp.cond_nonneg D (B ∪ A)
    unfold condSetFn at h4
    have hu : D ∪ (B ∪ A) = D ∪ B ∪ A := by ext x; simp only [Finset.mem_union]; tauto
    rw [hu] at h4; linarith
  linarith

lemma subadd_finset {κ : Type*} (s : Finset κ) (f : κ → Finset ι) :
    H (s.biUnion f) ≤ ∑ x ∈ s, H (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [hp.subadd (f a) (s.biUnion f)]

lemma cond_subadd_finset {κ : Type*} (s : Finset κ) (f : κ → Finset ι) (C : Finset ι) :
    condSetFn H (s.biUnion f) C ≤ ∑ x ∈ s, condSetFn H (f x) C := by
  classical
  induction s using Finset.induction with
  | empty => simp [condSetFn]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [hp.cond_subadd (f a) (s.biUnion f) C]

end AbstractPolymatroid

set_option maxHeartbeats 800000 in
/-- **Theorem 2, Part 1 (Pure 5-Step Polymatroid Extraction):**
Given a loopless matroid `M` on `Fin a` of rank `r = M.totalRank ≥ 1` and an abstract
polymatroid `H` satisfying the width, deterministic-relay, sink-decoding, and secrecy
constraints of `G_M` with deficit `δ = (r + 1) - H(M)`, we have:
`0 ≤ δ` and `∀ S : Finset (Fin a), |H(V_S) - ρ(S)| ≤ 14 * a * δ`. -/
theorem matroid_polymatroid_extraction {a : ℕ} (M : FiniteMatroid a)
    (hLoopless : M.IsLoopless) (hr_pos : 1 ≤ M.totalRank)
    (H : Finset ι → ℝ) (hp : AbstractPolymatroid H)
    (sM sX sY sP sQ : Finset ι)
    (sV sW : Fin a → Finset ι)
    (sC : Finset ι) (sD : { p // p ∈ M.depPairs } → Finset ι)
    (sEC : Finset ι) (sED : { p // p ∈ M.depPairs } → Finset ι)
    -- Width bounds
    (hwX : H sX ≤ (M.totalRank : ℝ)) (hwY : H sY ≤ 1)
    (hwP : H sP ≤ (M.totalRank : ℝ)) (hwQ : H sQ ≤ 1)
    (hwV : ∀ i, H (sV i) ≤ 1) (hwW : ∀ i, H (sW i) ≤ 1)
    (hwC : H sC ≤ 1) (hwD : ∀ p, H (sD p) ≤ 1)
    (hwEC : H sEC ≤ (M.totalRank : ℝ)) (hwED : ∀ p, H (sED p) ≤ (M.totalRank : ℝ))
    -- Deterministic relay constraints
    (hdV : ∀ i, condSetFn H (sV i) sX = 0)
    (hdW : ∀ i, condSetFn H (sW i) (sV i ∪ sY) = 0)
    (hdC : condSetFn H sC (sY ∪ sQ) = 0)
    (hdD : ∀ p : { p // p ∈ M.depPairs }, condSetFn H (sD p) (sW p.1.1 ∪ p.1.2.biUnion sV ∪ sQ) = 0)
    -- Sink decoding constraints
    (hdec0 : condSetFn H sM ((sX ∪ sY) ∪ (sP ∪ sQ)) = 0)
    (hdecF : ∀ F : Finset (Fin a), M.IsBasis F → condSetFn H sM ((sP ∪ sQ) ∪ sY ∪ F.biUnion sV) = 0)
    (hdecFi : ∀ (F : Finset (Fin a)) (i : Fin a), M.IsBasis F → i ∈ F →
      condSetFn H sM ((sP ∪ sQ) ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i) = 0)
    (hdecC : condSetFn H sM (sC ∪ sEC) = 0)
    (hdecD : ∀ p : { p // p ∈ M.depPairs }, condSetFn H sM (sD p ∪ sED p) = 0)
    -- Secrecy constraints
    (hsecA : miSetFn H sM (sX ∪ sY) = 0)
    (hsecB : miSetFn H sM (sP ∪ sQ) = 0) :
    let δ : ℝ := ((M.totalRank : ℝ) + 1) - H sM
    0 ≤ δ ∧ ∀ S : Finset (Fin a), |H (S.biUnion sV) - (M.rank S : ℝ)| ≤ 14 * (a : ℝ) * δ := by
  intro δ
  set r : ℝ := (M.totalRank : ℝ)
  set sA : Finset ι := sX ∪ sY
  set sB : Finset ι := sP ∪ sQ
  have hwA : H sA ≤ r + 1 := by linarith [hp.subadd sX sY]
  have hwB : H sB ≤ r + 1 := by linarith [hp.subadd sP sQ]
  -- Step 1: Taps and mask entropy
  have hM_given_B : condSetFn H sM sB = H sM := by
    unfold condSetFn; unfold miSetFn at hsecB; linarith
  have hM_le_AB : H sM ≤ condSetFn H sA sB := by
    -- H(M) = H(M | B) = H(M, A | B) - H(A | M, B) ≤ H(A | B) + H(M | A, B) = H(A | B)
    have h1 := hp.cond_chain sM sA sB
    have h2 : condSetFn H sM sB ≤ condSetFn H (sM ∪ sA) sB := hp.cond_mono_left Finset.subset_union_left
    linarith [hM_given_B, hdec0]
  have hδ_nn : 0 ≤ δ := by
    have h1 : condSetFn H sA sB ≤ H sA := hp.cond_le_self sA sB
    unfold δ; linarith
  have hI_AB : miSetFn H sA sB ≤ δ := by
    have h1 : miSetFn H sA sB = H sA - condSetFn H sA sB := by unfold miSetFn condSetFn; ring
    unfold δ; linarith
  have hY_given_X : 1 - δ ≤ condSetFn H sY sX := by
    have h1 : condSetFn H sY sX = H sA - H sX := by unfold condSetFn sA; rw [Finset.union_comm]
    have h2 : condSetFn H sA sB ≤ H sA := hp.cond_le_self sA sB
    unfold δ; linarith
  -- Step 2: Basis lower bounds and unmasking
  have hbasis_lb : ∀ F : Finset (Fin a), M.IsBasis F → r - δ ≤ H (F.biUnion sV) := by
    intro F hF
    have h1 : H sM ≤ condSetFn H (sY ∪ F.biUnion sV) sB := by
      have hc := hp.cond_chain sM (sY ∪ F.biUnion sV) sB
      have hm := hp.cond_mono_left (A₁ := sM) (A₂ := sM ∪ (sY ∪ F.biUnion sV)) (B := sB) Finset.subset_union_left
      have hu : sY ∪ F.biUnion sV ∪ sB = sB ∪ sY ∪ F.biUnion sV := by ext x; simp only [Finset.mem_union]; tauto
      rw [hu] at hc
      linarith [hM_given_B, hdecF F hF]
    have h2 : condSetFn H (sY ∪ F.biUnion sV) sB ≤ H sY + H (F.biUnion sV) := by
      linarith [hp.cond_le_self (sY ∪ F.biUnion sV) sB, hp.subadd sY (F.biUnion sV)]
    unfold δ; linarith
  have hunmask : ∀ i : Fin a, condSetFn H (sV i) (sW i ∪ sY) ≤ δ := by
    intro i
    obtain ⟨F, hiF, hF⟩ := M.exists_basis_mem hLoopless i
    have hW_given_Y : 1 - δ ≤ condSetFn H (sW i) sY := by
      have h1 : H sM ≤ condSetFn H (sY ∪ (F.erase i).biUnion sV ∪ sW i) sB := by
        have hc := hp.cond_chain sM (sY ∪ (F.erase i).biUnion sV ∪ sW i) sB
        have hm := hp.cond_mono_left (A₁ := sM) (A₂ := sM ∪ (sY ∪ (F.erase i).biUnion sV ∪ sW i)) (B := sB)
          Finset.subset_union_left
        have hu : sY ∪ (F.erase i).biUnion sV ∪ sW i ∪ sB = sB ∪ sY ∪ (F.erase i).biUnion sV ∪ sW i := by
          ext x; simp only [Finset.mem_union]; tauto
        rw [hu] at hc
        linarith [hM_given_B, hdecFi F i hF hiF]
      have h2 : condSetFn H (sY ∪ (F.erase i).biUnion sV ∪ sW i) sB ≤
          H ((F.erase i).biUnion sV) + H sY + condSetFn H (sW i) sY := by
        have hle := hp.cond_le_self (sY ∪ (F.erase i).biUnion sV ∪ sW i) sB
        have hsub : H (sY ∪ (F.erase i).biUnion sV ∪ sW i) ≤
            H ((F.erase i).biUnion sV) + H (sW i ∪ sY) := by
          have hu : sY ∪ (F.erase i).biUnion sV ∪ sW i = (F.erase i).biUnion sV ∪ (sW i ∪ sY) := by
            ext x; simp only [Finset.mem_union]; tauto
          rw [hu]; exact hp.subadd _ _
        have hWY : H (sW i ∪ sY) = H sY + condSetFn H (sW i) sY := by unfold condSetFn; ring
        linarith
      have herase_le : H ((F.erase i).biUnion sV) ≤ r - 1 := by
        have hcard : ((F.erase i).card : ℝ) = r - 1 := by
          rw [Finset.card_erase_of_mem hiF, hF.2]
          have : 1 ≤ M.totalRank := hr_pos
          rw [Nat.cast_sub this]; simp [r]
        calc H ((F.erase i).biUnion sV)
            ≤ ∑ j ∈ F.erase i, H (sV j) := hp.subadd_finset _ _
          _ ≤ ∑ _j ∈ F.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ => hwV j
          _ = ((F.erase i).card : ℝ) := by simp
          _ = r - 1 := hcard
      unfold δ; linarith
    -- H(V_i | W_i, Y) = H(V_i, W_i | Y) - H(W_i | Y) = H(V_i | Y) - H(W_i | Y) ≤ 1 - (1 - δ) = δ
    have hchain1 := hp.cond_chain (sV i) (sW i) sY
    have hchain2 := hp.cond_chain (sW i) (sV i) sY
    have hu : sV i ∪ sW i = sW i ∪ sV i := Finset.union_comm _ _
    rw [hu] at hchain1
    rw [hdW i, add_zero] at hchain2
    have hVY_le : condSetFn H (sV i) sY ≤ 1 := le_trans (hp.cond_le_self _ _) (hwV i)
    linarith
  -- Step 3: Width-L auxiliary sinks
  have haux_bounds : ∀ (sS sE : Finset ι), H sS ≤ 1 → H sE ≤ r → condSetFn H sM (sS ∪ sE) = 0 →
      1 - δ ≤ H sS ∧ condSetFn H sS sM ≤ δ := by
    intro sS sE hwS hwE hdecS
    have hM_le_SE : H sM ≤ H (sS ∪ sE) := by
      have h1 : H sM ≤ H (sM ∪ (sS ∪ sE)) := hp.mono Finset.subset_union_left
      unfold condSetFn at hdecS; linarith
    have hSE_le : H (sS ∪ sE) ≤ H sS + r := by linarith [hp.subadd sS sE]
    have hS_lb : 1 - δ ≤ H sS := by unfold δ; linarith
    have hS_given_M : condSetFn H sS sM ≤ δ := by
      have h1 : condSetFn H sS sM ≤ condSetFn H (sS ∪ sE) sM := hp.cond_mono_left Finset.subset_union_left
      have h2 : condSetFn H (sS ∪ sE) sM = H (sS ∪ sE) - H sM := by
        unfold condSetFn at hdecS ⊢
        have hu : sS ∪ sE ∪ sM = sM ∪ (sS ∪ sE) := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu]; linarith
      unfold δ; linarith
    exact ⟨hS_lb, hS_given_M⟩
  have hC_b := haux_bounds sC sEC hwC hwEC hdecC
  -- Step 4 & Step 5: For every (i, J) ∈ depPairs, prove H(V_i | V_J) ≤ 14 * δ
  have hdep_bound : ∀ p : { p // p ∈ M.depPairs }, condSetFn H (sV p.1.1) (p.1.2.biUnion sV) ≤ 14 * δ := by
    intro p
    set i := p.1.1
    set J := p.1.2
    set sVJ : Finset ι := J.biUnion sV
    set sU' : Finset ι := sW i ∪ sVJ
    have hD_b := haux_bounds (sD p) (sED p) (hwD p) (hwED p) (hdecD p)
    -- I(C; Q) ≤ δ
    have hI_CQ : miSetFn H sC sQ ≤ δ := by
      have hMQ : miSetFn H sM sQ = 0 := by
        have h1 := hp.mi_mono_right (A := sM) (Finset.subset_union_right (s₁ := sP) (s₂ := sQ))
        linarith [hp.mi_nonneg sM sQ, hsecB]
      have h1 : miSetFn H sC sQ ≤ miSetFn H (sM ∪ sC) sQ := hp.mi_mono_left Finset.subset_union_right
      have h2 : miSetFn H (sM ∪ sC) sQ = miSetFn H sM sQ + cmiSetFn H sC sQ sM := by
        unfold miSetFn cmiSetFn
        have hu0 : sM ∪ sC = sC ∪ sM := Finset.union_comm _ _
        have hu1 : sM ∪ sQ = sQ ∪ sM := Finset.union_comm _ _
        have hu : sM ∪ sC ∪ sQ = sC ∪ sQ ∪ sM := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu, hu0, hu1]; ring
      have h3 : cmiSetFn H sC sQ sM ≤ condSetFn H sC sM := by
        unfold cmiSetFn condSetFn
        have hnn := hp.cond_nonneg sC (sQ ∪ sM)
        unfold condSetFn at hnn
        have hu : sC ∪ (sQ ∪ sM) = sC ∪ sQ ∪ sM := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu] at hnn; linarith
      linarith [hC_b.2]
    -- H(Y | C, Q) ≤ 2δ
    have hY_given_CQ : condSetFn H sY (sC ∪ sQ) ≤ 2 * δ := by
      have hC_given_Q : 1 - 2 * δ ≤ condSetFn H sC sQ := by
        have : condSetFn H sC sQ = H sC - miSetFn H sC sQ := by unfold condSetFn miSetFn; ring
        linarith [hC_b.1, hI_CQ]
      have hch1 := hp.cond_chain sY sC sQ
      have hch2 := hp.cond_chain sC sY sQ
      rw [Finset.union_comm sY sC] at hch1
      rw [hdC, add_zero] at hch2
      have hYQ : condSetFn H sY sQ ≤ 1 := le_trans (hp.cond_le_self _ _) hwY
      linarith
    -- H(C, D | A) ≤ 1 (since both C and D are functions of (A, Q))
    have hCD_det_AQ : condSetFn H (sC ∪ sD p) (sA ∪ sQ) = 0 := by
      have h1 : condSetFn H (sC ∪ sD p) (sA ∪ sQ) ≤ condSetFn H sC (sA ∪ sQ) + condSetFn H (sD p) (sA ∪ sQ) :=
        hp.cond_subadd _ _ _
      have hC0 : condSetFn H sC (sA ∪ sQ) = 0 := by
        have hle := hp.cond_anti (A := sC) (show sY ∪ sQ ⊆ sA ∪ sQ by
          intro x hx; rcases Finset.mem_union.mp hx with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h)
        linarith [hp.cond_nonneg sC (sA ∪ sQ), hdC]
      have hD0 : condSetFn H (sD p) (sA ∪ sQ) = 0 := by
        -- Show V_J and W_i are determined by A, hence U' ∪ Q is determined by A ∪ Q
        have hVJ_det : condSetFn H sVJ sA = 0 := by
          have hle := hp.cond_subadd_finset J sV sA
          have h0 : ∀ j ∈ J, condSetFn H (sV j) sA = 0 := fun j _ => by
            have := hp.cond_anti (A := sV j) (Finset.subset_union_left (s₁ := sX) (s₂ := sY))
            linarith [hp.cond_nonneg (sV j) sA, hdV j]
          rw [Finset.sum_eq_zero h0] at hle
          linarith [hp.cond_nonneg sVJ sA]
        have hWi_det : condSetFn H (sW i) sA = 0 := by
          have hVi : condSetFn H (sV i) sA = 0 := by
            have := hp.cond_anti (A := sV i) (Finset.subset_union_left (s₁ := sX) (s₂ := sY))
            linarith [hp.cond_nonneg (sV i) sA, hdV i]
          have hdrop := hp.cond_drop_of_det (A := sW i) hVi
          have hle := hp.cond_anti (A := sW i) (show sV i ∪ sY ⊆ sA ∪ sV i by
            intro x hx; rcases Finset.mem_union.mp hx with h | h
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
          linarith [hp.cond_nonneg (sW i) sA, hdW i]
        have hU'_det : condSetFn H sU' (sA ∪ sQ) = 0 := by
          have hle1 : condSetFn H sU' (sA ∪ sQ) ≤ condSetFn H sU' sA :=
            hp.cond_anti Finset.subset_union_left
          have hle2 : condSetFn H sU' sA ≤ condSetFn H (sW i) sA + condSetFn H sVJ sA :=
            hp.cond_subadd _ _ _
          linarith [hp.cond_nonneg sU' (sA ∪ sQ)]
        have hdrop := hp.cond_drop_of_det (A := sD p) hU'_det
        have hle := hp.cond_anti (A := sD p) (show sW i ∪ sVJ ∪ sQ ⊆ (sA ∪ sQ) ∪ sU' by
          intro x hx; simp only [sU', Finset.mem_union] at hx ⊢; tauto)
        linarith [hp.cond_nonneg (sD p) (sA ∪ sQ), hdD p]
      linarith [hp.cond_nonneg (sC ∪ sD p) (sA ∪ sQ)]
    have hCD_given_A : condSetFn H (sC ∪ sD p) sA ≤ 1 := by
      have h1 : condSetFn H (sC ∪ sD p) sA ≤ condSetFn H ((sC ∪ sD p) ∪ sQ) sA :=
        hp.cond_mono_left Finset.subset_union_left
      have h2 := hp.cond_chain (sC ∪ sD p) sQ sA
      rw [Finset.union_comm sQ sA] at h2
      have hQ_le : condSetFn H sQ sA ≤ 1 := le_trans (hp.cond_le_self _ _) hwQ
      linarith
    -- I(C, D; A) ≤ 2δ
    have hI_CDA : miSetFn H (sC ∪ sD p) sA ≤ 2 * δ := by
      have h1 : miSetFn H (sC ∪ sD p) sA ≤ miSetFn H (sM ∪ (sC ∪ sD p)) sA :=
        hp.mi_mono_left Finset.subset_union_right
      have h2 : miSetFn H (sM ∪ (sC ∪ sD p)) sA = miSetFn H sM sA + cmiSetFn H (sC ∪ sD p) sA sM := by
        unfold miSetFn cmiSetFn
        have hu0 : sM ∪ (sC ∪ sD p) = sC ∪ sD p ∪ sM := Finset.union_comm _ _
        have hu1 : sM ∪ sA = sA ∪ sM := Finset.union_comm _ _
        have hu : sM ∪ (sC ∪ sD p) ∪ sA = sC ∪ sD p ∪ sA ∪ sM := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu, hu0, hu1]; ring
      have h3 : cmiSetFn H (sC ∪ sD p) sA sM ≤ condSetFn H (sC ∪ sD p) sM := by
        unfold cmiSetFn condSetFn
        have hnn := hp.cond_nonneg (sC ∪ sD p) (sA ∪ sM)
        unfold condSetFn at hnn
        have hu : sC ∪ sD p ∪ (sA ∪ sM) = sC ∪ sD p ∪ sA ∪ sM := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu] at hnn; linarith
      have h4 : condSetFn H (sC ∪ sD p) sM ≤ condSetFn H sC sM + condSetFn H (sD p) sM :=
        hp.cond_subadd _ _ _
      linarith [hsecA, hC_b.2, hD_b.2]
    -- H(C | D) ≤ 3δ
    have hC_given_D : condSetFn H sC (sD p) ≤ 3 * δ := by
      have hCD_le : H (sC ∪ sD p) ≤ 1 + 2 * δ := by
        have : H (sC ∪ sD p) = condSetFn H (sC ∪ sD p) sA + miSetFn H (sC ∪ sD p) sA := by
          unfold condSetFn miSetFn; ring
        linarith
      unfold condSetFn; linarith [hD_b.1]
    -- H(Y | U', Q) ≤ 5δ
    have hY_given_U'Q : condSetFn H sY (sU' ∪ sQ) ≤ 5 * δ := by
      have hdrop := hp.cond_drop_of_det (A := sY) (hdD p)
      have h1 : condSetFn H sY (sU' ∪ sQ ∪ sD p) ≤ condSetFn H (sY ∪ sC) (sU' ∪ sQ ∪ sD p) :=
        hp.cond_mono_left Finset.subset_union_left
      have h2 := hp.cond_chain sY sC (sU' ∪ sQ ∪ sD p)
      have h3 : condSetFn H sC (sU' ∪ sQ ∪ sD p) ≤ condSetFn H sC (sD p) :=
        hp.cond_anti Finset.subset_union_right
      have h4 : condSetFn H sY (sC ∪ (sU' ∪ sQ ∪ sD p)) ≤ condSetFn H sY (sC ∪ sQ) :=
        hp.cond_anti (show sC ∪ sQ ⊆ sC ∪ (sU' ∪ sQ ∪ sD p) by
          intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
      linarith
    -- H(Y | U') ≤ 6δ
    have hY_given_U' : condSetFn H sY sU' ≤ 6 * δ := by
      have hdiff : condSetFn H sY sU' - condSetFn H sY (sU' ∪ sQ) = cmiSetFn H sY sQ sU' := by
        unfold condSetFn cmiSetFn
        have hu1 : sY ∪ (sU' ∪ sQ) = sY ∪ sQ ∪ sU' := by ext x; simp only [Finset.mem_union]; tauto
        have hu2 : sU' ∪ sQ = sQ ∪ sU' := Finset.union_comm _ _
        rw [hu1, hu2]; ring
      -- cmiSetFn H sY sQ sU' ≤ miSetFn H (sY ∪ sU') sQ ≤ miSetFn H sA sB ≤ δ
      have hcmi_le : cmiSetFn H sY sQ sU' ≤ miSetFn H (sY ∪ sU') sQ := by
        have h1 : miSetFn H (sY ∪ sU') sQ = miSetFn H sU' sQ + cmiSetFn H sY sQ sU' := by
          unfold miSetFn cmiSetFn
          have hu0 : sU' ∪ sQ = sQ ∪ sU' := Finset.union_comm _ _
          have hu : sY ∪ sU' ∪ sQ = sY ∪ sQ ∪ sU' := by ext x; simp only [Finset.mem_union]; tauto
          rw [hu, hu0]; ring
        linarith [hp.mi_nonneg sU' sQ]
      have hYU'_det_A : condSetFn H (sY ∪ sU') sA = 0 := by
        have hY0 : condSetFn H sY sA = 0 := hp.cond_zero_of_subset Finset.subset_union_right
        have hVJ0 : condSetFn H sVJ sA = 0 := by
          have hle := hp.cond_subadd_finset J sV sA
          have h0 : ∀ j ∈ J, condSetFn H (sV j) sA = 0 := fun j _ => by
            have := hp.cond_anti (A := sV j) (Finset.subset_union_left (s₁ := sX) (s₂ := sY))
            linarith [hp.cond_nonneg (sV j) sA, hdV j]
          rw [Finset.sum_eq_zero h0] at hle; linarith [hp.cond_nonneg sVJ sA]
        have hWi0 : condSetFn H (sW i) sA = 0 := by
          have hVi : condSetFn H (sV i) sA = 0 := by
            have := hp.cond_anti (A := sV i) (Finset.subset_union_left (s₁ := sX) (s₂ := sY))
            linarith [hp.cond_nonneg (sV i) sA, hdV i]
          have hdrop := hp.cond_drop_of_det (A := sW i) hVi
          have hle := hp.cond_anti (A := sW i) (show sV i ∪ sY ⊆ sA ∪ sV i by
            intro x hx; simp only [sA, Finset.mem_union] at hx ⊢; tauto)
          linarith [hp.cond_nonneg (sW i) sA, hdW i]
        have h1 : condSetFn H (sY ∪ sU') sA ≤ condSetFn H sY sA + condSetFn H (sW i) sA + condSetFn H sVJ sA := by
          linarith [hp.cond_subadd sY sU' sA, hp.cond_subadd (sW i) sVJ sA]
        linarith [hp.cond_nonneg (sY ∪ sU') sA]
      have hI_YU'Q : miSetFn H (sY ∪ sU') sQ ≤ δ :=
        le_trans (hp.mi_le_of_det hYU'_det_A)
          (le_trans (hp.mi_mono_right Finset.subset_union_right) hI_AB)
      linarith
    -- Step 5: H(Y | W_i, X) ≤ 6δ, H(W_i | X) ≥ 1 - 7δ, I(V_i; W_i | V_J) ≤ 7δ, H(V_i | V_J) ≤ 14δ
    have hVJ_det_X : condSetFn H sVJ sX = 0 := by
      have hle := hp.cond_subadd_finset J sV sX
      rw [Finset.sum_eq_zero (fun j _ => hdV j)] at hle
      linarith [hp.cond_nonneg sVJ sX]
    have hY_given_WiX : condSetFn H sY (sW i ∪ sX) ≤ 6 * δ := by
      have hdrop : condSetFn H sY ((sW i ∪ sX) ∪ sVJ) = condSetFn H sY (sW i ∪ sX) := by
        have h0 : condSetFn H sVJ (sW i ∪ sX) = 0 := by
          have := hp.cond_anti (A := sVJ) (Finset.subset_union_right (s₁ := sW i) (s₂ := sX))
          linarith [hp.cond_nonneg sVJ (sW i ∪ sX)]
        exact hp.cond_drop_of_det h0
      have hle := hp.cond_anti (A := sY) (show sU' ⊆ (sW i ∪ sX) ∪ sVJ by
        intro x hx; simp only [sU', Finset.mem_union] at hx ⊢; tauto)
      linarith
    have hWi_given_X : 1 - 7 * δ ≤ condSetFn H (sW i) sX := by
      have hch1 := hp.cond_chain sY (sW i) sX
      have hch2 := hp.cond_chain (sW i) sY sX
      rw [Finset.union_comm sY (sW i)] at hch1
      have hWi_XY : condSetFn H (sW i) (sY ∪ sX) = 0 := by
        have hVi : condSetFn H (sV i) (sY ∪ sX) = 0 := by
          have := hp.cond_anti (A := sV i) (Finset.subset_union_right (s₁ := sY) (s₂ := sX))
          linarith [hp.cond_nonneg (sV i) (sY ∪ sX), hdV i]
        have hdrop := hp.cond_drop_of_det (A := sW i) hVi
        have hle := hp.cond_anti (A := sW i) (show sV i ∪ sY ⊆ (sY ∪ sX) ∪ sV i by
          intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto)
        linarith [hp.cond_nonneg (sW i) (sY ∪ sX), hdW i]
      linarith
    have hWi_given_ViVJ : 1 - 7 * δ ≤ condSetFn H (sW i) (sV i ∪ sVJ) := by
      have hdet : condSetFn H (sV i ∪ sVJ) sX = 0 := by
        linarith [hp.cond_subadd (sV i) sVJ sX, hdV i, hVJ_det_X, hp.cond_nonneg (sV i ∪ sVJ) sX]
      have hdrop := hp.cond_drop_of_det (A := sW i) hdet
      have hle := hp.cond_anti (A := sW i) (Finset.subset_union_right (s₁ := sX) (s₂ := sV i ∪ sVJ))
      linarith
    have hI_ViWi_VJ : cmiSetFn H (sV i) (sW i) sVJ ≤ 7 * δ := by
      have h1 : cmiSetFn H (sV i) (sW i) sVJ = condSetFn H (sW i) sVJ - condSetFn H (sW i) (sV i ∪ sVJ) := by
        unfold cmiSetFn condSetFn
        have hu : sW i ∪ (sV i ∪ sVJ) = sV i ∪ sW i ∪ sVJ := by ext x; simp only [Finset.mem_union]; tauto
        rw [hu]; ring
      have h2 : condSetFn H (sW i) sVJ ≤ 1 := le_trans (hp.cond_le_self _ _) (hwW i)
      linarith
    -- H(V_i | V_J) = I(V_i; W_i | V_J) + H(V_i | W_i, V_J) ≤ 7δ + H(Y | U') + H(V_i | W_i, Y) ≤ 14δ
    have hVi_given_WiVJ : condSetFn H (sV i) sU' ≤ 7 * δ := by
      have h1 : condSetFn H (sV i) sU' ≤ condSetFn H (sV i ∪ sY) sU' :=
        hp.cond_mono_left Finset.subset_union_left
      have h2 := hp.cond_chain (sV i) sY sU'
      have h3 : condSetFn H (sV i) (sY ∪ sU') ≤ condSetFn H (sV i) (sW i ∪ sY) :=
        hp.cond_anti (show sW i ∪ sY ⊆ sY ∪ sU' by
          intro x hx; simp only [sU', Finset.mem_union] at hx ⊢; tauto)
      linarith [hunmask i]
    have hsplit : condSetFn H (sV i) sVJ = cmiSetFn H (sV i) (sW i) sVJ + condSetFn H (sV i) sU' := by
      unfold cmiSetFn condSetFn sU'
      have hu : sV i ∪ (sW i ∪ sVJ) = sV i ∪ sW i ∪ sVJ := by ext x; simp only [Finset.mem_union]; tauto
      rw [hu]; ring
    linarith
  -- Final assembly: for every S ⊆ Fin a, |H(V_S) - ρ(S)| ≤ 14 * a * δ
  refine ⟨hδ_nn, fun S => ?_⟩
  obtain ⟨J, hJS, hJind, hJcard, hJdep⟩ := M.exists_max_indep_subset S
  obtain ⟨F, hJF, hF⟩ := M.exists_basis_superset hJind
  have hlo : (M.rank S : ℝ) - δ ≤ H (S.biUnion sV) := by
    have h1 : H (J.biUnion sV) ≤ H (S.biUnion sV) := hp.mono (Finset.biUnion_subset_biUnion_of_subset_left _ hJS)
    have h2 : H (F.biUnion sV) ≤ H (J.biUnion sV) + H ((F \ J).biUnion sV) := by
      have hu : F.biUnion sV = J.biUnion sV ∪ (F \ J).biUnion sV := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨i, hiF, hxi⟩
          by_cases hiJ : i ∈ J
          · exact Or.inl ⟨i, hiJ, hxi⟩
          · exact Or.inr ⟨i, ⟨hiF, hiJ⟩, hxi⟩
        · rintro (⟨i, hiJ, hxi⟩ | ⟨i, ⟨hiF, _⟩, hxi⟩)
          · exact ⟨i, hJF hiJ, hxi⟩
          · exact ⟨i, hiF, hxi⟩
      rw [hu]; exact hp.subadd _ _
    have h3 : H ((F \ J).biUnion sV) ≤ r - (M.rank S : ℝ) := by
      have hcard : ((F \ J).card : ℝ) = r - (M.rank S : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJF, hF.2, hJcard]
        have hle : M.rank S ≤ M.totalRank := M.rank_mono (Finset.subset_univ S)
        rw [Nat.cast_sub hle]
      calc H ((F \ J).biUnion sV)
          ≤ ∑ j ∈ F \ J, H (sV j) := hp.subadd_finset _ _
        _ ≤ ∑ _j ∈ F \ J, (1 : ℝ) := Finset.sum_le_sum fun j _ => hwV j
        _ = ((F \ J).card : ℝ) := by simp
        _ = r - (M.rank S : ℝ) := hcard
    linarith [hbasis_lb F hF]
  have hhi : H (S.biUnion sV) ≤ (M.rank S : ℝ) + 14 * (a : ℝ) * δ := by
    have hu : S.biUnion sV = (S \ J).biUnion sV ∪ J.biUnion sV := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, hiS, hxi⟩
        by_cases hiJ : i ∈ J
        · exact Or.inr ⟨i, hiJ, hxi⟩
        · exact Or.inl ⟨i, ⟨hiS, hiJ⟩, hxi⟩
      · rintro (⟨i, ⟨hiS, _⟩, hxi⟩ | ⟨i, hiJ, hxi⟩)
        · exact ⟨i, hiS, hxi⟩
        · exact ⟨i, hJS hiJ, hxi⟩
    have h1 : H (S.biUnion sV) = H (J.biUnion sV) + condSetFn H ((S \ J).biUnion sV) (J.biUnion sV) := by
      unfold condSetFn; rw [hu]; ring
    have h2 : H (J.biUnion sV) ≤ (M.rank S : ℝ) := by
      calc H (J.biUnion sV)
          ≤ ∑ j ∈ J, H (sV j) := hp.subadd_finset _ _
        _ ≤ ∑ _j ∈ J, (1 : ℝ) := Finset.sum_le_sum fun j _ => hwV j
        _ = (J.card : ℝ) := by simp
        _ = (M.rank S : ℝ) := by exact_mod_cast hJcard
    have h3 : condSetFn H ((S \ J).biUnion sV) (J.biUnion sV) ≤ 14 * (a : ℝ) * δ := by
      calc condSetFn H ((S \ J).biUnion sV) (J.biUnion sV)
          ≤ ∑ i ∈ S \ J, condSetFn H (sV i) (J.biUnion sV) := hp.cond_subadd_finset _ _ _
        _ ≤ ∑ _i ∈ S \ J, (14 * δ) :=
            Finset.sum_le_sum fun i hi => hdep_bound ⟨(i, J), hJdep i hi⟩
        _ = ((S \ J).card : ℝ) * (14 * δ) := by simp
        _ ≤ (a : ℝ) * (14 * δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have : (S \ J).card ≤ a := by
              calc (S \ J).card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ _
                _ = a := by simp
            exact_mod_cast this
        _ = 14 * (a : ℝ) * δ := by ring
    linarith
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by
    have : 1 ≤ a := by
      by_contra ha0
      have h0 : a = 0 := by omega
      subst h0
      have : M.totalRank = 0 := by
        unfold FiniteMatroid.totalRank
        have : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
        rw [this, M.rank_empty]
      omega
    exact_mod_cast this
  rw [abs_le]
  constructor <;> nlinarith

end PolymatroidExtraction

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
