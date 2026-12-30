import InfoTheory.PaperProofs.CernyRankTwo
import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourStateCert

/-!
# Refined Prefix Bounds, Four-State Structural Reduction, and Corollary 1

Formalizes:
- **Lemma 4** (`lem:refined-prefix`): mergeable-pair refined stage-wise prefix bounds.
- **Theorem 4** (`thm:four-state-red`): 5-case structural reduction of any synchronizing
  4-state channel over an arbitrary finite alphabet to the 18-transformation universe `U`.
- **Corollary 1** (`cor:four-state`): unconditional kernel-verified Černý bound `rt ≤ 9`
  for every synchronizing 4-state channel over any finite alphabet.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourState

open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourStateCert

section RefinedPrefix

variable {A k : ℕ} (f : Fin A → Fin k → Fin A)

/-- The set `K` of mergeable pairs `{s, t} ∈ C(Q, 2)` merged by some letter of `f`. -/
def mergeablePairs : Finset (Finset (Fin A)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin A))).filter fun P =>
    ∃ x : Fin k, (P.image fun s => f s x).card = 1

/-- Triples containing no mergeable pair. -/
def nonMergeableTriples : Finset (Finset (Fin A)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin A))).filter fun T =>
    ∀ P ∈ mergeablePairs f, ¬ P ⊆ T

/-- **Lemma 4(1):** If `|Q · u| ≤ 2` and `f` is synchronizing, then
    `rt(f) ≤ |u| + 1 + (A.choose 2 - |K|)`. -/
theorem exists_reset_le_of_nonmergeable_pairs (u : List (Fin k)) (hu : (imgSet f u).card ≤ 2)
    (h : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧
      w.length ≤ u.length + 1 + (A.choose 2 - (mergeablePairs f).card) := by
  classical
  by_cases hu1 : (imgSet f u).card ≤ 1
  · exact ⟨u, (isReset_iff_card_le_one f).2 hu1, by omega⟩
  have hu2 : (imgSet f u).card = 2 := by omega
  have hex : ∃ L, ∃ v : List (Fin k), IsResetSequence f (u ++ v) ∧ v.length = L := by
    obtain ⟨w, hw⟩ := h; exact ⟨_, w, isReset_append f u hw, rfl⟩
  obtain ⟨v, hv, hlen⟩ := Nat.find_spec hex
  have hv_pos : 1 ≤ v.length := by
    by_contra h0
    have hvnil : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hvnil, List.append_nil] at hv
    exact hu1 ((isReset_iff_card_le_one f).1 hv)
  refine ⟨u ++ v, hv, ?_⟩
  rw [List.length_append]
  let target := (Finset.powersetCard 2 (Finset.univ : Finset (Fin A))) \ mergeablePairs f
  have htarget_card : target.card = A.choose 2 - (mergeablePairs f).card := by
    dsimp only [target]
    have hsub : mergeablePairs f ⊆ Finset.powersetCard 2 (Finset.univ : Finset (Fin A)) :=
      Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  suffices hv' : v.length - 1 ≤ target.card by omega
  let g : Fin (v.length - 1) → Finset (Fin A) := fun i => imgSet f (u ++ v.take i.1)
  have hmaps : ∀ i : Fin (v.length - 1), g i ∈ target := by
    intro i
    simp only [target, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    have hcard_le : (g i).card ≤ 2 := (card_imgSet_append_le f u _).trans hu
    have hcard_ge : 2 ≤ (g i).card := by
      by_contra hlt
      have hres : IsResetSequence f (u ++ v.take i.1) :=
        (isReset_iff_card_le_one f).2 (by dsimp only [g] at hlt; omega)
      have hmin := Nat.find_min' hex ⟨v.take i.1, hres, rfl⟩
      simp only [List.length_take] at hmin
      have := i.2; omega
    have hcard2 : (g i).card = 2 := by omega
    refine ⟨hcard2, ?_⟩
    intro hmem
    simp only [mergeablePairs, Finset.mem_filter] at hmem
    obtain ⟨_, x, hx⟩ := hmem
    have hres : IsResetSequence f (u ++ (v.take i.1 ++ [x])) := by
      rw [isReset_iff_card_le_one, ← List.append_assoc, imgSet_append]
      have hEq : (g i).image (fun s => [x].foldl f s) = (g i).image (fun s => f s x) := by
        simp [List.foldl]
      rw [hEq, hx]
    have hmin := Nat.find_min' hex ⟨v.take i.1 ++ [x], hres, rfl⟩
    simp only [List.length_append, List.length_take, List.length_singleton] at hmin
    have := i.2; omega
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    set a := v.take i.1
    set b := (v.drop i.1).take (j.1 - i.1)
    set c := v.drop j.1
    have hdrop : v.drop j.1 = (v.drop i.1).drop (j.1 - i.1) := by
      rw [List.drop_drop]; congr 1; omega
    have hv_eq : v = a ++ b ++ c := by
      simp only [a, b, c, List.append_assoc]
      rw [hdrop, List.take_append_drop, List.take_append_drop]
    have hab : a ++ b = v.take j.1 := by
      simp only [a, b]; rw [← List.take_add]; congr 1; omega
    have hcut := imgSet_cut f (u := u ++ a) (v := b) (r := c)
      (by simp only [g] at hij; rw [List.append_assoc, hab]; exact hij)
    have hres : IsResetSequence f (u ++ (a ++ c)) := by
      rw [isReset_iff_imgSet, ← List.append_assoc, hcut]
      have : u ++ a ++ b ++ c = u ++ v := by rw [hv_eq]; simp [List.append_assoc]
      rw [this, ← isReset_iff_imgSet]; exact hv
    have hshort : (a ++ c).length < v.length := by
      simp only [a, c, List.length_append, List.length_take, List.length_drop]
      have := i.2; have := j.2; omega
    have := Nat.find_min' hex ⟨a ++ c, hres, rfl⟩
    omega
  have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := target)
    (fun i _ => hmaps i) hinj.injOn
  simpa using this

/-- **Lemma 4(2):** If `|S| = 3` and some word compresses `S` to size `≤ 2`, then some word
    of length at most `1 + |nonMergeableTriples f|` compresses `S` to size `≤ 2`. -/
theorem exists_compress_three_le (S : Finset (Fin A)) (hS : S.card = 3)
    (hcomp : ∃ v : List (Fin k), (S.image fun s => v.foldl f s).card ≤ 2) :
    ∃ v : List (Fin k), (S.image fun s => v.foldl f s).card ≤ 2 ∧
      v.length ≤ 1 + (nonMergeableTriples f).card := by
  classical
  have hex : ∃ L, ∃ v : List (Fin k), (S.image fun s => v.foldl f s).card ≤ 2 ∧ v.length = L := by
    obtain ⟨v, hv⟩ := hcomp; exact ⟨_, v, hv, rfl⟩
  obtain ⟨v, hv, hlen⟩ := Nat.find_spec hex
  have hv_pos : 1 ≤ v.length := by
    by_contra h0
    have hvnil : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hvnil] at hv
    simp only [List.foldl_nil, Finset.image_id'] at hv
    omega
  refine ⟨v, hv, ?_⟩
  suffices hv' : v.length - 1 ≤ (nonMergeableTriples f).card by omega
  let g : Fin (v.length - 1) → Finset (Fin A) := fun i => S.image fun s => (v.take i.1).foldl f s
  have hmaps : ∀ i : Fin (v.length - 1), g i ∈ nonMergeableTriples f := by
    intro i
    simp only [nonMergeableTriples, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    have hcard_le : (g i).card ≤ 3 := Finset.card_image_le.trans (le_of_eq hS)
    have hcard_ge : 3 ≤ (g i).card := by
      by_contra hlt
      have hmin := Nat.find_min' hex ⟨v.take i.1, by dsimp only [g] at hlt; omega, rfl⟩
      simp only [List.length_take] at hmin
      have := i.2; omega
    refine ⟨by omega, ?_⟩
    intro P hP hsub
    simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard] at hP
    obtain ⟨⟨_, hP2⟩, x, hx⟩ := hP
    -- Applying `x` to `g i` merges the pair `P ⊆ g i`, dropping cardinality to `≤ 2`
    have hdrop : ((g i).image fun s => f s x).card ≤ 2 := by
      have hsplit : (g i).image (fun s => f s x) =
          (P.image fun s => f s x) ∪ (((g i) \ P).image fun s => f s x) := by
        rw [← Finset.image_union, Finset.union_sdiff_of_subset hsub]
      rw [hsplit]
      have h1 := Finset.card_union_le (P.image fun s => f s x) (((g i) \ P).image fun s => f s x)
      have h2 : (((g i) \ P).image fun s => f s x).card ≤ ((g i) \ P).card := Finset.card_image_le
      have h3 : ((g i) \ P).card = (g i).card - P.card := Finset.card_sdiff_of_subset hsub
      omega
    have himg : S.image (fun s => (v.take i.1 ++ [x]).foldl f s) =
        (g i).image (fun s => f s x) := by
      ext q; simp [g, List.foldl_append]
    have hmin := Nat.find_min' hex ⟨v.take i.1 ++ [x], himg ▸ hdrop, rfl⟩
    simp only [List.length_append, List.length_take, List.length_singleton] at hmin
    have := i.2; omega
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    set a := v.take i.1
    set b := (v.drop i.1).take (j.1 - i.1)
    set c := v.drop j.1
    have hdrop : v.drop j.1 = (v.drop i.1).drop (j.1 - i.1) := by
      rw [List.drop_drop]; congr 1; omega
    have hv_eq : v = a ++ b ++ c := by
      simp only [a, b, c, List.append_assoc]
      rw [hdrop, List.take_append_drop, List.take_append_drop]
    have hab : a ++ b = v.take j.1 := by
      simp only [a, b]; rw [← List.take_add]; congr 1; omega
    have hEq : S.image (fun s => (a ++ c).foldl f s) = S.image (fun s => v.foldl f s) := by
      have h1 : S.image (fun s => (a ++ c).foldl f s) =
          (S.image fun s => a.foldl f s).image (fun s => c.foldl f s) := by
        ext q; simp [List.foldl_append]
      have h2 : S.image (fun s => v.foldl f s) =
          (S.image fun s => (a ++ b).foldl f s).image (fun s => c.foldl f s) := by
        rw [hv_eq]; ext q; simp [List.foldl_append]
      rw [h1, h2, hab]
      congr 1
    have hshort : (a ++ c).length < v.length := by
      simp only [a, c, List.length_append, List.length_take, List.length_drop]
      have := i.2; have := j.2; omega
    have := Nat.find_min' hex ⟨a ++ c, hEq ▸ hv, rfl⟩
    omega
  have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := nonMergeableTriples f)
    (fun i _ => hmaps i) hinj.injOn
  simpa using this

end RefinedPrefix

section FourStateReduction

/-- For a rank-3 map `g : Fin 4 → Fin 4`, there is a unique pair `{s0, s1}` merged by `g`. -/
lemma rank_three_kernel_pair {g : Fin 4 → Fin 4} (hg : (Finset.univ.image g).card = 3) :
    ∃ s0 s1 : Fin 4, s0 ≠ s1 ∧ g s0 = g s1 ∧
      ∀ a b : Fin 4, g a = g b → a = b ∨ ({a, b} : Finset (Fin 4)) = {s0, s1} := by
  classical
  -- `g` is not injective since `|im g| = 3 < 4`
  have hnotinj : ¬ Function.Injective g := by
    intro hinj
    have := Finset.card_image_of_injective Finset.univ hinj
    simp at this; omega
  unfold Function.Injective at hnotinj
  push_neg at hnotinj
  obtain ⟨s0, s1, hEq, hne⟩ := hnotinj
  refine ⟨s0, s1, hne, hEq, ?_⟩
  -- `g` is injective on `univ \ {s0}` since `|(univ \ {s0}).image g| = |univ.image g| = 3 = |univ \ {s0}|`
  have himg_eq : (Finset.univ.erase s0).image g = Finset.univ.image g := by
    apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    by_cases hx : x = s0
    · subst hx
      exact Finset.mem_image.mpr ⟨s1, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hEq.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  have hcard_eq : ((Finset.univ.erase s0).image g).card = (Finset.univ.erase s0).card := by
    rw [himg_eq, hg, Finset.card_erase_of_mem (Finset.mem_univ s0)]; simp
  have hinj_on := Finset.card_image_iff.mp hcard_eq
  intro a b hab
  by_cases ha : a = s0
  · subst a
    by_cases hb : b = s0
    · left; exact hb.symm
    · right
      have hb1 : b = s1 := hinj_on
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩))
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
        (hab.symm.trans hEq)
      subst hb1; rfl
  · by_cases hb : b = s0
    · subst b
      right
      have ha1 : a = s1 := hinj_on
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩))
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
        (hab.trans hEq)
      subst ha1; ext x; simp [or_comm]
    · left
      exact hinj_on
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩))
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩))
        hab

/-- **Theorem 4 (Four-State Structural Reduction):**
    Every synchronizing 4-state channel over an arbitrary finite alphabet satisfies at least
    one of (C1) `rt ≤ 7`, (C2) `rt ≤ 9`, (C3i) `rt ≤ 8`, (C3ii) `rt ≤ 9`, or (C3iii)
    conjugation into the 18-transformation universe `U = G_0 ∪ N_0`. -/
theorem four_state_reduction_to_U {k : ℕ} (f : Fin 4 → Fin k → Fin 4)
    (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ((∃ x : Fin k, (imgSet f [x]).card ≤ 2) ∧ ∃ w, IsResetSequence f w ∧ w.length ≤ 7) ∨
    ((∀ x : Fin k, 3 ≤ (imgSet f [x]).card) ∧ 2 ≤ (mergeablePairs f).card ∧
      ∃ w, IsResetSequence f w ∧ w.length ≤ 9) ∨
    ((∀ x : Fin k, 3 ≤ (imgSet f [x]).card) ∧
      (∃ κ, mergeablePairs f = {κ} ∧ ∃ y : Fin k, (imgSet f [y]).card = 3 ∧ κ ⊆ imgSet f [y]) ∧
      ∃ w, IsResetSequence f w ∧ w.length ≤ 8) ∨
    ((∀ x : Fin k, 3 ≤ (imgSet f [x]).card) ∧ (mergeablePairs f).card = 1 ∧
      (∃ u : List (Fin k), u.length ≤ 3 ∧ (imgSet f u).card ≤ 2) ∧
      ∃ w, IsResetSequence f w ∧ w.length ≤ 9) ∨
    (∃ σ : Equiv.Perm (Fin 4), ∀ x : Fin k, isInU (fun s => σ (f (σ.symm s) x))) := by
  classical
  -- Case (C1): some letter has rank ≤ 2
  by_cases hC1 : ∃ x : Fin k, (imgSet f [x]).card ≤ 2
  · left
    obtain ⟨x, hx⟩ := hC1
    obtain ⟨w, hw, hlen⟩ := exists_reset_le_of_rank_two f [x] hx hsync
    refine ⟨⟨x, hx⟩, w, hw, ?_⟩
    simp only [List.length_singleton] at hlen
    have : (4 : ℕ).choose 2 = 6 := by decide
    omega
  push_neg at hC1
  have hge3 : ∀ x : Fin k, 3 ≤ (imgSet f [x]).card := fun x => hC1 x
  -- Some letter has rank ≤ 3 (hence = 3), so `|mergeablePairs f| ≥ 1`
  obtain ⟨y0, hy0_le⟩ := exists_letter_rank_lt f (by norm_num : 2 ≤ 4) hsync
  have hy0_eq : (imgSet f [y0]).card = 3 := by have := hge3 y0; omega
  have hK_nonempty : 1 ≤ (mergeablePairs f).card := by
    have himg : Finset.univ.image (fun s => f s y0) = imgSet f [y0] := by
      ext q; simp [imgSet]
    obtain ⟨s0, s1, hne, hEq, _⟩ := rank_three_kernel_pair (himg.symm ▸ hy0_eq)
    apply Finset.card_pos.mpr
    refine ⟨{s0, s1}, ?_⟩
    simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨Finset.card_pair hne, y0, ?_⟩
    have : ({s0, s1} : Finset (Fin 4)).image (fun s => f s y0) = {f s0 y0} := by
      ext q; simp [hEq]
    rw [this, Finset.card_singleton]
  -- Case (C2): `|K| ≥ 2`
  by_cases hC2 : 2 ≤ (mergeablePairs f).card
  · right; left
    -- At most 2 triples contain no mergeable pair (since `y0`'s kernel pair is in 2 of the 4 triples)
    obtain ⟨P0, hP0⟩ := Finset.card_pos.mp (by omega : 0 < (mergeablePairs f).card)
    have hP0_card : P0.card = 2 := by
      simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard] at hP0
      exact hP0.1.2
    -- Count triples containing `P0`: `P0 ∪ {z}` for each `z ∈ univ \ P0` (2 such triples)
    have htri_le : (nonMergeableTriples f).card ≤ 2 := by
      have hcompl : (Finset.univ \ P0).image (fun z => insert z P0) ⊆
          (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))) \ nonMergeableTriples f := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨z, hz, rfl⟩
        rw [Finset.mem_sdiff] at hz
        simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          nonMergeableTriples, Finset.mem_filter, not_and, not_forall, not_not]
        refine ⟨by rw [Finset.card_insert_of_notMem hz.2, hP0_card], ?_⟩
        intro _
        exact ⟨P0, hP0, Finset.subset_insert z P0⟩
      have hinj : Set.InjOn (fun z => insert z P0) (↑(Finset.univ \ P0) : Set (Fin 4)) := by
        intro z1 hz1 z2 hz2 hEq
        simp only [Finset.mem_coe, Finset.mem_sdiff] at hz1 hz2
        dsimp only at hEq
        have : z1 ∈ insert z2 P0 := hEq ▸ Finset.mem_insert_self z1 P0
        rw [Finset.mem_insert] at this
        exact this.resolve_right hz1.2
      have hcard_ge : 2 ≤ ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))) \
          nonMergeableTriples f).card := by
        calc 2 = (Finset.univ \ P0).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                hP0_card]
          _ = ((Finset.univ \ P0).image (fun z => insert z P0)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card hcompl
      have hsub : nonMergeableTriples f ⊆ Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) :=
        Finset.filter_subset _ _
      have htot : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))).card = 4 := by decide
      rw [Finset.card_sdiff_of_subset hsub, htot] at hcard_ge
      omega
    -- Compress `imgSet f [y0]` to size ≤ 2 in at most `1 + 2 = 3` steps
    have hcomp_ex : ∃ v : List (Fin k), ((imgSet f [y0]).image fun s => v.foldl f s).card ≤ 2 := by
      obtain ⟨w, hw⟩ := hsync
      refine ⟨w, ?_⟩
      have h1 : ((imgSet f [y0]).image fun s => w.foldl f s) = imgSet f ([y0] ++ w) :=
        (imgSet_append f [y0] w).symm
      rw [h1]
      have h2 := (isReset_iff_card_le_one f).mp (isReset_append f [y0] hw)
      omega
    obtain ⟨v, hv, hvlen⟩ := exists_compress_three_le f (imgSet f [y0]) hy0_eq hcomp_ex
    have huv : (imgSet f ([y0] ++ v)).card ≤ 2 := by
      rw [imgSet_append]; exact hv
    obtain ⟨w, hw, hwlen⟩ := exists_reset_le_of_nonmergeable_pairs f ([y0] ++ v) huv hsync
    refine ⟨hge3, hC2, w, hw, ?_⟩
    simp only [List.length_append, List.length_singleton] at hwlen
    have : (4 : ℕ).choose 2 = 6 := by decide
    omega
  -- Now `|K| = 1`, say `K = {κ}`
  have hK1 : (mergeablePairs f).card = 1 := by omega
  obtain ⟨κ, hK_eq⟩ := Finset.card_eq_one.mp hK1
  -- Case (C3i): some rank-3 letter `y` has `κ ⊆ imgSet f [y]`
  by_cases hC3i : ∃ y : Fin k, (imgSet f [y]).card = 3 ∧ κ ⊆ imgSet f [y]
  · right; right; left
    obtain ⟨y, hy3, hκsub⟩ := hC3i
    -- `y` merges `κ`, so `|imgSet f [y, y]| ≤ 2`
    have hκ_mem : κ ∈ mergeablePairs f := hK_eq ▸ Finset.mem_singleton_self κ
    have hκ_card : κ.card = 2 := by
      simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard] at hκ_mem
      exact hκ_mem.1.2
    -- Check that `y` merges `κ` (since `y` has rank 3, its kernel pair is in `K = {κ}`)
    have hy_merges_κ : (κ.image fun s => f s y).card = 1 := by
      have himg : Finset.univ.image (fun s => f s y) = imgSet f [y] := by ext q; simp [imgSet]
      obtain ⟨s0, s1, hne, hEq, _⟩ := rank_three_kernel_pair (himg.symm ▸ hy3)
      have hpair_mem : ({s0, s1} : Finset (Fin 4)) ∈ mergeablePairs f := by
        simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        refine ⟨Finset.card_pair hne, y, ?_⟩
        have : ({s0, s1} : Finset (Fin 4)).image (fun s => f s y) = {f s0 y} := by
          ext q; simp [hEq]
        rw [this, Finset.card_singleton]
      rw [hK_eq, Finset.mem_singleton] at hpair_mem
      rw [← hpair_mem]
      have : ({s0, s1} : Finset (Fin 4)).image (fun s => f s y) = {f s0 y} := by
        ext q; simp [hEq]
      rw [this, Finset.card_singleton]
    have hyy_card : (imgSet f [y, y]).card ≤ 2 := by
      have h1 : imgSet f [y, y] = (imgSet f [y]).image (fun s => f s y) := by
        have := imgSet_append f [y] [y]
        simpa [List.foldl] using this
      rw [h1]
      have hsplit : (imgSet f [y]).image (fun s => f s y) =
          (κ.image fun s => f s y) ∪ (((imgSet f [y]) \ κ).image fun s => f s y) := by
        rw [← Finset.image_union, Finset.union_sdiff_of_subset hκsub]
      rw [hsplit]
      have h2 := Finset.card_union_le (κ.image fun s => f s y)
        (((imgSet f [y]) \ κ).image fun s => f s y)
      have h3 : (((imgSet f [y]) \ κ).image fun s => f s y).card ≤ ((imgSet f [y]) \ κ).card :=
        Finset.card_image_le
      have h4 : ((imgSet f [y]) \ κ).card = (imgSet f [y]).card - κ.card :=
        Finset.card_sdiff_of_subset hκsub
      omega
    obtain ⟨w, hw, hwlen⟩ := exists_reset_le_of_nonmergeable_pairs f [y, y] hyy_card hsync
    refine ⟨hge3, ⟨κ, hK_eq, y, hy3, hκsub⟩, w, hw, ?_⟩
    simp only [List.length_cons, List.length_nil] at hwlen
    have : (4 : ℕ).choose 2 = 6 := by decide
    omega
  -- Case (C3ii): some word `u` of length ≤ 3 has `|imgSet f u| ≤ 2`
  by_cases hC3ii : ∃ u : List (Fin k), u.length ≤ 3 ∧ (imgSet f u).card ≤ 2
  · right; right; right; left
    obtain ⟨u, hulen, hu2⟩ := hC3ii
    obtain ⟨w, hw, hwlen⟩ := exists_reset_le_of_rank_two f u hu2 hsync
    refine ⟨hge3, hK1, ⟨u, hulen, hu2⟩, w, hw, ?_⟩
    have : (4 : ℕ).choose 2 = 6 := by decide
    omega
  -- Case (C3iii): conjugate into `U = G_0 ∪ N_0`
  right; right; right; right
  push_neg at hC3i hC3ii
  -- Unpack `κ = {s0, s1}`
  have hκ_mem : κ ∈ mergeablePairs f := hK_eq ▸ Finset.mem_singleton_self κ
  have hκ_card : κ.card = 2 := by
    simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard] at hκ_mem
    exact hκ_mem.1.2
  obtain ⟨s0, s1, hs01, hκ_pair⟩ := Finset.card_eq_two.mp hκ_card
  -- Every letter `x` is either a bijection (`rank = 4`) or a rank-3 map with kernel pair `κ`
  have hletter_dich : ∀ x : Fin k,
      Function.Bijective (fun s => f s x) ∨
      ((imgSet f [x]).card = 3 ∧ f s0 x = f s1 x ∧
        (imgSet f [x] = Finset.univ.erase s0 ∨ imgSet f [x] = Finset.univ.erase s1)) := by
    intro x
    have hle4 : (imgSet f [x]).card ≤ 4 := by
      calc (imgSet f [x]).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by simp
    have hge := hge3 x
    by_cases h4 : (imgSet f [x]).card = 4
    · left
      have himg : (Finset.univ.image (fun s => f s x)).card = (Finset.univ : Finset (Fin 4)).card := by
        have : Finset.univ.image (fun s => f s x) = imgSet f [x] := by ext q; simp [imgSet]
        rw [this, h4]; simp
      have hinj := Finset.card_image_iff.mp himg
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b hab => hinj (Finset.mem_coe.mpr (Finset.mem_univ a))
        (Finset.mem_coe.mpr (Finset.mem_univ b)) hab, rfl⟩
    · right
      have h3 : (imgSet f [x]).card = 3 := by omega
      have himg : Finset.univ.image (fun s => f s x) = imgSet f [x] := by ext q; simp [imgSet]
      obtain ⟨a, b, hab, hfab, _⟩ := rank_three_kernel_pair (himg.symm ▸ h3)
      have hpair_eq : ({a, b} : Finset (Fin 4)) = κ := by
        have hmem : ({a, b} : Finset (Fin 4)) ∈ mergeablePairs f := by
          simp only [mergeablePairs, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.subset_univ, true_and]
          refine ⟨Finset.card_pair hab, x, ?_⟩
          have : ({a, b} : Finset (Fin 4)).image (fun s => f s x) = {f a x} := by
            ext q; simp [hfab]
          rw [this, Finset.card_singleton]
        rw [hK_eq, Finset.mem_singleton] at hmem; exact hmem
      have hfs01 : f s0 x = f s1 x := by
        have h0 : s0 ∈ ({a, b} : Finset (Fin 4)) := by rw [hpair_eq, hκ_pair]; simp
        have h1 : s1 ∈ ({a, b} : Finset (Fin 4)) := by rw [hpair_eq, hκ_pair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
        rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
        · rfl
        · exact hfab
        · exact hfab.symm
        · rfl
      -- Since `¬ κ ⊆ imgSet f [x]`, either `s0 ∉ imgSet f [x]` or `s1 ∉ imgSet f [x]`
      have hnot_sub : ¬ κ ⊆ imgSet f [x] := hC3i x h3
      have hmiss : s0 ∉ imgSet f [x] ∨ s1 ∉ imgSet f [x] := by
        by_contra hboth
        push_neg at hboth
        apply hnot_sub
        rw [hκ_pair]
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact hboth.1; exact hboth.2]
      refine ⟨h3, hfs01, ?_⟩
      rcases hmiss with hm0 | hm1
      · left
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          exact Finset.mem_erase.mpr ⟨fun h => hm0 (h ▸ hq), Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ s0)]; simp [h3]
      · right
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          exact Finset.mem_erase.mpr ⟨fun h => hm1 (h ▸ hq), Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ s1)]; simp [h3]
  -- Helper: if some rank-3 letter has image `univ.erase t` (`t ∈ {s0, s1}`), then every
  -- permutation `π` satisfies `f t π ∈ κ`.
  have hperm_maps : ∀ (t : Fin 4), t ∈ κ →
      (∃ y : Fin k, imgSet f [y] = Finset.univ.erase t) →
      ∀ π : Fin k, Function.Bijective (fun s => f s π) → f t π ∈ κ := by
    intro t ht ⟨y, hy_img⟩ π hπ
    by_contra hnotκ
    -- Then `imgSet f [y, π] = univ.erase (f t π) ⊇ κ`
    have hsub : κ ⊆ imgSet f [y, π] := by
      intro q hq
      have hqne : q ≠ f t π := fun h => hnotκ (h ▸ hq)
      obtain ⟨r, hr⟩ := hπ.2 q
      have hrne : r ≠ t := fun h => hqne (by rw [← hr, h])
      have hrmem : r ∈ imgSet f [y] := by rw [hy_img]; exact Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩
      have h1 : imgSet f [y, π] = (imgSet f [y]).image (fun s => f s π) := by
        simpa [List.foldl] using imgSet_append f [y] [π]
      rw [h1]
      exact Finset.mem_image.mpr ⟨r, hrmem, hr⟩
    -- And `y` has rank 3, so `y` merges `κ`, giving `|imgSet f [y, π, y]| ≤ 2`!
    have hy3 : (imgSet f [y]).card = 3 := by
      rw [hy_img, Finset.card_erase_of_mem (Finset.mem_univ t)]; simp
    have hy_merges : f s0 y = f s1 y := by
      rcases hletter_dich y with hbij | ⟨_, hfs, _⟩
      · have := Finset.card_image_of_injective Finset.univ hbij.1
        have hEq : Finset.univ.image (fun s => f s y) = imgSet f [y] := by ext q; simp [imgSet]
        rw [hEq, hy3] at this; simp at this
      · exact hfs
    have hcard_ypy : (imgSet f [y, π, y]).card ≤ 2 := by
      have h1 : imgSet f [y, π, y] = (imgSet f [y, π]).image (fun s => f s y) := by
        simpa [List.foldl] using imgSet_append f [y, π] [y]
      rw [h1]
      have hcard_yp : (imgSet f [y, π]).card ≤ 3 := by
        have h2 : imgSet f [y, π] = (imgSet f [y]).image (fun s => f s π) := by
          simpa [List.foldl] using imgSet_append f [y] [π]
        rw [h2]; exact Finset.card_image_le.trans (le_of_eq hy3)
      have hsplit : (imgSet f [y, π]).image (fun s => f s y) =
          (κ.image fun s => f s y) ∪ (((imgSet f [y, π]) \ κ).image fun s => f s y) := by
        rw [← Finset.image_union, Finset.union_sdiff_of_subset hsub]
      rw [hsplit]
      have hκ1 : (κ.image fun s => f s y).card = 1 := by
        rw [hκ_pair]
        have : ({s0, s1} : Finset (Fin 4)).image (fun s => f s y) = {f s0 y} := by
          ext q; simp [hy_merges]
        rw [this, Finset.card_singleton]
      have h2 := Finset.card_union_le (κ.image fun s => f s y)
        (((imgSet f [y, π]) \ κ).image fun s => f s y)
      have h3 : (((imgSet f [y, π]) \ κ).image fun s => f s y).card ≤ ((imgSet f [y, π]) \ κ).card :=
        Finset.card_image_le
      have h4 : ((imgSet f [y, π]) \ κ).card = (imgSet f [y, π]).card - κ.card :=
        Finset.card_sdiff_of_subset hsub
      omega
    exact absurd hcard_ypy (not_le.mpr (hC3ii [y, π, y] (by simp)))
  -- Cannot have BOTH `univ.erase s0` and `univ.erase s1` as rank-3 images
  have hnot_both : ¬ ((∃ y : Fin k, imgSet f [y] = Finset.univ.erase s0) ∧
      (∃ y : Fin k, imgSet f [y] = Finset.univ.erase s1)) := by
    rintro ⟨hyA, hyB⟩
    -- Then every letter preserves `{univ, univ.erase s0, univ.erase s1}`!
    let closed : Finset (Fin 4) → Prop := fun S =>
      S = Finset.univ ∨ S = Finset.univ.erase s0 ∨ S = Finset.univ.erase s1
    have hstep : ∀ (x : Fin k) (S : Finset (Fin 4)), closed S →
        closed (S.image fun s => f s x) := by
      intro x S hS
      rcases hletter_dich x with hbij | ⟨hx3, hfs01, himg_or⟩
      · -- Permutation `π` maps `κ` onto `κ`, hence maps `{s0, s1}` onto `{s0, s1}`
        have hm0 : f s0 x ∈ κ := hperm_maps s0 (by rw [hκ_pair]; simp) hyA x hbij
        have hm1 : f s1 x ∈ κ := hperm_maps s1 (by rw [hκ_pair]; simp) hyB x hbij
        rcases hS with rfl | rfl | rfl
        · left
          ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          exact hbij.2 q
        · -- Image of `univ.erase s0` is `univ.erase (f s0 x)`
          have hEq : (Finset.univ.erase s0).image (fun s => f s x) = Finset.univ.erase (f s0 x) := by
            ext q
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨r, hr, rfl⟩; exact fun h => hr (hbij.1 h)
            · intro hq
              obtain ⟨r, rfl⟩ := hbij.2 q
              exact ⟨r, fun h => hq (congrArg (fun s => f s x) h), rfl⟩
          rw [hEq]
          rw [hκ_pair] at hm0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
          rcases hm0 with h | h <;> rw [h]
          · right; left; rfl
          · right; right; rfl
        · have hEq : (Finset.univ.erase s1).image (fun s => f s x) = Finset.univ.erase (f s1 x) := by
            ext q
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨r, hr, rfl⟩; exact fun h => hr (hbij.1 h)
            · intro hq
              obtain ⟨r, rfl⟩ := hbij.2 q
              exact ⟨r, fun h => hq (congrArg (fun s => f s x) h), rfl⟩
          rw [hEq]
          rw [hκ_pair] at hm1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
          rcases hm1 with h | h <;> rw [h]
          · right; left; rfl
          · right; right; rfl
      · -- Rank-3 map with `f s0 x = f s1 x`: maps `univ`, `univ.erase s0`, and `univ.erase s1`
        -- all onto `imgSet f [x]`!
        have honto : S.image (fun s => f s x) = imgSet f [x] := by
          rcases hS with rfl | rfl | rfl
          · ext q; simp [imgSet]
          · ext q
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              imgSet, List.foldl_cons, List.foldl_nil]
            constructor
            · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
            · rintro ⟨r, rfl⟩
              by_cases hr : r = s0
              · exact ⟨s1, hs01.symm, by rw [hr, hfs01]⟩
              · exact ⟨r, hr, rfl⟩
          · ext q
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
              imgSet, List.foldl_cons, List.foldl_nil]
            constructor
            · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
            · rintro ⟨r, rfl⟩
              by_cases hr : r = s1
              · exact ⟨s0, hs01, by rw [hr, hfs01]⟩
              · exact ⟨r, hr, rfl⟩
        rw [honto]
        rcases himg_or with h | h
        · right; left; exact h
        · right; right; exact h
    have hfold : ∀ (w : List (Fin k)), closed (imgSet f w) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => left; ext q; simp [imgSet]
      | append_singleton w x ih =>
        have h1 : imgSet f (w ++ [x]) = (imgSet f w).image (fun s => f s x) := by
          simpa [List.foldl] using imgSet_append f w [x]
        rw [h1]; exact hstep x _ ih
    obtain ⟨w, hw⟩ := hsync
    have h1 := (isReset_iff_card_le_one f).mp hw
    rcases hfold w with h | h | h
    · rw [h] at h1; simp at h1
    · rw [h, Finset.card_erase_of_mem (Finset.mem_univ s0)] at h1; simp at h1
    · rw [h, Finset.card_erase_of_mem (Finset.mem_univ s1)] at h1; simp at h1
  -- Pick the unique missing state `t0 ∈ {s0, s1}` and the other state `t1 ∈ {s0, s1}`
  have hsingle : ∃ t0 t1 : Fin 4, t0 ≠ t1 ∧ κ = {t0, t1} ∧
      (∀ x : Fin k, (imgSet f [x]).card = 3 → imgSet f [x] = Finset.univ.erase t0) ∧
      (∃ y : Fin k, imgSet f [y] = Finset.univ.erase t0) := by
    rcases hletter_dich y0 with hbij | ⟨_, _, hy0_A | hy0_B⟩
    · have := Finset.card_image_of_injective Finset.univ hbij.1
      have hEq : Finset.univ.image (fun s => f s y0) = imgSet f [y0] := by ext q; simp [imgSet]
      rw [hEq, hy0_eq] at this; simp at this
    · refine ⟨s0, s1, hs01, hκ_pair, ?_, ⟨y0, hy0_A⟩⟩
      intro x hx3
      rcases hletter_dich x with hbij | ⟨_, _, hA | hB⟩
      · have := Finset.card_image_of_injective Finset.univ hbij.1
        have hEq : Finset.univ.image (fun s => f s x) = imgSet f [x] := by ext q; simp [imgSet]
        rw [hEq, hx3] at this; simp at this
      · exact hA
      · exact absurd ⟨⟨y0, hy0_A⟩, ⟨x, hB⟩⟩ hnot_both
    · refine ⟨s1, s0, hs01.symm, by rw [hκ_pair]; ext q; simp [or_comm], ?_, ⟨y0, hy0_B⟩⟩
      intro x hx3
      rcases hletter_dich x with hbij | ⟨_, _, hA | hB⟩
      · have := Finset.card_image_of_injective Finset.univ hbij.1
        have hEq : Finset.univ.image (fun s => f s x) = imgSet f [x] := by ext q; simp [imgSet]
        rw [hEq, hx3] at this; simp at this
      · exact absurd ⟨⟨x, hA⟩, ⟨y0, hy0_B⟩⟩ hnot_both
      · exact hB
  obtain ⟨t0, t1, ht01, hκ_t, hall_img, hex_y⟩ := hsingle
  -- Construct a relabeling `σ : Equiv.Perm (Fin 4)` sending `t0 ↦ 0`, `t1 ↦ 1`
  have hrem_card : (Finset.univ \ ({t0, t1} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair ht01]
  obtain ⟨t2, t3, ht23, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have ht2_ne : t2 ≠ t0 ∧ t2 ≠ t1 := by
    have : t2 ∈ Finset.univ \ ({t0, t1} : Finset (Fin 4)) := by rw [hrem_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  have ht3_ne : t3 ≠ t0 ∧ t3 ≠ t1 := by
    have : t3 ∈ Finset.univ \ ({t0, t1} : Finset (Fin 4)) := by rw [hrem_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  -- Define `σ_inv : Fin 4 → Fin 4` sending `0 ↦ t0, 1 ↦ t1, 2 ↦ t2, 3 ↦ t3`
  let σ_inv : Fin 4 → Fin 4 := fun | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3
  have hσ_inj : Function.Injective σ_inv := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [σ_inv] at hab
    all_goals first | rfl | exact absurd hab ht01 | exact absurd hab.symm ht01 |
      exact absurd hab ht2_ne.1 | exact absurd hab.symm ht2_ne.1 |
      exact absurd hab ht2_ne.2 | exact absurd hab.symm ht2_ne.2 |
      exact absurd hab ht3_ne.1 | exact absurd hab.symm ht3_ne.1 |
      exact absurd hab ht3_ne.2 | exact absurd hab.symm ht3_ne.2 |
      exact absurd hab ht23 | exact absurd hab.symm ht23
  let σ_equiv : Equiv.Perm (Fin 4) :=
    (Equiv.ofBijective σ_inv ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, rfl⟩)).symm
  refine ⟨σ_equiv, fun x => ?_⟩
  have hsym0 : σ_equiv.symm 0 = t0 := rfl
  have hsym1 : σ_equiv.symm 1 = t1 := rfl
  have hσ0 : σ_equiv t0 = 0 := σ_equiv.apply_symm_apply 0
  have hσ1 : σ_equiv t1 = 1 := σ_equiv.apply_symm_apply 1
  rcases hletter_dich x with hbij | ⟨hx3, hfs01, _⟩
  · -- Permutation: maps into `G_0`
    left
    refine ⟨σ_equiv.bijective.comp (hbij.comp σ_equiv.symm.bijective), ?_⟩
    have hm : f t0 x ∈ κ := hperm_maps t0 (by rw [hκ_t]; simp) hex_y x hbij
    rw [hκ_t] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    dsimp only
    rw [hsym0]
    rcases hm with h | h <;> rw [h]
    · left; exact hσ0
    · right; exact hσ1
  · -- Rank-3 map: maps into `N_0`
    right
    have hft01 : f t0 x = f t1 x := by
      have h0 : t0 ∈ ({s0, s1} : Finset (Fin 4)) := by rw [← hκ_pair, hκ_t]; simp
      have h1 : t1 ∈ ({s0, s1} : Finset (Fin 4)) := by rw [← hκ_pair, hκ_t]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
      · rfl
      · exact hfs01
      · exact hfs01.symm
      · rfl
    refine ⟨by dsimp only; rw [hsym0, hsym1, hft01], ?_⟩
    have himg_x : imgSet f [x] = Finset.univ.erase t0 := hall_img x hx3
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hq_iff : (∃ a : Fin 4, σ_equiv (f (σ_equiv.symm a) x) = q) ↔
        σ_equiv.symm q ∈ imgSet f [x] := by
      simp only [imgSet, List.foldl_cons, List.foldl_nil, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨σ_equiv.symm a, by rw [← ha, Equiv.symm_apply_apply]⟩
      · rintro ⟨s, hs⟩
        exact ⟨σ_equiv s, by rw [Equiv.symm_apply_apply, hs, Equiv.apply_symm_apply]⟩
    rw [hq_iff, himg_x, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    constructor
    · intro hne
      have hq0 : q ≠ 0 := fun h => hne (by rw [h, hsym0])
      fin_cases q <;> simp_all
    · intro hmem hEq
      have : q = 0 := by rw [← σ_equiv.apply_symm_apply q, hEq, hσ0]
      rcases hmem with rfl | rfl | rfl <;> exact absurd this (by decide)

/-- **Corollary 1 (Four-State Černý Bound Over Arbitrary Alphabets):**
    Every synchronizing 4-state channel over any finite input alphabet satisfies `rt ≤ 9 = (4 - 1)^2`. -/
theorem statement_of_eq_four {k : ℕ} (f : Fin 4 → Fin k → Fin 4)
    (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ (4 - 1) ^ 2 := by
  rcases four_state_reduction_to_U f hsync with
    ⟨_, w, hw, hlen⟩ | ⟨_, _, w, hw, hlen⟩ | ⟨_, _, w, hw, hlen⟩ |
    ⟨_, _, _, w, hw, hlen⟩ | ⟨σ, hU⟩
  · exact ⟨w, hw, by omega⟩
  · exact ⟨w, hw, by omega⟩
  · exact ⟨w, hw, by omega⟩
  · exact ⟨w, hw, by omega⟩
  · -- Conjugated channel `f'` has all letters in `U`
    let f' : Fin 4 → Fin k → Fin 4 := fun s x => σ (f (σ.symm s) x)
    have hfold : ∀ (w : List (Fin k)) (s : Fin 4),
        w.foldl f' s = σ (w.foldl f (σ.symm s)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro s; simp
      | append_singleton w x ih =>
        intro s
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, f',
          Equiv.symm_apply_apply]
    have hsync' : ∃ w : List (Fin k), IsResetSequence f' w := by
      obtain ⟨w, hw⟩ := hsync
      exact ⟨w, fun s t => by rw [hfold, hfold, hw]⟩
    obtain ⟨w, hw', hlen⟩ := exists_reset_le_nine_of_in_U f' hU hsync'
    refine ⟨w, ?_, by omega⟩
    intro s t
    have h1 := hw' (σ s) (σ t)
    rw [hfold, hfold, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    exact σ.injective h1

end FourStateReduction

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourState
