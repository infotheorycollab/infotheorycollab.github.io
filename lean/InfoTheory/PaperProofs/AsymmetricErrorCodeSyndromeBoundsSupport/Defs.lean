import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Abelian syndrome codes for two asymmetric errors: definitions and Lemma 1

A binary word of length `n` is identified with its support, a subset `x` of a ground set
`U : Finset ι` of coordinates (`n = U.card`). A label tuple is `a : ι → G` with `G` an additive
commutative group; the syndrome of `x` is `∑ i ∈ x, a i`. Restricting a tuple to a subset
`J ⊆ U` of coordinates is just replacing `U` by `J`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G]

/-- Syndrome `∑_{i ∈ x} a_i` of the word with support `x`. -/
def syn (a : ι → G) (x : Finset ι) : G := ∑ i ∈ x, a i

/-- Asymmetric distance `d_a(x,y) = max(N(x,y), N(y,x))`, `N(x,y) = |x \ y|`. -/
def dA (x y : Finset ι) : ℕ := max (x \ y).card (y \ x).card

/-- A code corrects two asymmetric errors iff distinct codewords have `d_a ≥ 3`. -/
def IsTwoAEC (C : Finset (Finset ι)) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ dA x y

variable [DecidableEq G]

/-- The syndrome class (fiber) `C_s(a) = {x ⊆ U : ∑_{i∈x} a_i = s}`. -/
def fiber (a : ι → G) (U : Finset ι) (s : G) : Finset (Finset ι) :=
  U.powerset.filter (fun x => syn a x = s)

/-- Admissibility: the sums of the subsets of `U` of size at most two are pairwise distinct. -/
def Admissible (a : ι → G) (U : Finset ι) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, A.card ≤ 2 → B.card ≤ 2 → syn a A = syn a B → A = B

/-- A disjoint short-sum collision `{A,B}` of `a` on `U`. -/
def IsCollision (a : ι → G) (U A B : Finset ι) : Prop :=
  A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧ (A ∪ B).Nonempty ∧ A.card ≤ 2 ∧ B.card ≤ 2 ∧
    syn a A = syn a B

omit [DecidableEq G] in
theorem syn_union {a : ι → G} {x y : Finset ι} (h : Disjoint x y) :
    syn a (x ∪ y) = syn a x + syn a y := by
  unfold syn; rw [sum_union h]

omit [DecidableEq G] in
theorem syn_split (a : ι → G) (x S : Finset ι) :
    syn a x = syn a (x \ S) + syn a (x ∩ S) := by
  rw [← syn_union (disjoint_sdiff_inter x S), sdiff_union_inter]

omit [DecidableEq G] in
theorem syn_empty (a : ι → G) : syn a (∅ : Finset ι) = 0 := by simp [syn]

theorem mem_fiber {a : ι → G} {U : Finset ι} {s : G} {x : Finset ι} :
    x ∈ fiber a U s ↔ x ⊆ U ∧ syn a x = s := by
  simp [fiber]

theorem IsCollision.symm {a : ι → G} {U A B : Finset ι} (h : IsCollision a U A B) :
    IsCollision a U B A := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h1, h3.symm, by rwa [union_comm], h6, h5, h7.symm⟩

/-- Core of Lemma 1(1): a word of the class matching side `A` of a collision has a partner in
the same class at asymmetric distance at most two. -/
theorem collision_partner {a : ι → G} {U A B : Finset ι} (hc : IsCollision a U A B)
    {s : G} {x : Finset ι} (hx : x ∈ fiber a U s) (hxA : x ∩ (A ∪ B) = A) :
    ∃ y ∈ fiber a U s, y ≠ x ∧ dA x y ≤ 2 := by
  obtain ⟨hAU, hBU, hAB, hne, hA2, hB2, hsum⟩ := hc
  rw [mem_fiber] at hx
  set S := A ∪ B
  refine ⟨(x \ S) ∪ B, ?_, ?_, ?_⟩
  · rw [mem_fiber]
    refine ⟨union_subset (sdiff_subset.trans hx.1) hBU, ?_⟩
    have hd : Disjoint (x \ S) B :=
      disjoint_left.2 fun i hi hiB => (mem_sdiff.1 hi).2 (mem_union_right _ hiB)
    rw [syn_union hd, ← hsum, ← hxA, ← syn_split, hx.2]
  · intro heq
    obtain ⟨i, hi⟩ := hne
    rcases mem_union.1 hi with hiA | hiB
    · have hix : i ∈ x := by rw [← hxA] at hiA; exact (mem_inter.1 hiA).1
      rw [← heq] at hix
      rcases mem_union.1 hix with h | h
      · exact (mem_sdiff.1 h).2 hi
      · exact disjoint_left.1 hAB hiA h
    · have hiy : i ∈ (x \ S) ∪ B := mem_union_right _ hiB
      rw [heq] at hiy
      have : i ∈ x ∩ S := mem_inter.2 ⟨hiy, hi⟩
      rw [hxA] at this
      exact disjoint_left.1 hAB this hiB
  · have h1 : x \ ((x \ S) ∪ B) = A := by
      ext i; constructor
      · intro h
        rcases mem_sdiff.1 h with ⟨hix, hiy⟩
        have hiS : i ∈ S := by
          by_contra hS; exact hiy (mem_union_left _ (mem_sdiff.2 ⟨hix, hS⟩))
        rw [← hxA]; exact mem_inter.2 ⟨hix, hiS⟩
      · intro hiA
        have hix : i ∈ x ∩ S := by rw [hxA]; exact hiA
        refine mem_sdiff.2 ⟨(mem_inter.1 hix).1, ?_⟩
        intro h; rcases mem_union.1 h with h | h
        · exact (mem_sdiff.1 h).2 (mem_inter.1 hix).2
        · exact disjoint_left.1 hAB hiA h
    have h2 : ((x \ S) ∪ B) \ x = B := by
      ext i; constructor
      · intro h
        rcases mem_sdiff.1 h with ⟨hiy, hix⟩
        rcases mem_union.1 hiy with h' | h'
        · exact absurd (mem_sdiff.1 h').1 hix
        · exact h'
      · intro hiB
        refine mem_sdiff.2 ⟨mem_union_right _ hiB, fun hix => ?_⟩
        have : i ∈ x ∩ S := mem_inter.2 ⟨hix, mem_union_right _ hiB⟩
        rw [hxA] at this
        exact disjoint_left.1 hAB this hiB
    unfold dA; rw [h1, h2]; exact max_le hA2 hB2

/-- **Lemma 1(1).** A class is valid iff no word of it matches either side of a collision on
the collision's support. -/
theorem lemma1_valid_iff (a : ι → G) (U : Finset ι) (s : G) :
    IsTwoAEC (fiber a U s) ↔ ∀ A B, IsCollision a U A B → ∀ x ∈ fiber a U s,
      x ∩ (A ∪ B) ≠ A ∧ x ∩ (A ∪ B) ≠ B := by
  constructor
  · intro hV A B hc x hx
    constructor
    · intro hxA
      obtain ⟨y, hy, hyx, hd⟩ := collision_partner hc hx hxA
      have := hV x hx y hy (Ne.symm hyx); omega
    · intro hxB
      obtain ⟨y, hy, hyx, hd⟩ := collision_partner hc.symm hx (by rwa [union_comm])
      have := hV x hx y hy (Ne.symm hyx); omega
  · intro h x hx y hy hxy
    by_contra hlt
    push Not at hlt
    have hx' := mem_fiber.1 hx; have hy' := mem_fiber.1 hy
    have hc : IsCollision a U (x \ y) (y \ x) := by
      refine ⟨sdiff_subset.trans hx'.1, sdiff_subset.trans hy'.1, disjoint_sdiff_sdiff, ?_,
        ?_, ?_, ?_⟩
      · by_contra hemp
        rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
          sdiff_eq_empty_iff_subset] at hemp
        exact hxy (Subset.antisymm hemp.1 hemp.2)
      · have := le_max_left (x \ y).card (y \ x).card; unfold dA at hlt; omega
      · have := le_max_right (x \ y).card (y \ x).card; unfold dA at hlt; omega
      · have e1 := syn_split a x y; have e2 := syn_split a y x
        rw [inter_comm] at e2
        rw [hx'.2] at e1; rw [hy'.2] at e2
        have : syn a (x \ y) + syn a (x ∩ y) = syn a (y \ x) + syn a (x ∩ y) := by
          rw [← e1, ← e2]
        exact add_right_cancel this
    have hxI : x ∩ ((x \ y) ∪ (y \ x)) = x \ y := by
      ext i; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    exact (h _ _ hc x hx).1 hxI

/-- No collision iff admissible (half of **Lemma 1(2)**). -/
theorem admissible_iff_no_collision (a : ι → G) (U : Finset ι) :
    Admissible a U ↔ ∀ A B, ¬ IsCollision a U A B := by
  constructor
  · intro hadm A B ⟨hAU, hBU, hAB, hne, hA2, hB2, hsum⟩
    have hAB' : A = B := hadm A hAU B hBU hA2 hB2 hsum
    subst hAB'
    rw [disjoint_self_iff_empty] at hAB
    subst hAB; simp at hne
  · intro h A hAU B hBU hA2 hB2 hsum
    by_contra hne
    apply h (A \ B) (B \ A)
    refine ⟨sdiff_subset.trans hAU, sdiff_subset.trans hBU, disjoint_sdiff_sdiff, ?_,
      (card_le_card sdiff_subset).trans hA2, (card_le_card sdiff_subset).trans hB2, ?_⟩
    · by_contra hemp
      rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
        sdiff_eq_empty_iff_subset] at hemp
      exact hne (Subset.antisymm hemp.1 hemp.2)
    · have e1 := syn_split a A B; have e2 := syn_split a B A
      rw [inter_comm] at e2
      have : syn a (A \ B) + syn a (A ∩ B) = syn a (B \ A) + syn a (A ∩ B) := by
        rw [← e1, ← e2, hsum]
      exact add_right_cancel this

/-- **Lemma 1(2).** Every class is valid iff the tuple is admissible iff there is no
disjoint short-sum collision. -/
theorem lemma1_all_valid_iff (a : ι → G) (U : Finset ι) :
    ((∀ s, IsTwoAEC (fiber a U s)) ↔ Admissible a U) ∧
      (Admissible a U ↔ ∀ A B, ¬ IsCollision a U A B) := by
  refine ⟨⟨fun hV => ?_, fun hadm s => ?_⟩, admissible_iff_no_collision a U⟩
  · rw [admissible_iff_no_collision]
    intro A B hc
    have hA : A ∈ fiber a U (syn a A) := mem_fiber.2 ⟨hc.1, rfl⟩
    have hAI : A ∩ (A ∪ B) = A := inter_eq_left.2 subset_union_left
    exact ((lemma1_valid_iff a U _).1 (hV _) A B hc A hA).1 hAI
  · rw [lemma1_valid_iff]
    intro A B hc
    exact absurd hc ((admissible_iff_no_collision a U).1 hadm A B)

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
