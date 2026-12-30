import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset

/-!
# Proposition 1(1)-(2) and `A_a(6,3) = 4`
-/

open Finset

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-! ### Admissible labels need `1 + n + C(n,2)` group elements -/

theorem card_short_subsets_ge {ι : Type*} [DecidableEq ι] (U : Finset ι) :
    1 + U.card + U.card.choose 2 ≤ (U.powerset.filter (fun x => x.card ≤ 2)).card := by
  have h01 : Disjoint (U.powersetCard 0) (U.powersetCard 1) := by
    rw [disjoint_left]; intro x h0 h1
    rw [mem_powersetCard] at h0 h1; omega
  have h012 : Disjoint (U.powersetCard 0 ∪ U.powersetCard 1) (U.powersetCard 2) := by
    rw [disjoint_left]; intro x h h2
    rw [mem_union, mem_powersetCard, mem_powersetCard] at h
    rw [mem_powersetCard] at h2; omega
  have hsub : U.powersetCard 0 ∪ U.powersetCard 1 ∪ U.powersetCard 2 ⊆
      U.powerset.filter (fun x => x.card ≤ 2) := by
    intro x hx
    simp only [mem_union, mem_powersetCard] at hx
    simp only [mem_filter, mem_powerset]
    rcases hx with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint h012, card_union_of_disjoint h01, card_powersetCard,
    card_powersetCard, card_powersetCard, Nat.choose_zero_right, Nat.choose_one_right] at this
  exact this

/-- Admissibility forces `|G| ≥ 1 + n + C(n,2)`. -/
theorem Admissible.card_ge {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G]
    [DecidableEq G] {a : ι → G} {U : Finset ι} (hadm : Admissible a U) :
    1 + U.card + U.card.choose 2 ≤ Fintype.card G := by
  refine (card_short_subsets_ge U).trans ?_
  rw [← card_univ]
  refine card_le_card_of_injOn (syn a) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro x hx y hy h
  simp only [coe_filter, mem_powerset, Set.mem_setOf_eq] at hx hy
  exact hadm x hx.1 y hy.1 hx.2 hy.2 h

/-! ### `A_a(6,3) ≤ 4` by a clique cover with four parts -/

/-- Part index: weight `≥ 4`, weight `≤ 2`, weight 3 through `0`, weight 3 avoiding `0`. -/
def part6 (x : Finset (Fin 6)) : Fin 4 :=
  if 4 ≤ x.card then 0 else if x.card ≤ 2 then 1 else if (0 : Fin 6) ∈ x then 2 else 3

theorem card_sdiff_le_of_inter {α : Type*} [DecidableEq α] (x y : Finset α) :
    (x \ y).card + (x ∩ y).card = x.card := card_sdiff_add_card_inter x y

theorem part6_close (x y : Finset (Fin 6)) (h : part6 x = part6 y) : dA x y ≤ 2 := by
  have hx6 : x.card ≤ 6 := by simpa using card_le_univ x
  have hy6 : y.card ≤ 6 := by simpa using card_le_univ y
  have hu6 : (x ∪ y).card ≤ 6 := by simpa using card_le_univ (x ∪ y)
  have hui := card_union_add_card_inter x y
  have e1 := card_sdiff_add_card_inter x y
  have e2 := card_sdiff_add_card_inter y x
  rw [inter_comm] at e2
  have key : (4 ≤ x.card ∧ 4 ≤ y.card) ∨ (x.card ≤ 2 ∧ y.card ≤ 2) ∨
      (x.card = 3 ∧ y.card = 3 ∧ (0 : Fin 6) ∈ x ∧ (0 : Fin 6) ∈ y) ∨
      (x.card = 3 ∧ y.card = 3 ∧ (0 : Fin 6) ∉ x ∧ (0 : Fin 6) ∉ y) := by
    unfold part6 at h
    by_cases a1 : 4 ≤ x.card <;> by_cases a2 : x.card ≤ 2 <;> by_cases a3 : (0 : Fin 6) ∈ x <;>
    by_cases b1 : 4 ≤ y.card <;> by_cases b2 : y.card ≤ 2 <;> by_cases b3 : (0 : Fin 6) ∈ y <;>
    simp [a1, a2, a3, b1, b2, b3] at h <;>
    first
      | (left; omega)
      | (right; left; omega)
      | (right; right; left; exact ⟨by omega, by omega, a3, b3⟩)
      | (right; right; right; exact ⟨by omega, by omega, a3, b3⟩)
  unfold dA
  rw [max_le_iff]
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · omega
  · omega
  · have : 1 ≤ (x ∩ y).card := card_pos.2 ⟨0, mem_inter.2 ⟨k3, k4⟩⟩
    omega
  · have hsub : x ∪ y ⊆ univ.erase 0 := by
      intro i hi
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      rintro rfl
      rcases mem_union.1 hi with hi | hi
      · exact k3 hi
      · exact k4 hi
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega

/-- **`A_a(6,3) ≤ 4`.** -/
theorem aa63_le (C : Finset (Finset (Fin 6))) (hC : IsTwoAEC C) : C.card ≤ 4 := by
  have : C.card ≤ (univ : Finset (Fin 4)).card := by
    refine card_le_card_of_injOn part6 (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro x hx y hy h
    by_contra hne
    have := hC x hx y hy hne
    have := part6_close x y h
    omega
  simpa using this

/-! ### Proposition 1(1) -/

/-- The nonadmissible tuple `(1,1,3,3,3,7) ∈ ℤ_9^6`. -/
def a9 : Fin 6 → ZMod 9 := ![1, 1, 3, 3, 3, 7]

/-- The zero class of `a9`, with indices `0,…,5` for coordinates `1,…,6`. -/
theorem a9_fiber_zero :
    fiber a9 univ 0 = {∅, {2, 3, 4}, {0, 1, 5}, univ} := by
  decide +kernel

theorem a9_fiber_valid : IsTwoAEC (fiber a9 univ 0) := by
  rw [a9_fiber_zero]; unfold IsTwoAEC dA; decide +kernel

theorem a9_not_admissible : ¬ Admissible a9 univ := by
  intro h
  have := h {0} (subset_univ _) {1} (subset_univ _) (by decide) (by decide) (by decide)
  exact absurd this (by decide)

/-- **Proposition 1(1).** The class `C_0(1,1,3,3,3,7)` in `ℤ_9` is a valid `2`-AEC class of size
`4 = A_a(6,3)`, the tuple is nonadmissible, and every admissible length-6 tuple needs a group of
order at least `22 > 9` (the exact value `m_6 = 28` is part of the exhaustive computation of
Proposition 1(3)). -/
theorem prop1_part1 :
    fiber a9 univ 0 = {∅, {2, 3, 4}, {0, 1, 5}, univ} ∧ IsTwoAEC (fiber a9 univ 0) ∧
    (fiber a9 univ 0).card = 4 ∧ ¬ Admissible a9 univ ∧
    (∀ C : Finset (Finset (Fin 6)), IsTwoAEC C → C.card ≤ 4) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (a : Fin 6 → G),
      Admissible a univ → 22 ≤ Fintype.card G) := by
  refine ⟨a9_fiber_zero, a9_fiber_valid, by rw [a9_fiber_zero]; decide, a9_not_admissible,
    aa63_le, ?_⟩
  intro G _ _ _ a h
  have := h.card_ge
  have h15 : Nat.choose 6 2 = 15 := by decide
  simp only [card_univ, Fintype.card_fin, h15] at this
  omega

/-! ### Proposition 1(2) -/

/-- The code `{∅, {1,2,3}, {4,5,6}, [7]}` (indices `0,…,6`). -/
def code7 : Finset (Finset (Fin 7)) := {∅, {0, 1, 2}, {3, 4, 5}, univ}

theorem code7_valid : IsTwoAEC code7 := by unfold IsTwoAEC dA code7; decide +kernel

/-- **Proposition 1(2).** `code7` is a `2`-AEC code that lies in no valid syndrome class over any
abelian group. -/
theorem prop1_part2 : IsTwoAEC code7 ∧
    ∀ (G : Type*) [AddCommGroup G] [DecidableEq G] (a : Fin 7 → G) (s : G),
      code7 ⊆ fiber a univ s → ¬ IsTwoAEC (fiber a univ s) := by
  refine ⟨code7_valid, ?_⟩
  intro G _ _ a s hsub hV
  have m : ∀ x ∈ code7, syn a x = s := fun x hx => (mem_fiber.1 (hsub hx)).2
  have h0 := m ∅ (by decide)
  have h1 := m {0, 1, 2} (by decide)
  have h2 := m {3, 4, 5} (by decide)
  have h3 := m univ (by decide)
  rw [syn_empty] at h0
  have hsplit : (univ : Finset (Fin 7)) = ({0, 1, 2} ∪ {3, 4, 5}) ∪ {6} := by decide
  have hd1 : Disjoint ({0, 1, 2} : Finset (Fin 7)) {3, 4, 5} := by decide
  have hd2 : Disjoint (({0, 1, 2} : Finset (Fin 7)) ∪ {3, 4, 5}) {6} := by decide
  rw [hsplit, syn_union hd2, syn_union hd1, h1, h2, ← h0] at h3
  have h7 : syn a {6} = 0 := by simpa using h3
  have hmem : ({6} : Finset (Fin 7)) ∈ fiber a univ s :=
    mem_fiber.2 ⟨subset_univ _, by rw [h7, h0]⟩
  have hemp : (∅ : Finset (Fin 7)) ∈ fiber a univ s := hsub (by decide)
  have := hV _ hemp _ hmem (by decide)
  revert this
  unfold dA; decide

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
