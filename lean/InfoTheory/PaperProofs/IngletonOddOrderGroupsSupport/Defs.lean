import InfoTheory.Problems.IngletonOddOrderGroups
import InfoTheory.Known.Certificates.IngletonOddOrderGroups
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Rat.Defs

/-!
# Shared Definitions for Ingleton Obstructions in Odd-Order and `p`-Groups

This module defines the Ingleton ratio, violators, subgroup-minimal and minimal violators,
2-Engel groups, Frattini subgroups, and `p`-group invariants used across all support modules
of `InfoTheory.PaperProofs.IngletonOddOrderGroups`.
-/

namespace InfoTheory.PaperProofs.IngletonOddOrderGroups

open InfoTheory.Problems.IngletonOddOrderGroups
open InfoTheory.Known.Certificates.IngletonOddOrderGroups
open scoped commutatorElement

/-- Rational Ingleton ratio of four subgroups `G₁, G₂, G₃, G₄ ≤ G`:
    `R(G₁, G₂, G₃, G₄) = (|G₁₂||G₁₃||G₁₄||G₂₃||G₂₄|) / (|G₁||G₂||G₃₄||G₁₂₃||G₁₂₄|)`. -/
noncomputable def ingletonRatio {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : ℚ :=
  ((Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
      Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄) : ℕ) : ℚ) /
  ((Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
      Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) : ℕ) : ℚ)

/-- Numerator of the group Ingleton inequality. -/
noncomputable def ingletonNum {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : ℕ :=
  Nat.card ↥(G₁ ⊓ G₂) * Nat.card ↥(G₁ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₄) *
    Nat.card ↥(G₂ ⊓ G₃) * Nat.card ↥(G₂ ⊓ G₄)

/-- Denominator of the group Ingleton inequality. -/
noncomputable def ingletonDen {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : ℕ :=
  Nat.card ↥G₁ * Nat.card ↥G₂ * Nat.card ↥(G₃ ⊓ G₄) *
    Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) * Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄)

theorem ingletonDen_pos {G : Type*} [Group G] [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    0 < ingletonDen G₁ G₂ G₃ G₄ := by
  unfold ingletonDen
  have h1 : 0 < Nat.card ↥G₁ := Nat.card_pos
  have h2 : 0 < Nat.card ↥G₂ := Nat.card_pos
  have h34 : 0 < Nat.card ↥(G₃ ⊓ G₄) := Nat.card_pos
  have h123 : 0 < Nat.card ↥(G₁ ⊓ G₂ ⊓ G₃) := Nat.card_pos
  have h124 : 0 < Nat.card ↥(G₁ ⊓ G₂ ⊓ G₄) := Nat.card_pos
  positivity

theorem ingletonNum_pos {G : Type*} [Group G] [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    0 < ingletonNum G₁ G₂ G₃ G₄ := by
  unfold ingletonNum
  have h12 : 0 < Nat.card ↥(G₁ ⊓ G₂) := Nat.card_pos
  have h13 : 0 < Nat.card ↥(G₁ ⊓ G₃) := Nat.card_pos
  have h14 : 0 < Nat.card ↥(G₁ ⊓ G₄) := Nat.card_pos
  have h23 : 0 < Nat.card ↥(G₂ ⊓ G₃) := Nat.card_pos
  have h24 : 0 < Nat.card ↥(G₂ ⊓ G₄) := Nat.card_pos
  positivity

theorem ingletonRatio_eq_div {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₃ G₄ =
      (ingletonNum G₁ G₂ G₃ G₄ : ℚ) / (ingletonDen G₁ G₂ G₃ G₄ : ℚ) := rfl

theorem ingletonRatio_le_one_iff {G : Type*} [Group G] [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₃ G₄ ≤ 1 ↔ SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rw [ingletonRatio_eq_div, div_le_one (by exact_mod_cast ingletonDen_pos G₁ G₂ G₃ G₄)]
  exact_mod_cast Iff.rfl

theorem one_lt_ingletonRatio_iff {G : Type*} [Group G] [Finite G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    1 < ingletonRatio G₁ G₂ G₃ G₄ ↔ ¬ SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rw [← not_le, ingletonRatio_le_one_iff]

/-- A quadruple `(G₁, G₂, G₃, G₄)` is an Ingleton offender if `R > 1`. -/
def IsIngletonOffender {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : Prop :=
  ¬ SatisfiesGroupIngleton G₁ G₂ G₃ G₄

/-- A group `G` satisfies the group Ingleton inequality if every quadruple of subgroups does. -/
def GroupSatisfiesIngleton (G : Type*) [Group G] : Prop :=
  ∀ G₁ G₂ G₃ G₄ : Subgroup G, SatisfiesGroupIngleton G₁ G₂ G₃ G₄

/-- A group `G` is an Ingleton violator if it contains an Ingleton offender. -/
def IsIngletonViolator (G : Type*) [Group G] : Prop :=
  ∃ G₁ G₂ G₃ G₄ : Subgroup G, IsIngletonOffender G₁ G₂ G₃ G₄

theorem not_groupSatisfiesIngleton_iff (G : Type*) [Group G] :
    ¬ GroupSatisfiesIngleton G ↔ IsIngletonViolator G := by
  unfold GroupSatisfiesIngleton IsIngletonViolator IsIngletonOffender
  push Not
  rfl

/-- Symmetry `1 ↔ 2` of `ingletonRatio`. -/
theorem ingletonRatio_swap12 {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₂ G₁ G₃ G₄ = ingletonRatio G₁ G₂ G₃ G₄ := by
  unfold ingletonRatio
  congr 1 <;> norm_cast
  · rw [inf_comm G₂ G₁]; ring
  · rw [inf_comm G₂ G₁]; ring

/-- Symmetry `3 ↔ 4` of `ingletonRatio`. -/
theorem ingletonRatio_swap34 {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio G₁ G₂ G₄ G₃ = ingletonRatio G₁ G₂ G₃ G₄ := by
  unfold ingletonRatio
  congr 1 <;> norm_cast
  · ring
  · rw [inf_comm G₄ G₃]; ring

theorem satisfiesGroupIngleton_swap12 {G : Type*} [Group G] [Finite G]
    (G₁ G₂ G₃ G₄ : Subgroup G) :
    SatisfiesGroupIngleton G₂ G₁ G₃ G₄ ↔ SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rw [← ingletonRatio_le_one_iff, ← ingletonRatio_le_one_iff, ingletonRatio_swap12]

theorem satisfiesGroupIngleton_swap34 {G : Type*} [Group G] [Finite G]
    (G₁ G₂ G₃ G₄ : Subgroup G) :
    SatisfiesGroupIngleton G₁ G₂ G₄ G₃ ↔ SatisfiesGroupIngleton G₁ G₂ G₃ G₄ := by
  rw [← ingletonRatio_le_one_iff, ← ingletonRatio_le_one_iff, ingletonRatio_swap34]

/-- `ingletonRatio` is invariant under group isomorphisms. -/
theorem ingletonRatio_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (G₁ G₂ G₃ G₄ : Subgroup G) :
    ingletonRatio (G₁.map e.toMonoidHom) (G₂.map e.toMonoidHom)
      (G₃.map e.toMonoidHom) (G₄.map e.toMonoidHom) =
    ingletonRatio G₁ G₂ G₃ G₄ := by
  have hcard : ∀ K : Subgroup G, Nat.card ↥(K.map e.toMonoidHom) = Nat.card ↥K := fun K =>
    Nat.card_congr (e.subgroupMap K).toEquiv.symm
  have hinf : ∀ A B : Subgroup G,
      (A.map e.toMonoidHom) ⊓ (B.map e.toMonoidHom) = (A ⊓ B).map e.toMonoidHom := fun A B =>
    (Subgroup.map_inf_eq A B e.toMonoidHom e.injective).symm
  unfold ingletonRatio
  simp only [hinf, hcard]

theorem isIngletonViolator_of_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : IsIngletonViolator G ↔ IsIngletonViolator H := by
  constructor
  · rintro ⟨G₁, G₂, G₃, G₄, hoff⟩
    refine ⟨G₁.map e.toMonoidHom, G₂.map e.toMonoidHom, G₃.map e.toMonoidHom, G₄.map e.toMonoidHom, ?_⟩
    unfold IsIngletonOffender at hoff ⊢
    rw [← one_lt_ingletonRatio_iff] at hoff ⊢
    rwa [ingletonRatio_map_equiv]
  · rintro ⟨H₁, H₂, H₃, H₄, hoff⟩
    refine ⟨H₁.map e.symm.toMonoidHom, H₂.map e.symm.toMonoidHom,
      H₃.map e.symm.toMonoidHom, H₄.map e.symm.toMonoidHom, ?_⟩
    unfold IsIngletonOffender at hoff ⊢
    rw [← one_lt_ingletonRatio_iff] at hoff ⊢
    rwa [ingletonRatio_map_equiv]

/-- Subgroup-minimal violator: `G` is a violator and no proper subgroup of `G` is a violator. -/
def IsSubgroupMinimalViolator (G : Type*) [Group G] : Prop :=
  IsIngletonViolator G ∧ ∀ H : Subgroup G, H < ⊤ → ¬ IsIngletonViolator H

/-- Minimal violator: `G` is a violator and neither any proper subgroup nor any proper quotient
    `G ⧸ N` (`N ≠ ⊥`) is a violator. -/
def IsMinimalViolator (G : Type*) [Group G] : Prop :=
  IsSubgroupMinimalViolator G ∧ ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ¬ IsIngletonViolator (G ⧸ N)

/-- An offender `(G₁, G₂, G₃, G₄)` minimizes `|G₁| + |G₂| + |G₃| + |G₄|` among all offenders in `G`. -/
def IsMinCardSumOffender {G : Type*} [Group G] (G₁ G₂ G₃ G₄ : Subgroup G) : Prop :=
  IsIngletonOffender G₁ G₂ G₃ G₄ ∧
  ∀ H₁ H₂ H₃ H₄ : Subgroup G, IsIngletonOffender H₁ H₂ H₃ H₄ →
    Nat.card ↥G₁ + Nat.card ↥G₂ + Nat.card ↥G₃ + Nat.card ↥G₄ ≤
      Nat.card ↥H₁ + Nat.card ↥H₂ + Nat.card ↥H₃ + Nat.card ↥H₄

/-- Every finite violator contains an offender minimizing `∑ |Gᵢ|`. -/
theorem exists_minCardSumOffender {G : Type*} [Group G] [Finite G] (hG : IsIngletonViolator G) :
    ∃ G₁ G₂ G₃ G₄ : Subgroup G, IsMinCardSumOffender G₁ G₂ G₃ G₄ := by
  classical
  let S : Set ℕ := {n | ∃ H₁ H₂ H₃ H₄ : Subgroup G, IsIngletonOffender H₁ H₂ H₃ H₄ ∧
    n = Nat.card ↥H₁ + Nat.card ↥H₂ + Nat.card ↥H₃ + Nat.card ↥H₄}
  have hne : S.Nonempty := by
    rcases hG with ⟨G₁, G₂, G₃, G₄, hoff⟩
    exact ⟨_, G₁, G₂, G₃, G₄, hoff, rfl⟩
  let m := Nat.find hne
  have hm : m ∈ S := Nat.find_spec hne
  rcases hm with ⟨G₁, G₂, G₃, G₄, hoff, hsum⟩
  refine ⟨G₁, G₂, G₃, G₄, hoff, fun H₁ H₂ H₃ H₄ hH => ?_⟩
  rw [← hsum]
  exact Nat.find_min' hne ⟨H₁, H₂, H₃, H₄, hH, rfl⟩

/-- `G` is a 2-Engel group: `[[x, y], y] = 1` for all `x, y ∈ G`, where `[x, y] = x⁻¹ y⁻¹ x y`. -/
def IsTwoEngel (G : Type*) [Group G] : Prop :=
  ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1

/-- The Frattini subgroup `Φ(G)`: intersection of all maximal subgroups of `G`. -/
def frattini (G : Type*) [Group G] : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M}

/-- The `p`-th power subgroup `H^p = ⟨h^p : h ∈ H⟩`. -/
def powSubgroup {G : Type*} [Group G] (H : Subgroup G) (p : ℕ) : Subgroup G :=
  Subgroup.closure {x : G | ∃ h ∈ H, x = h ^ p}

/-- The subgroup `N(G) = γ₃(G) (G')^p` of a group `G`.
    Note: Mathlib's `(⊤ : Subgroup G).lowerCentralSeries 0 = ⊤`, `... 1 = G' = γ₂(G)`,
    `... 2 = γ₃(G)`, and in general `(⊤ : Subgroup G).lowerCentralSeries k = γ_{k+1}(G)`. -/
def commCoverKernel (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries 2 ⊔ powSubgroup (commutator G) p

/-- The commutator width invariant `w(G) = log_p |G' : N(G)|`. -/
noncomputable def commWidth (G : Type*) [Group G] (p : ℕ) : ℕ :=
  Nat.log p ((commCoverKernel G p).relIndex (commutator G))

/-- The generator rank `d(G) = log_p |G : Φ(G)|`. -/
noncomputable def genRank (G : Type*) [Group G] (p : ℕ) : ℕ :=
  Nat.log p (frattini G).index

end InfoTheory.PaperProofs.IngletonOddOrderGroups
