import Lean.Util.CollectAxioms
import Mathlib.Data.Rat.BigOperators
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs

/-! Exact rational mass functions for the short-block experiment in Theorem 1. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
variable {m d : ℕ}

/-- Normalize each row of integer transition weights with exact rational arithmetic. -/
def rationalMacOfWeights {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (x : Fin k₁ × Fin k₂) (y : Fin kY) : ℚ :=
  (v x.1 x.2 y : ℚ) / ∑ z, (v x.1 x.2 z : ℚ)

theorem rationalMacOfWeights_cast {k₁ k₂ kY : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (x : Fin k₁ × Fin k₂) (y : Fin kY) :
    (rationalMacOfWeights v x y : ℝ) = (macOfWeights v hv).trans x y := by
  simp only [rationalMacOfWeights, macOfWeights, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]

abbrev ShortWordTriple (m : ℕ) (X : Type) :=
  (Fin m → X) × (Fin m → X) × (Fin m → X)

/-- The mass of six independent codewords and their output in the short delay window. -/
def rationalShortFullJoint
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (u₁ : ShortWordTriple m X₁) (u₂ : ShortWordTriple m X₂) (z : Fin (m + d) → Y) : ℚ :=
  (p₁ u₁.1 * (p₁ u₁.2.1 * p₁ u₁.2.2)) * (p₂ u₂.1 * (p₂ u₂.2.1 * p₂ u₂.2.2)) *
    ∏ j, w (shortShiftedSym hd u₁.1 u₁.2.1 u₁.2.2 e₁.val (Nat.le_of_lt_succ e₁.isLt) j,
            shortShiftedSym hd u₂.1 u₂.2.1 u₂.2.2 e₂.val (Nat.le_of_lt_succ e₂.isLt) j) (z j)

theorem rationalShortFullJoint_cast
    (W : MACChannel X₁ X₂ Y) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    (hp₁ : ∀ x, (p₁ x : ℝ) = P₁.pmf x) (hp₂ : ∀ x, (p₂ x : ℝ) = P₂.pmf x)
    (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (u₁ : ShortWordTriple m X₁) (u₂ : ShortWordTriple m X₂) (z : Fin (m + d) → Y) :
    (rationalShortFullJoint w p₁ p₂ hd e₁ e₂ u₁ u₂ z : ℝ) =
      (shortBlockFullJoint W hd P₁ P₂ e₁.val e₂.val
        (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)).pmf (u₁, u₂, z) := by
  simp only [rationalShortFullJoint, Rat.cast_mul, Rat.cast_prod, hp₁, hp₂, hw] <;> rfl

/-- Marginalize all four neighboring words by a finite rational sum. -/
def rationalShortJoint
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (s : (Fin m → X₁) × (Fin m → X₂) × (Fin (m + d) → Y)) : ℚ :=
  ∑ t : ShortWordTriple m X₁ × ShortWordTriple m X₂ × (Fin (m + d) → Y),
    if (t.1.2.1, t.2.1.2.1, t.2.2) = s then
      rationalShortFullJoint w p₁ p₂ hd e₁ e₂ t.1 t.2.1 t.2.2 else 0

theorem rationalShortJoint_cast
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (w : X₁ × X₂ → Y → ℚ) (p₁ : (Fin m → X₁) → ℚ) (p₂ : (Fin m → X₂) → ℚ)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y)
    (hp₁ : ∀ x, (p₁ x : ℝ) = P₁.pmf x) (hp₂ : ∀ x, (p₂ x : ℝ) = P₂.pmf x)
    (hd : d < m) (e₁ e₂ : Fin (d + 1))
    (s : (Fin m → X₁) × (Fin m → X₂) × (Fin (m + d) → Y)) :
    (rationalShortJoint w p₁ p₂ hd e₁ e₂ s : ℝ) =
      (shortBlockJoint W hd P₁ P₂ e₁.val e₂.val
        (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)).pmf s := by
  classical
  unfold rationalShortJoint shortBlockJoint ProbDist.map
  simp only [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : (t.1.2.1, t.2.1.2.1, t.2.2) = s
  · simp only [h, if_true]
    exact rationalShortFullJoint_cast W P₁ P₂ w p₁ p₂ hw hp₁ hp₂ hd e₁ e₂ t.1 t.2.1 t.2.2
  · simp [h]

open Lean Elab Command in
run_cmd do
  for decl in #[``rationalMacOfWeights_cast, ``rationalShortFullJoint_cast,
      ``rationalShortJoint_cast] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
