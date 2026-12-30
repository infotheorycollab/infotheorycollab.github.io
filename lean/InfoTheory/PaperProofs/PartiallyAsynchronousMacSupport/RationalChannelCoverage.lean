import Lean.Util.CollectAxioms
import InfoTheory.Problems.PartiallyAsynchronousMac
import Mathlib.Data.Rat.BigOperators

/-! Exact normalization of integer weights for any rational MAC table. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {k₁ k₂ kY : ℕ}

/-- A positive common denominator for the transition probabilities in one row. -/
def rationalTransitionDenominator (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (x : Fin k₁ × Fin k₂) : ℕ :=
  ∏ y : Fin kY, (p x y).den

/-- Clear denominators row by row. For nonnegative entries the numerators are natural numbers. -/
def rationalTransitionWeights (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY) : ℕ :=
  (p (x₁, x₂) y).num.toNat * (rationalTransitionDenominator p (x₁, x₂) / (p (x₁, x₂) y).den)

private theorem cast_rationalTransitionWeights (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY) (h : 0 ≤ p (x₁, x₂) y) :
    (rationalTransitionWeights p x₁ x₂ y : ℝ) =
      (p (x₁, x₂) y : ℝ) * rationalTransitionDenominator p (x₁, x₂) := by
  let q := p (x₁, x₂) y
  let D := rationalTransitionDenominator p (x₁, x₂)
  have hdvd : q.den ∣ D :=
    Finset.dvd_prod_of_mem (fun z : Fin kY => (p (x₁, x₂) z).den) (Finset.mem_univ y)
  have hD : (q.den : ℝ) * ((D / q.den : ℕ) : ℝ) = D := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hnum : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  change ((q.num.toNat * (D / q.den) : ℕ) : ℝ) = (q : ℝ) * D
  rw [Nat.cast_mul, hnum, Rat.cast_def, ← hD]
  field_simp [hn]

theorem rationalTransitionWeights_sum
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (hp : ∀ x y, (p x y : ℝ) = W.trans x y) (x₁ : Fin k₁) (x₂ : Fin k₂) :
    ∑ y, rationalTransitionWeights p x₁ x₂ y = rationalTransitionDenominator p (x₁, x₂) := by
  have h (y : Fin kY) : 0 ≤ p (x₁, x₂) y := by exact_mod_cast (hp (x₁, x₂) y ▸ W.nonneg (x₁, x₂) y)
  have hentry (y : Fin kY) : (rationalTransitionWeights p x₁ x₂ y : ℝ) =
      W.trans (x₁, x₂) y * rationalTransitionDenominator p (x₁, x₂) :=
    hp (x₁, x₂) y ▸ cast_rationalTransitionWeights p x₁ x₂ y (h y)
  have hs : (∑ y, (rationalTransitionWeights p x₁ x₂ y : ℝ)) =
      (rationalTransitionDenominator p (x₁, x₂) : ℝ) := by
    simp only [hentry]
    rw [← Finset.sum_mul, W.sum_one, one_mul]
  exact_mod_cast hs

theorem rationalTransitionWeights_pos
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (hp : ∀ x y, (p x y : ℝ) = W.trans x y) (x₁ : Fin k₁) (x₂ : Fin k₂) :
    0 < ∑ y, rationalTransitionWeights p x₁ x₂ y := by
  rw [rationalTransitionWeights_sum W p hp]
  exact Finset.prod_pos (fun _ _ => Rat.den_pos _)

/-- The normalized integer representative has exactly the original rational transitions. -/
theorem macOfWeights_rationalTransitionWeights_eq
    (W : MACChannel (Fin k₁) (Fin k₂) (Fin kY)) (p : (Fin k₁ × Fin k₂) → Fin kY → ℚ)
    (hp : ∀ x y, (p x y : ℝ) = W.trans x y) :
    macOfWeights (rationalTransitionWeights p) (rationalTransitionWeights_pos W p hp) = W := by
  let V := macOfWeights (rationalTransitionWeights p) (rationalTransitionWeights_pos W p hp)
  have htrans : V.trans = W.trans := by
    funext x y
    have h0 : 0 ≤ p x y := by exact_mod_cast (hp x y ▸ W.nonneg x y)
    have hpos : 0 < rationalTransitionDenominator p x := Finset.prod_pos (fun _ _ => Rat.den_pos _)
    have hn : (rationalTransitionDenominator p x : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    change (rationalTransitionWeights p x.1 x.2 y : ℝ) /
      (∑ z, (rationalTransitionWeights p x.1 x.2 z : ℝ)) = W.trans x y
    rw [cast_rationalTransitionWeights p x.1 x.2 y h0, ← Nat.cast_sum,
      rationalTransitionWeights_sum W p hp, mul_div_cancel_right₀ _ hn, hp]
  change V = W
  have hExt (W₁ W₂ : MACChannel (Fin k₁) (Fin k₂) (Fin kY))
      (h : W₁.trans = W₂.trans) : W₁ = W₂ := by
    cases W₁
    cases W₂
    cases h
    rfl
  exact hExt V W htrans

open Lean Elab Command in
run_cmd do
  for decl in #[``rationalTransitionWeights_sum, ``rationalTransitionWeights_pos,
      ``macOfWeights_rationalTransitionWeights_eq] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
