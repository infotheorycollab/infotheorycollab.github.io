import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalExponential

/-! Rational choices of the two distribution grid denominators. The
same denominator controls the marginal and both conditional averages. -/

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def simplexPrecision (N m k : ℕ) (B τ : ℚ) : ℕ :=
  ⌈(4*(N:ℚ)*(m+k)+2*k*B)/τ⌉₊ + 1

theorem simplexPrecision_bound (N m k : ℕ) {B τ : ℚ} (hB : 0 ≤ B) (ht : 0 < τ) :
    let D : ℝ := simplexPrecision N m k B τ
    2*N*(2*m/D + 2*k/D) ≤ τ ∧ 2*N*(2*m/D) + 2*k/D * (B:ℝ) ≤ τ := by
  intro D
  have hd : 0 < D := by unfold D simplexPrecision; positivity
  have h : (4*(N:ℚ)*(m+k)+2*k*B)/τ ≤ (simplexPrecision N m k B τ : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have he : 4*(N:ℝ)*(m+k)+2*k*(B:ℝ) ≤ D*τ := by
    unfold D
    exact_mod_cast (div_le_iff₀ ht).mp h
  have h₁ : 0 ≤ 2*(k:ℝ)*B := by positivity
  have h₂ : 0 ≤ 4*(N:ℝ)*k := by positivity
  constructor <;> field_simp <;> nlinarith only [he,h₁,h₂]

open Lean in
run_cmd do
  for decl in [``simplexPrecision,``simplexPrecision_bound] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
