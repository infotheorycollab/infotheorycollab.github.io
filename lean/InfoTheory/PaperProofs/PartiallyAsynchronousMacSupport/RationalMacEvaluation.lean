import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalInformation

/-! Rational evaluation of the three information quantities in a MAC profile. -/

open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
variable [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]

/-- Evaluate the profile objective from the rational channel and two input mass tables. -/
def rationalMacFApprox (n : ℕ) (S : SubsetId) (p : X₁ → ℚ) (q : X₂ → ℚ)
    (w : (X₁ × X₂) → Y → ℚ) : ℚ :=
  let j : (X₁ × X₂) × Y → ℚ := fun t => p t.1.1 * q t.1.2 * w t.1 t.2
  match S with
  | .s1 => rationalCondMutualInfoApprox n (rationalMarginal j fun t => (t.1.1, t.2, t.1.2))
  | .s2 => rationalCondMutualInfoApprox n (rationalMarginal j fun t => (t.1.2, t.2, t.1.1))
  | .s12 => rationalMutualInfoApprox n j

theorem rationalMacFApprox_error (W : MACChannel X₁ X₂ Y) (P : ProbDist X₁) (Q : ProbDist X₂)
    {p : X₁ → ℚ} {q : X₂ → ℚ} {w : (X₁ × X₂) → Y → ℚ}
    (hp : ∀ x, (p x : ℝ) = P.pmf x) (hq : ∀ x, (q x : ℝ) = Q.pmf x)
    (hw : ∀ x y, (w x y : ℝ) = W.trans x y) (S : SubsetId) {n : ℕ} (hn : 0 < n) :
    |(rationalMacFApprox n S p q w : ℝ) - macF_S W S P Q| ≤ 4 * (1 / (n : ℝ)) := by
  let j : (X₁ × X₂) × Y → ℚ := fun t => p t.1.1 * q t.1.2 * w t.1 t.2
  let J := W.joint (P.prod Q)
  have hj (t : (X₁ × X₂) × Y) : (j t : ℝ) = J.pmf t := by
    simp [j, J, Rat.cast_mul, ProbDist.prod, DMC.joint, hp, hq, hw]
  cases S with
  | s1 =>
    simpa only [rationalMacFApprox, macF_S, j, J] using
      rationalCondMutualInfoApprox_error (J.map fun t => (t.1.1, t.2, t.1.2))
        (rationalMarginal_cast J hj _) hn
  | s2 =>
    simpa only [rationalMacFApprox, macF_S, j, J] using
      rationalCondMutualInfoApprox_error (J.map fun t => (t.1.2, t.2, t.1.1))
        (rationalMarginal_cast J hj _) hn
  | s12 =>
    have herr := rationalMutualInfoApprox_error J hj hn
    have hprec : 0 ≤ (1 : ℝ) / n := by positivity
    simpa only [rationalMacFApprox, macF_S, j, J] using herr.trans (by linarith :
      3 * (1 / (n : ℝ)) ≤ 4 * (1 / (n : ℝ)))

run_cmd do
  let axioms ← Lean.collectAxioms ``rationalMacFApprox_error
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "rationalMacFApprox_error depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
