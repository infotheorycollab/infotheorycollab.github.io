import Mathlib.Computability.RE
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! A computable two-sided search from effective certificates. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- If rational bracket certificates are decidable, computably enumerable and
arbitrarily accurate, the least-certificate dovetailing search computes encoded
lower and upper bounds. The hypotheses deliberately leave certification and
density to the specific candidate families. -/
theorem computable_brackets_of_certificates
    (P : ℕ → ℕ → Prop) [DecidableRel P]
    (hP : ComputablePred (fun z : ℕ × ℕ => P z.1 z.2))
    (hex : ∀ k, ∃ n, P k n)
    (lowerCode upperCode : ℕ → ℕ) (hlow : Computable lowerCode) (hup : Computable upperCode)
    (decode : ℕ → ℚ) (C : ℝ)
    (hsound : ∀ k n, P k n →
      ((decode (lowerCode n) : ℚ) : ℝ) ≤ C ∧ C ≤ ((decode (upperCode n) : ℚ) : ℝ) ∧
      ((decode (upperCode n) - decode (lowerCode n) : ℚ) : ℝ) < 1/((k : ℝ)+1)) :
    ∃ lo hi : ℕ → ℕ, Computable lo ∧ Computable hi ∧ ∀ k,
      ((decode (lo k) : ℚ) : ℝ) ≤ C ∧ C ≤ ((decode (hi k) : ℚ) : ℝ) ∧
      ((decode (hi k) - decode (lo k) : ℚ) : ℝ) < 1/((k : ℝ)+1) := by
  let pick : ℕ → ℕ := fun k => Nat.find (hex k)
  have hpick : Computable pick := Computable.find hP hex
  refine ⟨lowerCode ∘ pick, upperCode ∘ pick, hlow.comp hpick, hup.comp hpick, ?_⟩
  intro k
  exact hsound k (pick k) (Nat.find_spec (hex k))

run_cmd do
  for declaration in #[``computable_brackets_of_certificates] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
