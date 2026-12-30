import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Factorial is primitive recursive for the rational Taylor certificates. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem nat_factorial_primrec : Primrec Nat.factorial := by
  have step : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => (p.1+1)*p.2) :=
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const 1)) (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.nat_rec' Primrec.id (Primrec.const 1) step
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.rec 1 (fun n ih => (n+1)*ih) n = n.factorial at ih
    simpa [Nat.factorial_succ, ih]

run_cmd do
  for declaration in #[``nat_factorial_primrec] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
