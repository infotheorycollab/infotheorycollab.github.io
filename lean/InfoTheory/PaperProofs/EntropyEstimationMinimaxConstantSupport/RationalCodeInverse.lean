import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Inversion of signed natural rational codes, including zero. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def inverseRationalCode (n : ℕ) : ℕ :=
  let (s,r) := Nat.unpair n
  let (a,b) := Nat.unpair r
  if a=0 then Nat.pair 0 (Nat.pair 0 0)
  else Nat.pair s (Nat.pair (b+1) (a-1))

theorem inverseRationalCode_primrec : Primrec inverseRationalCode := by
  let S : ℕ → ℕ := fun n => (Nat.unpair n).1
  let R : ℕ → ℕ := fun n => (Nat.unpair n).2
  let A : ℕ → ℕ := fun n => (Nat.unpair (R n)).1
  let B : ℕ → ℕ := fun n => (Nat.unpair (R n)).2
  have hs : Primrec S := Primrec.fst.comp Primrec.unpair
  have hr : Primrec R := Primrec.snd.comp Primrec.unpair
  have ha : Primrec A := Primrec.fst.comp (Primrec.unpair.comp hr)
  have hb : Primrec B := Primrec.snd.comp (Primrec.unpair.comp hr)
  have hzero : PrimrecPred (fun n => A n=0) := Primrec.eq.comp ha (Primrec.const 0)
  have hcode : Primrec (fun n => Nat.pair (S n) (Nat.pair (B n+1) (A n-1))) :=
    Primrec₂.natPair.comp hs (Primrec₂.natPair.comp
      (Primrec.nat_add.comp hb (Primrec.const 1))
      (Primrec.nat_sub.comp ha (Primrec.const 1)))
  have result := Primrec.ite hzero (Primrec.const (Nat.pair 0 (Nat.pair 0 0))) hcode
  apply result.of_eq
  intro n
  rcases e1 : Nat.unpair n with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  simp [inverseRationalCode, S, R, A, B, e1, e2]

theorem decode_inverseRationalCode (n : ℕ) :
    decodeBudgetRational (inverseRationalCode n) = (decodeBudgetRational n)⁻¹ := by
  rcases e1 : Nat.unpair n with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  by_cases ha : a = 0
  · simp [inverseRationalCode, decodeBudgetRational, e1, e2, ha]
  · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
    simp only [inverseRationalCode, decodeBudgetRational, e1, e2, if_neg ha,
      Nat.unpair_pair, Nat.cast_sub ha1, Nat.cast_one]
    split <;> simp_all [div_eq_mul_inv, mul_comm]

run_cmd do
  for declaration in #[``inverseRationalCode_primrec, ``decode_inverseRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
