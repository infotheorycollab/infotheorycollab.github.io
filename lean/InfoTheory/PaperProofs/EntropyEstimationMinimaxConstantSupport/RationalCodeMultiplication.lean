import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Multiplication on redundant signed rational codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def mulRationalCode (p : ℕ × ℕ) : ℕ :=
  let (s,r) := Nat.unpair p.1
  let (a,b) := Nat.unpair r
  let (t,u) := Nat.unpair p.2
  let (c,d) := Nat.unpair u
  Nat.pair (s+t) (Nat.pair (a*c) ((b+1)*(d+1)-1))

theorem mulRationalCode_primrec : Primrec mulRationalCode := by
  let S : ℕ × ℕ → ℕ := fun p => (Nat.unpair p.1).1
  let R : ℕ × ℕ → ℕ := fun p => (Nat.unpair p.1).2
  let A : ℕ × ℕ → ℕ := fun p => (Nat.unpair (R p)).1
  let B : ℕ × ℕ → ℕ := fun p => (Nat.unpair (R p)).2
  let T : ℕ × ℕ → ℕ := fun p => (Nat.unpair p.2).1
  let U : ℕ × ℕ → ℕ := fun p => (Nat.unpair p.2).2
  let C : ℕ × ℕ → ℕ := fun p => (Nat.unpair (U p)).1
  let D : ℕ × ℕ → ℕ := fun p => (Nat.unpair (U p)).2
  have hs : Primrec S := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hr : Primrec R := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have ha : Primrec A := Primrec.fst.comp (Primrec.unpair.comp hr)
  have hb : Primrec B := Primrec.snd.comp (Primrec.unpair.comp hr)
  have ht : Primrec T := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hu : Primrec U := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hc : Primrec C := Primrec.fst.comp (Primrec.unpair.comp hu)
  have hd : Primrec D := Primrec.snd.comp (Primrec.unpair.comp hu)
  have result := Primrec₂.natPair.comp (Primrec.nat_add.comp hs ht)
    (Primrec₂.natPair.comp (Primrec.nat_mul.comp ha hc)
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp
        (Primrec.nat_add.comp hb (Primrec.const 1))
        (Primrec.nat_add.comp hd (Primrec.const 1))) (Primrec.const 1)))
  apply result.of_eq
  intro p
  rcases e1 : Nat.unpair p.1 with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  rcases e3 : Nat.unpair p.2 with ⟨t,u⟩
  rcases e4 : Nat.unpair u with ⟨c,d⟩
  simp [mulRationalCode, S, R, A, B, T, U, C, D, e1, e2, e3, e4]

theorem decode_mulRationalCode (p : ℕ × ℕ) :
    decodeBudgetRational (mulRationalCode p) =
      decodeBudgetRational p.1 * decodeBudgetRational p.2 := by
  rcases e1 : Nat.unpair p.1 with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  rcases e3 : Nat.unpair p.2 with ⟨t,u⟩
  rcases e4 : Nat.unpair u with ⟨c,d⟩
  have hden : 1 ≤ (b+1)*(d+1) := by nlinarith
  simp only [mulRationalCode, decodeBudgetRational, e1, e2, e3, e4,
    Nat.unpair_pair, Nat.cast_sub hden, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  split <;> split <;> split <;> simp_all <;> (try omega)
  all_goals simp [div_eq_mul_inv, mul_inv_rev]; ring

run_cmd do
  for declaration in #[``mulRationalCode, ``mulRationalCode_primrec, ``decode_mulRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
