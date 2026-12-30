import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Addition on the redundant signed numerator and denominator codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def addRationalCode (p : ℕ × ℕ) : ℕ :=
  let (s,r) := Nat.unpair p.1
  let (a,b) := Nat.unpair r
  let (t,u) := Nat.unpair p.2
  let (c,d) := Nat.unpair u
  let x := a*(d+1)
  let y := c*(b+1)
  let den := (b+1)*(d+1)-1
  let (sign,num) := if s%2=0 then
      if t%2=0 then (0,x+y) else if y≤x then (0,x-y) else (1,y-x)
    else if t%2=0 then if x≤y then (0,y-x) else (1,x-y)
    else (1,x+y)
  Nat.pair sign (Nat.pair num den)

set_option maxHeartbeats 1000000 in
theorem addRationalCode_primrec : Primrec addRationalCode := by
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
  let X : ℕ × ℕ → ℕ := fun p => A p * (D p+1)
  let Y : ℕ × ℕ → ℕ := fun p => C p * (B p+1)
  let Q : ℕ × ℕ → ℕ := fun p => (B p+1)*(D p+1)-1
  have hx : Primrec X := Primrec.nat_mul.comp ha (Primrec.nat_add.comp hd (Primrec.const 1))
  have hy : Primrec Y := Primrec.nat_mul.comp hc (Primrec.nat_add.comp hb (Primrec.const 1))
  have hq : Primrec Q := Primrec.nat_sub.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp hb (Primrec.const 1))
      (Primrec.nat_add.comp hd (Primrec.const 1))) (Primrec.const 1)
  have heS : PrimrecPred (fun p => S p % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp hs (Primrec.const 2)) (Primrec.const 0)
  have heT : PrimrecPred (fun p => T p % 2 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp ht (Primrec.const 2)) (Primrec.const 0)
  have hxy : PrimrecPred (fun p => X p ≤ Y p) := Primrec.nat_le.comp hx hy
  have hyx : PrimrecPred (fun p => Y p ≤ X p) := Primrec.nat_le.comp hy hx
  have hp0 : Primrec (fun p => Nat.pair 0 (Nat.pair (X p+Y p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp (Primrec.nat_add.comp hx hy) hq)
  have hp1 : Primrec (fun p => Nat.pair 1 (Nat.pair (X p+Y p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.nat_add.comp hx hy) hq)
  have hpm : Primrec (fun p => Nat.pair 0 (Nat.pair (X p-Y p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp hx hy) hq)
  have hmp : Primrec (fun p => Nat.pair 0 (Nat.pair (Y p-X p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 0)
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp hy hx) hq)
  have hmm : Primrec (fun p => Nat.pair 1 (Nat.pair (X p-Y p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp hx hy) hq)
  have hmn : Primrec (fun p => Nat.pair 1 (Nat.pair (Y p-X p) (Q p))) :=
    Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp hy hx) hq)
  have result := Primrec.ite heS (Primrec.ite heT hp0 (Primrec.ite hyx hpm hmn))
    (Primrec.ite heT (Primrec.ite hxy hmp hmm) hp1)
  apply result.of_eq
  intro p
  simp only [addRationalCode, S, R, A, B, T, U, C, D, X, Y, Q]
  split <;> split <;> (try split) <;> simp_all

theorem decode_addRationalCode (p : ℕ × ℕ) :
    decodeBudgetRational (addRationalCode p) =
      decodeBudgetRational p.1 + decodeBudgetRational p.2 := by
  rcases e1 : Nat.unpair p.1 with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  rcases e3 : Nat.unpair p.2 with ⟨t,u⟩
  rcases e4 : Nat.unpair u with ⟨c,d⟩
  have hden : 1 ≤ (b+1)*(d+1) := by nlinarith
  simp only [addRationalCode, decodeBudgetRational, e1, e2, e3, e4,
    Nat.unpair_pair, Nat.cast_sub hden, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  split <;> split <;> (try split) <;> simp_all
  all_goals try rw [Nat.cast_sub (by omega : a*(d+1) ≤ c*(b+1))]
  all_goals try rw [Nat.cast_sub (by omega : c*(b+1) ≤ a*(d+1))]
  all_goals push_cast; field_simp <;> nlinarith

run_cmd do
  for declaration in #[``addRationalCode, ``addRationalCode_primrec,
      ``decode_addRationalCode] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
