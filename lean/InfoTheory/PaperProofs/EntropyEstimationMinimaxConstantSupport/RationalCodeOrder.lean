import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableBudgetName
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! Exact order comparison for signed natural rational codes. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalCodeLE (p : ℕ × ℕ) : Prop :=
  let (s,r) := Nat.unpair p.1
  let (a,b) := Nat.unpair r
  let (t,u) := Nat.unpair p.2
  let (c,d) := Nat.unpair u
  let x := a*(d+1)
  let y := c*(b+1)
  if s%2=0 then
    if t%2=0 then x≤y else x=0 ∧ y=0
  else if t%2=0 then True else y≤x

instance : DecidablePred rationalCodeLE := fun p => by
  unfold rationalCodeLE
  infer_instance

set_option maxHeartbeats 1000000 in
theorem rationalCodeLE_primrec : PrimrecPred rationalCodeLE := by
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
  have hx0 : PrimrecPred (fun p => X p = 0) := Primrec.eq.comp hx (Primrec.const 0)
  have hy0 : PrimrecPred (fun p => Y p = 0) := Primrec.eq.comp hy (Primrec.const 0)
  have result := ((heS.and heT).and hxy).or
    (((heS.and heT.not).and (hx0.and hy0)).or
      ((heS.not.and heT).or ((heS.not.and heT.not).and hyx)))
  apply result.of_eq
  intro p
  simp only [rationalCodeLE, S, R, A, B, T, U, C, D, X, Y]
  split <;> split <;> simp_all

theorem rationalCodeLE_correct (p : ℕ × ℕ) :
    rationalCodeLE p ↔ decodeBudgetRational p.1 ≤ decodeBudgetRational p.2 := by
  rcases e1 : Nat.unpair p.1 with ⟨s,r⟩
  rcases e2 : Nat.unpair r with ⟨a,b⟩
  rcases e3 : Nat.unpair p.2 with ⟨t,u⟩
  rcases e4 : Nat.unpair u with ⟨c,d⟩
  have hb : (0 : ℚ) < (b : ℚ)+1 := by positivity
  have hd : (0 : ℚ) < (d : ℚ)+1 := by positivity
  simp only [rationalCodeLE, decodeBudgetRational, e1, e2, e3, e4]
  split <;> split <;> (try simp_all)
  case isTrue.isTrue =>
    rw [div_le_div_iff₀ hb hd]
    exact_mod_cast Iff.rfl
  case isTrue.isFalse =>
    constructor
    · rintro ⟨rfl, rfl⟩
      norm_num
    · intro h
      have ha : 0 ≤ (a : ℚ)/((b : ℚ)+1) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb)
      have hc : 0 ≤ (c : ℚ)/((d : ℚ)+1) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hd)
      have hza : (a : ℚ)/((b : ℚ)+1) = 0 := by linarith
      have hzc : (c : ℚ)/((d : ℚ)+1) = 0 := by linarith
      have ha0 : (a : ℚ) = 0 := (div_eq_zero_iff.mp hza).resolve_right (ne_of_gt hb)
      have hc0 : (c : ℚ) = 0 := (div_eq_zero_iff.mp hzc).resolve_right (ne_of_gt hd)
      exact ⟨by exact_mod_cast ha0, by exact_mod_cast hc0⟩
  case isFalse.isTrue =>
    have ha : 0 ≤ (a : ℚ)/((b : ℚ)+1) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hb)
    have hc : 0 ≤ (c : ℚ)/((d : ℚ)+1) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hd)
    linarith
  case isFalse.isFalse =>
    rw [div_le_div_iff₀ hd hb]
    exact_mod_cast Iff.rfl

run_cmd do
  for declaration in #[``rationalCodeLE, ``rationalCodeLE_primrec, ``rationalCodeLE_correct] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
