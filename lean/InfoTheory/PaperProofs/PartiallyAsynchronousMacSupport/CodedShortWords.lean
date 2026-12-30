import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List

/-! Natural-number indexing for MAC words and dyadic count vectors. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- The symbol at position `j` of a word represented in base `base`. -/
def codedWordDigit (base word j : ℕ) : ℕ := word / base ^ j % base

theorem codedWordDigit_primrec {A : Type*} [Primcodable A]
    {base word j : A → ℕ} (hb : Primrec base) (hw : Primrec word) (hj : Primrec j) :
    Primrec (fun a => codedWordDigit (base a) (word a) (j a)) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp hw ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hb hj)) hb

theorem codedWordDigit_eq {base m : ℕ} (u : Fin (base ^ m)) (j : Fin m) :
    codedWordDigit base u.val j.val = (finFunctionFinEquiv.symm u j).val := rfl

/-- The delayed symbol in three consecutive words, expressed using their natural indices. -/
def codedShiftedDigit (base m e j prev curr next : ℕ) : ℕ :=
  if j < e then codedWordDigit base prev (m - e + j)
  else if j < e + m then codedWordDigit base curr (j - e)
  else codedWordDigit base next (j - e - m)

theorem codedShiftedDigit_primrec {A : Type*} [Primcodable A]
    {base m e j prev curr next : A → ℕ}
    (hb : Primrec base) (hm : Primrec m) (he : Primrec e) (hj : Primrec j)
    (hp : Primrec prev) (hc : Primrec curr) (hn : Primrec next) :
    Primrec (fun a => codedShiftedDigit (base a) (m a) (e a) (j a) (prev a) (curr a) (next a)) :=
  Primrec.ite (Primrec.nat_lt.comp hj he)
    (codedWordDigit_primrec hb hp (Primrec.nat_add.comp (Primrec.nat_sub.comp hm he) hj))
    (Primrec.ite (Primrec.nat_lt.comp hj (Primrec.nat_add.comp he hm))
      (codedWordDigit_primrec hb hc (Primrec.nat_sub.comp hj he))
      (codedWordDigit_primrec hb hn (Primrec.nat_sub.comp (Primrec.nat_sub.comp hj he) hm)))

theorem codedShiftedDigit_eq {base m d : ℕ} (hd : d < m) {e : ℕ} (he : e ≤ d)
    (prev curr next : Fin (base ^ m)) (j : Fin (m + d)) :
    codedShiftedDigit base m e j.val prev.val curr.val next.val =
      (shortShiftedSym hd (finFunctionFinEquiv.symm prev) (finFunctionFinEquiv.symm curr)
        (finFunctionFinEquiv.symm next) e he j).val := by
  unfold codedShiftedDigit shortShiftedSym
  split_ifs <;> rfl

/-- Check a count vector encoded in base `denominator + 1`. -/
def codedCountsValid (size denominator code : ℕ) : Prop :=
  code < (denominator + 1) ^ size ∧
    ((List.range size).map (codedWordDigit (denominator + 1) code)).sum = denominator

instance (size denominator code : ℕ) : Decidable (codedCountsValid size denominator code) := by
  unfold codedCountsValid
  infer_instance

theorem codedCountsValid_primrec {A : Type*} [Primcodable A]
    {size denominator code : A → ℕ} (hs : Primrec size) (hden : Primrec denominator) (hc : Primrec code) :
    PrimrecPred (fun x => codedCountsValid (size x) (denominator x) (code x)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hbase : Primrec (fun x => denominator x + 1) := Primrec.succ.comp hden
  have hsum : Primrec (fun x =>
      ((List.range (size x)).map (codedWordDigit (denominator x + 1) (code x))).sum) :=
    Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hs)
      (codedWordDigit_primrec (hbase.comp Primrec.fst) (hc.comp Primrec.fst) Primrec.snd).to₂)
  exact (Primrec.nat_lt.comp hc (pow.comp hbase hs)).and (Primrec.eq.comp hsum hden)

theorem codedCountsValid_iff {size denominator : ℕ} (code : Fin ((denominator + 1) ^ size)) :
    codedCountsValid size denominator code.val ↔
      ∑ i : Fin size, (finFunctionFinEquiv.symm code i).val = denominator := by
  have hm : (List.range size).map (codedWordDigit (denominator + 1) code.val) =
      List.ofFn (fun i : Fin size => (finFunctionFinEquiv.symm code i).val) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [codedWordDigit]
  rw [codedCountsValid, hm, List.sum_ofFn, and_iff_right code.isLt]

/-- The specialization to dyadic counts used by the multi-letter enumeration. -/
abbrev codedDyadicCountsValid (size N code : ℕ) : Prop :=
  codedCountsValid size (2 ^ N) code

theorem codedDyadicCountsValid_primrec {A : Type*} [Primcodable A]
    {size N code : A → ℕ} (hs : Primrec size) (hN : Primrec N) (hc : Primrec code) :
    PrimrecPred (fun x => codedDyadicCountsValid (size x) (N x) (code x)) :=
  codedCountsValid_primrec hs ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) hN) hc

theorem codedDyadicCountsValid_iff {size N : ℕ} (code : Fin ((2 ^ N + 1) ^ size)) :
    codedDyadicCountsValid size N code.val ↔
      ∑ i : Fin size, (finFunctionFinEquiv.symm code i).val = 2 ^ N :=
  codedCountsValid_iff code

open Lean Elab Command in
run_cmd do
  for decl in #[``codedWordDigit_primrec, ``codedWordDigit_eq, ``codedShiftedDigit_primrec,
      ``codedShiftedDigit_eq, ``codedCountsValid_primrec, ``codedCountsValid_iff,
      ``codedDyadicCountsValid_primrec, ``codedDyadicCountsValid_iff] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
