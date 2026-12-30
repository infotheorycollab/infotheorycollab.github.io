import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.LawEntropy
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid

/-! Finite tables encoding rational joint laws. All rows are equiprobable,
so repetitions encode the numerator counts with one common denominator. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open InfoTheory.Problems.LinearInformationInequalityDecidability Finset

abbrev Raw := ℕ × ℕ × ℕ × List ℕ
abbrev ar (p : Raw) := p.1 + 1
abbrev den (p : Raw) := p.2.1 + 1
abbrev alphabet (p : Raw) := p.2.2.1 + 1

def lookup (p : Raw) (i j : ℕ) := p.2.2.2.getD (i * ar p + j) 0 % alphabet p

def rows (p : Raw) (i : Fin (den p)) (j : Fin (ar p)) : Fin (alphabet p) :=
  ⟨lookup p i j, Nat.mod_lt _ (Nat.succ_pos _)⟩

def projection (p : Raw) (S : Finset (Fin (ar p))) (i : Fin (den p)) (j : S) :=
  rows p i j.val

def agree (p : Raw) (m i l : ℕ) :=
  (List.range (ar p)).all fun j => !(m.testBit j) || lookup p i j == lookup p l j

theorem agree_iff (p : Raw) (m : ℕ) (i l : Fin (den p)) :
    agree p m i l = true ↔ projection p (maskSubset (ar p) m) i =
      projection p (maskSubset (ar p) m) l := by
  simp only [agree,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true,
    beq_iff_eq,funext_iff]
  constructor
  · intro h j
    have hj := (mem_filter.mp j.property).2
    exact Fin.ext ((h _ j.val.isLt).resolve_left (by simp [hj]))
  · intro h j hj
    cases he : m.testBit j with
    | false => exact Or.inl rfl
    | true =>
      let k : maskSubset (ar p) m := ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      exact Or.inr (congrArg Fin.val (h k))

def multiplicity (p : Raw) (m i : ℕ) :=
  ∑ l ∈ range (den p), if agree p m l i then 1 else 0

def lawCount (p : Raw) (m : ℕ) := ∏ i ∈ range (den p), multiplicity p m i

theorem lawCount_eq (p : Raw) (m : ℕ) :
    lawCount p m = massProduct (projection p (maskSubset (ar p) m)) := by
  classical
  rw [lawCount,← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  rw [multiplicity,← Fin.sum_univ_eq_sum_range]
  simp [mult,agree_iff,Finset.sum_boole]
  apply congrArg Finset.card
  ext j
  simp

variable {α : Type} [Primcodable α]

theorem prim_range_sum {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => ∑ i ∈ range (n x), f x i := by
  have hg : Primrec₂ fun (x : α) (p : ℕ × ℕ) => p.2 + f x p.1 :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine ((Primrec.nat_rec (Primrec.const 0) hg).comp Primrec.id hn).of_eq fun x => ?_
  induction n x with
  | zero => simp
  | succ k ih => rw [sum_range_succ,← ih]; rfl

theorem prim_range_prod {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => ∏ i ∈ range (n x), f x i := by
  have hg : Primrec₂ fun (x : α) (p : ℕ × ℕ) => p.2 * f x p.1 :=
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine ((Primrec.nat_rec (Primrec.const 1) hg).comp Primrec.id hn).of_eq fun x => ?_
  induction n x with
  | zero => simp
  | succ k ih => rw [prod_range_succ,← ih]; rfl


theorem prim_ar : Primrec ar := Primrec.succ.comp Primrec.fst
theorem prim_den : Primrec den := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
theorem prim_alphabet : Primrec alphabet :=
  Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

theorem prim_lookup {p : α → Raw} {i j : α → ℕ} (hp : Primrec p)
    (hi : Primrec i) (hj : Primrec j) : Primrec fun x => lookup (p x) (i x) (j x) :=
  Primrec.nat_mod.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp hp))) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hi (prim_ar.comp hp)) hj)) (prim_alphabet.comp hp)

theorem prim_bit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (prim_pow2.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq fun _ _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

theorem prim_agree {p : α → Raw} {m i l : α → ℕ} (hp : Primrec p)
    (hm : Primrec m) (hi : Primrec i) (hl : Primrec l) :
    Primrec fun x => agree (p x) (m x) (i x) (l x) :=
  Primrec.list_all (Primrec.list_range.comp (prim_ar.comp hp))
    (Primrec.or.comp (Primrec.not.comp (prim_bit.comp (hm.comp Primrec.fst) Primrec.snd))
      (Primrec.beq.comp (prim_lookup (hp.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
        (prim_lookup (hp.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd))).to₂

theorem prim_lawCount : Primrec₂ lawCount := by
  let X := ((Raw × ℕ) × ℕ) × ℕ
  have ha : Primrec (fun x : X => agree x.1.1.1 x.1.1.2 x.2 x.1.2) :=
    prim_agree (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact (prim_range_prod (prim_den.comp Primrec.fst)
    (prim_range_sum (prim_den.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.ite (Primrec.eq.comp ha (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0)).to₂).to₂).to₂

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.agree_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.lawCount_eq,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_range_sum,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_range_prod,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_lookup,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_agree,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_lawCount] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
