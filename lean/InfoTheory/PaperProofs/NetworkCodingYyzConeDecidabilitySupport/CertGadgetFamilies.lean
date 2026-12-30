import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPromise
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GadgetIC
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso Gadget
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Finset
open scoped Classical
variable {X Y A B : Type}

abbrev Tag := ℕ × ℕ × ℕ
abbrev PairKey := ℕ × ℕ
def subs (n : ℕ) := (List.range (2^n)).filter (fun a => decide (a ≠ 0))
def small (n : ℕ) := (subs n).filter (fun a => decide (a ≠ top n))
def pairs (n : ℕ) := (Enum.cross (subs n) (fun _ => List.range n)).filter
    (fun z => decide (z.1.testBit z.2 ≠ true))

lemma prim_subs : Primrec subs :=
  (Primrec.listFilter (p := fun a : ℕ => a ≠ 0)
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).not).comp (Primrec.list_range.comp p2)

lemma prim_small : Primrec small :=
  prim_filter (p := fun n a => a ≠ top n) prim_subs
    (Primrec.eq.comp Primrec.snd (prim_top.comp Primrec.fst)).not

lemma prim_pairs : Primrec pairs := by
  have h : Primrec (fun n => Enum.cross (subs n) (fun _ => List.range n)) :=
    prim_cross prim_subs (Primrec.list_range.comp Primrec.fst).to₂
  exact (Primrec.listFilter (p := fun z : PairKey => z.1.testBit z.2 ≠ true)
    (Primrec.eq.comp (bit.comp Primrec.fst Primrec.snd) (Primrec.const true)).not).comp h

variable {n : ℕ} [NeZero n]

def partKey (A : Part n) := bits A.val
def pairKey (p : Pair n) : PairKey := (partKey p.val.1,p.val.2.val)

lemma enum_parts (n : ℕ) : Enum (@partKey n) (subs n) := by
  have hb : Enum (@bits n) (List.range (2^n)) := by
    refine ⟨bits_inj n,fun a => ?_⟩
    rw [List.mem_range]
    exact ⟨fun ha => ⟨_,bits_mask ha⟩,by rintro ⟨x,rfl⟩; exact bits_lt x⟩
  apply hb.cut (fun a => a ≠ 0)
  intro A
  rw [← bits_empty n,(bits_inj n).ne_iff]
  exact Finset.nonempty_iff_ne_empty.symm

lemma enum_small (n : ℕ) : Enum (fun A : Proper n => partKey A.val) (small n) := by
  apply (enum_parts n).cut (fun a => a ≠ top n)
  intro A
  rw [partKey,← bits_top n,(bits_inj n).ne_iff]

lemma enum_pairs (n : ℕ) : Enum (@pairKey n) (pairs n) := by
  apply ((enum_parts n).prod (Enum.range n)).cut (fun z => z.1.testBit z.2 ≠ true)
  intro p
  exact not_congr (mem_bits p.1.val p.2)

lemma part_inj : Function.Injective (@partKey n) := (enum_parts n).inj
lemma pair_inj : Function.Injective (@pairKey n) := (enum_pairs n).inj

def sourceTag (a : ℕ) : Tag := (0,a,0)
def letter (i : ℕ) : Tag := (1,2^i,i)
def partTag (t a : ℕ) : Tag := (t,a,0)
def mark (t : ℕ) (p : PairKey) : Tag := (t,p)

def signal : Sig n → Tag
  | .v i => letter i
  | .e A => partTag 2 (partKey A.val)
  | .w p => mark 3 (pairKey p)
  | .prime p => mark 4 (pairKey p)
  | .helper p => mark 5 (pairKey p)
def label : Label n → Tag := Sum.elim (fun A => sourceTag (partKey A)) signal
def sink : Sink n → Tag
  | .all => (6,0,0)
  | .one A => partTag 7 (partKey A.val)
  | .upper p => mark 8 (pairKey p)
  | .lower p => mark 9 (pairKey p)
def port : Sig n ⊕ Sink n → Tag := Sum.elim signal sink

open Lean in
run_cmd do
  for n in #[``Tag, ``PairKey, ``subs, ``small, ``pairs, ``prim_subs, ``prim_small, ``prim_pairs, ``partKey, ``pairKey, ``enum_parts, ``enum_small, ``enum_pairs, ``part_inj, ``pair_inj, ``sourceTag, ``letter, ``partTag, ``mark, ``signal, ``label, ``sink, ``port] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
