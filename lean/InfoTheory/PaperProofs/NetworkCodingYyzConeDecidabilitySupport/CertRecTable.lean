import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecCount
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Block length and alphabet minus one, then the message and edge tables.
Lookup outside a table returns zero. All symbols are reduced modulo their
respective alphabet sizes. The number of rows is forced by the graph. -/
abbrev Table := ℕ × ℕ × List (List ℕ) × List (List (List ℕ))
abbrev Data := Graph × Table
def block (d : Data) := d.2.1 + 1
def alphabet (d : Data) := d.2.2.1 + 1
def count (d : Data) := alphabet d ^ sources d.1
def msg (d : Data) (i k : ℕ) := (d.2.2.2.1.getD i []).getD k 0 % alphabet d
def out (d : Data) (i u v : ℕ) :=
  ((d.2.2.2.2.getD i []).getD u []).getD v 0 % 2^block d

theorem prim_block : Primrec block := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
theorem prim_alphabet : Primrec alphabet :=
  Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
theorem prim_count : Primrec count := power.comp prim_alphabet (prim_sources.comp Primrec.fst)

section
variable {d : α → Data} {i j u v k : α → ℕ}

lemma pm (hd : Primrec d) (hi : Primrec i) (hk : Primrec k) :
    Primrec (fun x => msg (d x) (i x) (k x)) := by
  have a := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hd)))
  exact Primrec.nat_mod.comp ((Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp a hi) hk) (prim_alphabet.comp hd)

lemma po (hd : Primrec d) (hi : Primrec i) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun x => out (d x) (i x) (u x) (v x)) := by
  have a := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hd)))
  exact Primrec.nat_mod.comp ((Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp ((Primrec.list_getD []).comp a hi) hu) hv)
    (power.comp (Primrec.const 2) (prim_block.comp hd))

def same (d : Data) (i j k : ℕ) := msg d j k = msg d i k
def atVertex (d : Data) (i j v : ℕ) :=
  (∀ w < vertices d.1, out d j w v = out d i w v) ∧
    ∀ k < sources d.1, source d.1 k = v → same d i j k

lemma ps (hd : Primrec d) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    PrimrecPred fun x => same (d x) (i x) (j x) (k x) :=
  Primrec.eq.comp (pm hd hj hk) (pm hd hi hk)

lemma pv (hd : Primrec d) (hi : Primrec i) (hj : Primrec j) (hv : Primrec v) :
    PrimrecPred fun x => atVertex (d x) (i x) (j x) (v x) := by
  unfold atVertex
  apply PrimrecPred.and
  · apply allLt (prim_vertices.comp (Primrec.fst.comp hd))
    exact Primrec.eq.comp
      (po (hd.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst))
      (po (hd.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst))
  apply allLt (prim_sources.comp (Primrec.fst.comp hd))
  exact implies (Primrec.eq.comp
    (prim_source.comp (Primrec.fst.comp (hd.comp Primrec.fst)) Primrec.snd) (hv.comp Primrec.fst))
    (ps (hd.comp Primrec.fst) (hi.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd)
end

open Lean in
run_cmd do
  for n in #[``Table, ``Data, ``block, ``alphabet, ``count, ``msg, ``out, ``prim_block, ``prim_alphabet, ``prim_count, ``pm, ``po, ``same, ``atVertex, ``ps, ``pv] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
