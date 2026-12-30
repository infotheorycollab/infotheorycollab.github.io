import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecTable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

def distinct (d : Data) :=
  ∀ i < count d, ∀ j < count d, (∀ k < sources d.1, same d i j k) → j = i

def sparse (d : Data) :=
  ∀ i < count d, ∀ u < vertices d.1, ∀ v < vertices d.1,
    ¬(u < v ∧ edge d.1 u v) → out d i u v = 0

def localRule (d : Data) :=
  ∀ i < count d, ∀ j < count d, ∀ u < vertices d.1, atVertex d i j u →
    ∀ v < vertices d.1, out d j u v = out d i u v

def passes (d : Data) (p q : ℕ) :=
  ∀ v < vertices d.1, ∀ k < sources d.1, demand d.1 v k →
    better (count d) (p*block d) q (fun i j => same d i j k) (fun i j => atVertex d i j v)

theorem prim_distinct : PrimrecPred distinct := by
  unfold distinct
  apply allLt prim_count
  apply allLt (prim_count.comp Primrec.fst)
  apply implies _ (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
  apply allLt (prim_sources.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact ps (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem prim_sparse : PrimrecPred sparse := by
  unfold sparse
  apply allLt prim_count
  apply allLt (prim_vertices.comp (Primrec.fst.comp Primrec.fst))
  apply allLt (prim_vertices.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have h : Primrec (fun z : ((Data × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact implies ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).and
    (prim_edge.comp ((Primrec.fst.comp h).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))).not
    (Primrec.eq.comp (po h (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0))

theorem prim_localRule : PrimrecPred localRule := by
  unfold localRule
  apply allLt prim_count
  apply allLt (prim_count.comp Primrec.fst)
  apply allLt (prim_vertices.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have h : Primrec (fun z : ((Data × ℕ) × ℕ) × ℕ => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have i : Primrec (fun z : ((Data × ℕ) × ℕ) × ℕ => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have j : Primrec (fun z : ((Data × ℕ) × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  apply implies (pv h i j Primrec.snd)
  apply allLt (prim_vertices.comp (Primrec.fst.comp h))
  exact Primrec.eq.comp
    (po (h.comp Primrec.fst) (j.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (po (h.comp Primrec.fst) (i.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem prim_passes {d : α → Data} {p q : α → ℕ}
    (hd : Primrec d) (hp : Primrec p) (hq : Primrec q) :
    PrimrecPred fun z => passes (d z) (p z) (q z) := by
  unfold passes
  apply allLt (prim_vertices.comp (Primrec.fst.comp hd))
  apply allLt (prim_sources.comp (Primrec.fst.comp (hd.comp Primrec.fst)))
  have h : Primrec (fun z : (α × ℕ) × ℕ => d z.1.1) := hd.comp (Primrec.fst.comp Primrec.fst)
  apply implies (prim_demand.comp ((Primrec.fst.comp h).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  apply prim_better (prim_count.comp h)
    (Primrec.nat_mul.comp (hp.comp (Primrec.fst.comp Primrec.fst)) (prim_block.comp h))
    (hq.comp (Primrec.fst.comp Primrec.fst))
  · exact ps (h.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
      Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact pv (h.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    Primrec.snd (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))

open Lean in
run_cmd do
  for n in #[``distinct, ``sparse, ``localRule, ``passes, ``prim_distinct, ``prim_sparse, ``prim_localRule, ``prim_passes] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
