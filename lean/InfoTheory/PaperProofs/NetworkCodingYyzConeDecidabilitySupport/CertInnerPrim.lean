import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open CertRec Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
variable {A : Type} [Primcodable A] {g : A → Graph} {t : A → Cutoff.Table}
    {n : A → ℕ}

lemma prim_raw (h : Primrec n) (p : Primrec t) :
    Primrec (fun x => (n x-1,t x)) :=
  (Primrec.nat_sub.comp h (Primrec.const 1)).pair p

lemma prim_atom {P : A → ℕ → Prop} (h : Primrec n) (p : Primrec t) (hs : Pred P) :
    Primrec (fun x => count (n x) (t x) (bitset (n x) (P x))) :=
  Cutoff.laws.algB.comp (prim_raw h p) (prim_address h hs)

lemma prim_balance {b r : A → ℕ} {c : A → ℕ → ℕ}
    (hn : Primrec n) (hb : Primrec b) (hr : Primrec r) (hc : Primrec₂ c) :
    PrimrecPred (fun x => b x * (∏ i ∈ range (n x), c x i) =
      r x * (∏ _ ∈ range (n x), b x)) :=
  Primrec.eq.comp (Primrec.nat_mul.comp hb (Cutoff.prim_range_prod hn hc))
    (Primrec.nat_mul.comp hr (Cutoff.prim_range_prod hn (hb.comp Primrec.fst).to₂))

lemma prim_base (h : Primrec n) (p : Primrec t) :
    Primrec (fun x => base (n x) (t x)) := Cutoff.laws.algA.comp (prim_raw h p)

lemma prim_single (hg : Primrec g) (ht : Primrec t) :
    Primrec₂ (fun x i => count (width (g x)) (t x) (single (g x) i)) :=
  (prim_atom (P:=fun z : A × ℕ => fun j => j = z.2)
    ((prim_width.comp hg).comp Primrec.fst) (ht.comp Primrec.fst)
    (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂


lemma prim_product (hg : Primrec g) (ht : Primrec t) :
    PrimrecPred (fun x => productTest (g x) (t x)) := by
  have hw := prim_width.comp hg
  have hm := prim_sources.comp hg
  exact prim_balance hm (prim_base hw ht)
    (prim_atom (P:=fun x i => i < sources (g x)) hw ht
      (Primrec.nat_lt.comp Primrec.snd (hm.comp Primrec.fst))) (prim_single hg ht)

lemma prim_edge_test (hg : Primrec g) (ht : Primrec t) :
    PrimrecPred (fun x => edgeTest (g x) (t x)) := by
  unfold edgeTest
  apply allLt (prim_vertices.comp hg)
  apply allLt (prim_vertices.comp (hg.comp Primrec.fst))
  let X := (A × ℕ) × ℕ
  have G : Primrec (fun x : X => g x.1.1) := hg.comp (Primrec.fst.comp Primrec.fst)
  have T : Primrec (fun x : X => t x.1.1) := ht.comp (Primrec.fst.comp Primrec.fst)
  have U : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have V : Primrec (fun x : X => x.2) := Primrec.snd
  apply implies (prim_live G U V)
  have E : Pred (fun x : X => sees (g x.1.1) x.1.2) :=
    pr_sees (G.comp Primrec.fst) (U.comp Primrec.fst) Primrec.snd
  have hs := prim_slot G U V
  exact Primrec.eq.comp
    (prim_atom (P:=fun x : X => fun j => j = slot (g x.1.1) x.1.2 x.2 ∨ sees (g x.1.1) x.1.2 j)
      (prim_width.comp G) T ((Primrec.eq.comp Primrec.snd (hs.comp Primrec.fst)).or E))
    (prim_atom (prim_width.comp G) T E)

theorem prim_valid (hg : Primrec g) (ht : Primrec t) :
    PrimrecPred (fun x => valid (g x) (t x)) :=
  (prim_product hg ht).and ((prim_edge_test hg ht).and
    (Primrec.nat_lt.comp (Cutoff.laws.prim_C.comp (prim_raw (prim_width.comp hg) ht))
      (Cutoff.laws.algA.comp (prim_raw (prim_width.comp hg) ht))))
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.prim_raw, ``Samples.prim_atom, ``Samples.prim_base, ``Samples.prim_balance, ``Samples.prim_single, ``Samples.prim_product, ``Samples.prim_edge_test, ``Samples.prim_valid] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
