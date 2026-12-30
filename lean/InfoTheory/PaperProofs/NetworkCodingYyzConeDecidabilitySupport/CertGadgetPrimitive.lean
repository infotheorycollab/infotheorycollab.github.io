import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetGraph
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso
open scoped Classical
variable {X Y A B : Type}

variable [Primcodable X] [Primcodable Y] [Primcodable A] [Primcodable B]

lemma prim_plus {x : X → List A} {y : X → List B} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => Enum.plus (x z) (y z)) :=
  Primrec.list_append.comp
    (Primrec.list_map hx (Primrec.sumInl.comp Primrec.snd).to₂)
    (Primrec.list_map hy (Primrec.sumInr.comp Primrec.snd).to₂)

lemma prim_cross {x : X → List A} {y : X → A → List B} (hx : Primrec x) (hy : Primrec₂ y) :
    Primrec (fun z => Enum.cross (x z) (y z)) :=
  Primrec.list_flatMap hx (Primrec.list_map (show Primrec _ from hy)
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

lemma prim_filter {x : X → List A} {p : X → A → Prop} (hx : Primrec x)
    (hp : PrimrecPred (fun z : X × A => p z.1 z.2)) [∀ x, DecidablePred (p x)] :
    Primrec (fun z => (x z).filter (fun a => decide (p z a))) := by
  have h : PrimrecRel (fun a z => p z a) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact h.listFilter.comp hx Primrec.id

lemma prim_cases {x : X → A ⊕ B} {f : X → A → Y} {g : X → B → Y}
    (hx : Primrec x) (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec (fun z => Sum.elim (f z) (g z) (x z)) :=
  (Primrec.sumCasesOn hx hf hg).of_eq fun z => by cases x z <;> rfl

variable [DecidableEq A] [DecidableEq B]

lemma prim_dedup : Primrec (List.dedup : List A → List A) := by
  have h : Primrec₂ (fun (_ : List A) (z : A × List A) =>
      if z.1 ∈ z.2 then z.2 else z.1 :: z.2) :=
    (Primrec.ite (member.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) h).of_eq fun l => ?_
  simp only [id_eq]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons,List.dedup_cons',ih]

lemma prim_levels {x : X → List A} {d : X → A → ℕ} (hx : Primrec x) (hd : Primrec₂ d) :
    Primrec (fun z => levels (x z) (d z)) := by
  exact prim_dedup.comp (Primrec.list_flatMap (Primrec.const (List.range 16))
    (prim_filter (p := fun (z : X × ℕ) a => d z.1 a = z.2) (hx.comp Primrec.fst)
      ((Primrec.eq.comp (hd.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))).to₂)

abbrev PRPair (r : X → A → B → Prop) :=
  PrimrecPred (fun z : (X × A) × B => r z.1.1 z.1.2 z.2)

lemma prim_relation {x : X → List A} {y : X → List B} {r : X → A → B → Prop}
    (hx : Primrec x) (hy : Primrec y) (hr : PRPair r) :
    Primrec (fun z => relation (x z) (y z) (r z)) := by
  have h : Primrec (fun z : X × A => (y z.1).filter (fun b => decide (r z.1 z.2 b))) :=
    prim_filter (p := fun z b => r z.1 z.2 b) (hy.comp Primrec.fst) hr
  exact Primrec.list_flatMap hx (Primrec.list_map h
    ((Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.fst)
      (hx.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.list_idxOf.comp Primrec.snd (hy.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂

lemma prim_render {x : X → List A} {y : X → List B} {s : X → B → A}
    {r : X → A → A → Prop} {t : X → A → B → Prop}
    (hx : Primrec x) (hy : Primrec y) (hs : Primrec₂ s) (hr : PRPair r) (ht : PRPair t) :
    Primrec (fun z => render (x z) (y z) (s z) (r z) (t z)) :=
  (Primrec.nat_sub.comp (Primrec.list_length.comp hx) (Primrec.const 1)).pair
    ((Primrec.list_map hy (Primrec.list_idxOf.comp hs (hx.comp Primrec.fst)).to₂).pair
      ((prim_relation hx hx hr).pair (prim_relation hx hy ht)))

open Lean in
run_cmd do
  for n in #[``prim_plus, ``prim_cross, ``prim_filter, ``prim_cases, ``prim_dedup, ``prim_levels, ``PRPair, ``prim_relation, ``prim_render] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
