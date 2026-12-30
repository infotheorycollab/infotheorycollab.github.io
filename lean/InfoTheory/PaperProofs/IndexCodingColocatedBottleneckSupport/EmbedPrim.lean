import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Schedule
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.GapSearch
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimNeed
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimitive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open Gadget CertGadget CertGadget.Enum
namespace Embed

abbrev WTag := CertGadget.Tag ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)

def stepCount (n a : ℕ) : ℕ := (Lifted.demandTags n a).length - 1

def stageTags (n : ℕ) : List (ℕ × ℕ) :=
  cross (subs n).dedup (fun a => List.range (stepCount n a))

def wireList (n : ℕ) : List WTag :=
  plus (labels n).dedup (plus (stageTags n) (stageTags n))

def wireWidth (v : RationalEntropyCode) : WTag → ℕ :=
  Sum.elim (CertGadget.width v)
    (Sum.elim (fun p => CertGadget.width v (sourceTag p.1))
      (fun p => CertGadget.width v (sourceTag p.1)))

def atoms (v : RationalEntropyCode) : List (WTag × ℕ) :=
  cross (wireList v.1.arity) (fun t => List.range (wireWidth v t))

def isSourceTag : WTag → Bool :=
  Sum.elim (fun l => decide (l.1 = 0)) (Sum.elim (fun _ => true) (fun _ => false))

def sourceCount (v : RationalEntropyCode) : ℕ :=
  ((atoms v).filter (fun p => isSourceTag p.1)).length

def carryTags (n a j : ℕ) : List WTag :=
  if j = 0 then
    (needs n ((Lifted.demandTags n a).getD 0 (0, 0, 0))).map Sum.inl
  else
    [.inr (.inr (a, j - 1)), .inr (.inl (a, j - 1))]

def seeTags (n : ℕ) : WTag → List WTag :=
  Sum.elim
    (fun l => if l.1 = 0 then carryTags n l.2.1 (stepCount n l.2.1)
              else (needs n l).map Sum.inl)
    (Sum.elim
      (fun p => .inr (.inr p) :: (needs n ((Lifted.demandTags n p.1).getD (p.2 + 1) (0, 0, 0))).map Sum.inl)
      (fun p => .inr (.inl p) :: carryTags n p.1 p.2))

def embed (v : RationalEntropyCode) : UpperCut.Pair :=
  let A := atoms v
  let E := relation A A (fun x y => y.1 ∈ seeTags v.1.arity x.1)
  ((A.length - 1, E), A.length - sourceCount v)

lemma prim_demandTags : Primrec₂ Lifted.demandTags := by
  unfold Lifted.demandTags
  exact (prim_filter (p := fun (z : ℕ × ℕ) s => targetKey z.1 s = z.2)
    (prim_dedup.comp (prim_sinks.comp Primrec.fst))
    (Primrec.eq.comp (prim_target.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst))).to₂

lemma prim_stepCount : Primrec₂ stepCount :=
  (Primrec.nat_sub.comp (Primrec.list_length.comp prim_demandTags) (Primrec.const 1)).to₂

lemma prim_stageTags : Primrec stageTags :=
  prim_cross (prim_dedup.comp prim_subs)
    (Primrec.list_range.comp prim_stepCount).to₂

lemma prim_wireList : Primrec wireList :=
  prim_plus (prim_dedup.comp prim_labels) (prim_plus prim_stageTags prim_stageTags)

lemma prim_wireWidth : Primrec₂ wireWidth := by
  have h1 : Primrec₂ (fun (z : RationalEntropyCode × WTag) (l : CertGadget.Tag) => CertGadget.width z.1 l) :=
    (prim_width.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have h2 : Primrec₂ (fun (z : RationalEntropyCode × WTag) (s : (ℕ × ℕ) ⊕ (ℕ × ℕ)) =>
      Sum.elim (fun p : ℕ × ℕ => CertGadget.width z.1 (sourceTag p.1))
        (fun p : ℕ × ℕ => CertGadget.width z.1 (sourceTag p.1)) s) := by
    have ha : Primrec₂ (fun (z : (RationalEntropyCode × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) =>
        CertGadget.width z.1.1 (sourceTag p.1)) :=
      (prim_width.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (prim_sourceTag.comp (Primrec.fst.comp Primrec.snd))).to₂
    exact (prim_cases (Primrec.snd : Primrec (fun z : (RationalEntropyCode × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) => z.2))
      ha ha).to₂
  exact (prim_cases (Primrec.snd : Primrec (fun z : RationalEntropyCode × WTag => z.2)) h1 h2).to₂

lemma prim_atoms : Primrec atoms :=
  prim_cross (prim_wireList.comp (IneqCode.prim_arity.comp Primrec.fst))
    (Primrec.list_range.comp prim_wireWidth).to₂

lemma prim_isSourceTag : Primrec isSourceTag := by
  unfold isSourceTag
  refine prim_cases (Primrec.id : Primrec (fun x : WTag => x))
    (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).to₂ ?_
  exact (prim_cases (Primrec.snd : Primrec (fun z : WTag × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) => z.2))
    (Primrec.const true).to₂ (Primrec.const false).to₂).to₂

lemma prim_sourceCount : Primrec sourceCount := by
  unfold sourceCount
  have h : PrimrecPred (fun z : RationalEntropyCode × (WTag × ℕ) => isSourceTag z.2.1 = true) :=
    Primrec.eq.comp (prim_isSourceTag.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
  exact (Primrec.list_length.comp (prim_filter (p := fun _ p => isSourceTag p.1 = true) prim_atoms h)).of_eq fun v => by
    simp

lemma prim_listGetD {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Primrec l) (hi : Primrec i) (hd : Primrec d) :
    Primrec (fun a => (l a).getD (i a) (d a)) := by
  have h := Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) hd Primrec.snd.to₂
  exact h.of_eq fun a => by
    cases hget : (l a)[i a]? <;> simp [List.getD, hget]

lemma prim_carryTags : Primrec (fun z : (ℕ × ℕ) × ℕ => carryTags z.1.1 z.1.2 z.2) := by
  unfold carryTags
  have hn : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  have h0 : Primrec (fun z : (ℕ × ℕ) × ℕ =>
      ((needs z.1.1 ((Lifted.demandTags z.1.1 z.1.2).getD 0 (0, 0, 0))).map Sum.inl : List WTag)) :=
    Primrec.list_map
      (prim_needs.comp hn (prim_listGetD (prim_demandTags.comp hn ha)
        (Primrec.const 0) (Primrec.const (0, 0, 0))))
      ((Primrec.sumInl (α := CertGadget.Tag) (β := (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp Primrec.snd).to₂
  have h1 : Primrec (fun z : (ℕ × ℕ) × ℕ =>
      ([.inr (.inr (z.1.2, z.2 - 1)), .inr (.inl (z.1.2, z.2 - 1))] : List WTag)) :=
    Primrec.list_cons.comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp (ha.pair (Primrec.nat_sub.comp hj (Primrec.const 1)))))
      (Primrec.list_cons.comp
        (Primrec.sumInr.comp (Primrec.sumInl.comp (ha.pair (Primrec.nat_sub.comp hj (Primrec.const 1)))))
        (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) h0 h1

lemma prim_seeTags : Primrec₂ seeTags := by
  have h1 : Primrec₂ (fun (z : ℕ × WTag) (l : CertGadget.Tag) =>
      if l.1 = 0 then carryTags z.1 l.2.1 (stepCount z.1 l.2.1)
      else (needs z.1 l).map (Sum.inl : CertGadget.Tag → WTag)) := by
    have hn : Primrec (fun z : (ℕ × WTag) × CertGadget.Tag => z.1.1) := Primrec.fst.comp Primrec.fst
    have hl : Primrec (fun z : (ℕ × WTag) × CertGadget.Tag => z.2) := Primrec.snd
    have ha : Primrec (fun z : (ℕ × WTag) × CertGadget.Tag => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hl)
    exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hl) (Primrec.const 0))
      (prim_carryTags.comp ((hn.pair ha).pair (prim_stepCount.comp hn ha)))
      (Primrec.list_map (prim_needs.comp hn hl)
        ((Primrec.sumInl (α := CertGadget.Tag) (β := (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp Primrec.snd).to₂)).to₂
  have h2a : Primrec₂ (fun (z : (ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) =>
      ((.inr (.inr p) : WTag) ::
        (needs z.1.1 ((Lifted.demandTags z.1.1 p.1).getD (p.2 + 1) (0, 0, 0))).map
          (Sum.inl : CertGadget.Tag → WTag))) := by
    have hn : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hp : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2) := Primrec.snd
    have ha : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2.1) := Primrec.fst.comp hp
    have hj : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2.2) := Primrec.snd.comp hp
    exact (Primrec.list_cons.comp
      ((Primrec.sumInr (α := CertGadget.Tag) (β := (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp
        ((Primrec.sumInr (α := ℕ × ℕ) (β := ℕ × ℕ)).comp hp))
      (Primrec.list_map
        (prim_needs.comp hn (prim_listGetD (prim_demandTags.comp hn ha)
          (Primrec.succ.comp hj) (Primrec.const (0, 0, 0))))
        ((Primrec.sumInl (α := CertGadget.Tag) (β := (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp Primrec.snd).to₂)).to₂
  have h2b : Primrec₂ (fun (z : (ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) (p : ℕ × ℕ) =>
      ((.inr (.inl p) : WTag) :: carryTags z.1.1 p.1 p.2)) := by
    have hn : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hp : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2) := Primrec.snd
    have ha : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2.1) := Primrec.fst.comp hp
    have hj : Primrec (fun z : ((ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ))) × (ℕ × ℕ) => z.2.2) := Primrec.snd.comp hp
    exact (Primrec.list_cons.comp
      ((Primrec.sumInr (α := CertGadget.Tag) (β := (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp
        ((Primrec.sumInl (α := ℕ × ℕ) (β := ℕ × ℕ)).comp hp))
      (prim_carryTags.comp ((hn.pair ha).pair hj))).to₂
  have h2 : Primrec₂ (fun (z : ℕ × WTag) (s : (ℕ × ℕ) ⊕ (ℕ × ℕ)) =>
      Sum.elim
        (fun p : ℕ × ℕ => ((.inr (.inr p) : WTag) ::
          (needs z.1 ((Lifted.demandTags z.1 p.1).getD (p.2 + 1) (0, 0, 0))).map
            (Sum.inl : CertGadget.Tag → WTag)))
        (fun p : ℕ × ℕ => ((.inr (.inl p) : WTag) :: carryTags z.1 p.1 p.2)) s) :=
    (prim_cases (Primrec.snd : Primrec (fun z : (ℕ × WTag) × ((ℕ × ℕ) ⊕ (ℕ × ℕ)) => z.2)) h2a h2b).to₂
  exact (prim_cases (Primrec.snd : Primrec (fun z : ℕ × WTag => z.2)) h1 h2).to₂

theorem prim_embed : Primrec embed := by
  unfold embed
  have hrel : PRPair (fun (v : RationalEntropyCode) (x y : WTag × ℕ) =>
      y.1 ∈ seeTags v.1.arity x.1) :=
    CertRec.member.comp (prim_seeTags.comp (IneqCode.prim_arity.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) (Primrec.fst.comp Primrec.snd)
  have hE := prim_relation prim_atoms prim_atoms hrel
  have hlen := Primrec.list_length.comp prim_atoms
  exact ((Primrec.nat_sub.comp hlen (Primrec.const 1)).pair hE).pair
    (Primrec.nat_sub.comp hlen prim_sourceCount)

end Embed

open Lean in
run_cmd do
  for n in #[``Embed.stepCount, ``Embed.stageTags, ``Embed.wireList, ``Embed.wireWidth,
      ``Embed.atoms, ``Embed.sourceCount, ``Embed.seeTags, ``Embed.embed, ``Embed.prim_embed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
