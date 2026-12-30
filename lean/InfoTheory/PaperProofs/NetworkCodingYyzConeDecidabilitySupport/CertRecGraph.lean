import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertMain
import Mathlib.Computability.Primrec.List
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Recursion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

lemma allLt {n : α → ℕ} {p : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred (fun x => ∀ i < n x, p x i) := by
  have h : PrimrecRel (fun i x => p x i) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact (h.forall_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

lemma someLt {n : α → ℕ} {p : α → ℕ → Prop} (hn : Primrec n)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred (fun x => ∃ i < n x, p x i) := by
  have h : PrimrecRel (fun i x => p x i) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact (h.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq (by simp)

lemma implies {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (hp.not.or hq).of_eq (fun _ => by tauto)

lemma power : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- First field is the number of vertices minus one. The source list fixes
the number of messages. Out-of-range sources wrap modulo the vertex count.
Last two lists are adjacency and demand pairs, respectively. -/
abbrev Graph := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
def vertices (g : Graph) := g.1 + 1
def sources (g : Graph) := g.2.1.length
def source (g : Graph) (i : ℕ) := g.2.1.getD i 0 % vertices g
def edge (g : Graph) (u v : ℕ) := (u,v) ∈ g.2.2.1
def demand (g : Graph) (v i : ℕ) := (v,i) ∈ g.2.2.2
def net (g : Graph) : MultiSourceDAG (vertices g) (sources g) where
  adj u v := decide (edge g u.val v.val)
  src i := ⟨source g i.val,Nat.mod_lt _ (Nat.succ_pos _)⟩
  dem v i := decide (demand g v.val i.val)

theorem prim_vertices : Primrec vertices := Primrec.succ.comp Primrec.fst
theorem prim_sources : Primrec sources :=
  Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
theorem prim_source : Primrec₂ source :=
  (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    (prim_vertices.comp Primrec.fst)).to₂

lemma member : PrimrecRel (fun l : List β => fun x => x ∈ l) :=
  Primrec.eq.exists_mem_list.of_eq fun _ _ => by simp

theorem prim_edge : PrimrecPred (fun x : Graph × ℕ × ℕ => edge x.1 x.2.1 x.2.2) :=
  member.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd

theorem prim_demand : PrimrecPred (fun x : Graph × ℕ × ℕ => demand x.1 x.2.1 x.2.2) :=
  member.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd

lemma nonlocal_iff (g : Graph) : Nonlocal (net g) ↔
    ∃ v < vertices g, ∃ i < sources g, demand g v i ∧ source g i ≠ v := by
  constructor
  · rintro ⟨v,i,h,k⟩
    exact ⟨v,v.isLt,i,i.isLt,of_decide_eq_true h,fun e => k (Fin.ext e)⟩
  rintro ⟨v,hv,i,hi,h,k⟩
  exact ⟨⟨v,hv⟩,⟨i,hi⟩,decide_eq_true h,fun e => k (congrArg Fin.val e)⟩

theorem prim_nonlocal : PrimrecPred (fun g => Nonlocal (net g)) := by
  simp_rw [nonlocal_iff]
  apply someLt prim_vertices
  apply someLt (prim_sources.comp Primrec.fst)
  have g : Primrec (fun z : (Graph × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have v : Primrec (fun z : (Graph × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  exact (prim_demand.comp (g.pair (v.pair Primrec.snd))).and
    (Primrec.eq.comp (prim_source.comp g Primrec.snd) v).not

open Lean in
run_cmd do
  for n in #[``allLt, ``someLt, ``implies, ``power, ``Graph, ``vertices, ``sources, ``source, ``edge, ``demand, ``net, ``prim_vertices, ``prim_sources, ``prim_source, ``member, ``prim_edge, ``prim_demand, ``nonlocal_iff, ``prim_nonlocal] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
