import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupModel
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagSystem

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

open InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)
abbrev Fragment := Σ i : Fin n, Fin (I.w i)
abbrev Relay := Σ i : Fin n, (Option ↥I.demands) × Fin (I.w i * c)
abbrev Node := Fin n ⊕ I.Relay c ⊕ Unit ⊕ Fin I.bc ⊕ ↥I.demands
abbrev V := n + (Fintype.card (I.Relay c) + (1 + (I.bc + Fintype.card ↥I.demands)))
abbrev K := Fintype.card I.Fragment

def origin (i : Fin n) : I.Node c := .inl i
def relay (z : I.Relay c) : I.Node c := .inr (.inl z)
def hub : I.Node c := .inr (.inr (.inl ()))
def bus (j : Fin I.bc) : I.Node c := .inr (.inr (.inr (.inl j)))
def sink (p : I.demands) : I.Node c := .inr (.inr (.inr (.inr p)))

def combine {X Y : Type} {a b : ℕ} (f : X ≃ Fin a) (g : Y ≃ Fin b) :
    X ⊕ Y ≃ Fin (a+b) := (Equiv.sumCongr f g).trans finSumFinEquiv

def number : I.Node c ≃ Fin (I.V c) :=
  combine (Equiv.refl _) (combine (Fintype.equivFin _) (combine
    (Fintype.equivFinOfCardEq (Fintype.card_unit)) (combine (Equiv.refl _) (Fintype.equivFin _))))

def frag : I.Fragment ≃ Fin I.K := Fintype.equivFin _

/-- Forwarding and side information use separate length-two paths.
Relay slots for missing side information are isolated vertices. -/
inductive Link : I.Node c → I.Node c → Prop
  | source (i : Fin n) (k : Fin (I.w i*c)) :
      Link (I.origin c i) (I.relay c ⟨i,none,k⟩)
  | feed (i : Fin n) (k : Fin (I.w i*c)) :
      Link (I.relay c ⟨i,none,k⟩) (I.hub c)
  | side (i : Fin n) (p : I.demands) (k : Fin (I.w i*c)) (hi : i ∈ p.val.2) :
      Link (I.origin c i) (I.relay c ⟨i,some p,k⟩)
  | deliver (i : Fin n) (p : I.demands) (k : Fin (I.w i*c)) (hi : i ∈ p.val.2) :
      Link (I.relay c ⟨i,some p,k⟩) (I.sink c p)
  | encode (j : Fin I.bc) : Link (I.hub c) (I.bus c j)
  | fan (j : Fin I.bc) (p : I.demands) : Link (I.bus c j) (I.sink c p)

inductive Request : I.Node c → I.Fragment → Prop
  | ask (p : I.demands) (k : Fin (I.w p.val.1)) : Request (I.sink c p) ⟨p.val.1,k⟩

def dag : MultiSourceDAG (I.V c) I.K where
  adj u v := decide (I.Link c ((I.number c).symm u) ((I.number c).symm v))
  src k := I.number c (I.origin c ((I.frag.symm k).1))
  dem u k := decide (I.Request c ((I.number c).symm u) (I.frag.symm k))

lemma adj (u v : I.Node c) :
    (I.dag c).adj (I.number c u) (I.number c v) = true ↔ I.Link c u v := by
  simp [dag]
lemma src (a : I.Fragment) :
    (I.dag c).src (I.frag a) = I.number c (I.origin c a.1) := by simp [dag]
lemma dem (u : I.Node c) (a : I.Fragment) :
    (I.dag c).dem (I.number c u) (I.frag a) = true ↔ I.Request c u a := by simp [dag]

lemma forward {u v : I.Node c} (h : I.Link c u v) : I.number c u < I.number c v := by
  cases h <;> simp only [Fin.lt_def,number,combine,origin,relay,hub,bus,sink,Equiv.trans_apply,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.refl_apply,
    finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd] <;> omega

lemma demanded (hd : I.demands.Nonempty) : ∃ j, (Dag.system (I.dag c)).nonlocal j := by
  obtain ⟨p,hp⟩ := hd
  let r : I.demands := ⟨p,hp⟩
  let a : I.Fragment := ⟨p.1,⟨0,I.pos p.1⟩⟩
  refine ⟨Dag.s _ (I.frag a),(Dag.nonlocal_iff _ _).mpr
    ⟨I.number c (I.sink c r),(I.dem c _ _).mpr (.ask r _),?_⟩⟩
  rw [I.src]
  exact fun e => by cases (I.number c).injective e

end IC

open Lean in
run_cmd do
  for n in #[``IC.dag, ``IC.adj, ``IC.src, ``IC.dem, ``IC.forward, ``IC.demanded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
