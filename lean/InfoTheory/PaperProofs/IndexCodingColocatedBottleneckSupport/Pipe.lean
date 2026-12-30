import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import InfoTheory.Problems.NetworkCodingCapacityDecidability
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

abbrev Hub (n : ℕ) := Option (Fin n)
abbrev Terminal (n : ℕ) := Bool × Fin n

def listens (r : Terminal n) (j : Hub n) : Prop :=
  match r.1,j with
  | false, some i => i = r.2
  | false, none => False
  | true, some i => G.sideInfo r.2 i
  | true, none => True

def width : Hub n → ℕ
  | none => p
  | some _ => q

abbrev Lane (n p q : ℕ) := Σ j : Hub n, Fin (width p q j)
abbrev Output := {z : Lane n p q × Terminal n // listens G z.2 z.1.1}
abbrev Node := Unit ⊕ Lane n p q ⊕ Hub n ⊕ Output G p q ⊕ Terminal n
abbrev size := Fintype.card Unit + (Fintype.card (Lane n p q) +
  (Fintype.card (Hub n) + (Fintype.card (Output G p q) + Fintype.card (Terminal n))))

def root : Node G p q := .inl ()
def entry (l : Lane n p q) : Node G p q := .inr (.inl l)
def hub (j : Hub n) : Node G p q := .inr (.inr (.inl j))
def branch (z : Output G p q) : Node G p q := .inr (.inr (.inr (.inl z)))
def sink (r : Terminal n) : Node G p q := .inr (.inr (.inr (.inr r)))

def joinFin {X Y : Type} {a b : ℕ} (f : X ≃ Fin a) (g : Y ≃ Fin b) :
    X ⊕ Y ≃ Fin (a+b) := (Equiv.sumCongr f g).trans finSumFinEquiv

def number : Node G p q ≃ Fin (size G p q) :=
  joinFin (Fintype.equivFin _) (joinFin (Fintype.equivFin _) (joinFin
    (Fintype.equivFin _) (joinFin (Fintype.equivFin _) (Fintype.equivFin _))))

inductive Link : Node G p q → Node G p q → Prop
  | start (l) : Link (root G p q) (entry G p q l)
  | collect (l) : Link (entry G p q l) (hub G p q l.1)
  | emit (z : Output G p q) : Link (hub G p q z.val.1.1) (branch G p q z)
  | deliver (z : Output G p q) : Link (branch G p q z) (sink G p q z.val.2)

inductive Request : Node G p q → Fin n → Prop
  | ask (r : Terminal n) : Request (sink G p q r) r.2

def dag : MultiSourceDAG (size G p q) n where
  adj u v := decide (Link G p q ((number G p q).symm u) ((number G p q).symm v))
  src _ := number G p q (root G p q)
  dem u i := decide (Request G p q ((number G p q).symm u) i)

theorem adj (u v : Node G p q) :
    (dag G p q).adj (number G p q u) (number G p q v) = true ↔ Link G p q u v := by
  simp [dag]

theorem dem (u : Node G p q) (i : Fin n) :
    (dag G p q).dem (number G p q u) i = true ↔ Request G p q u i := by
  simp [dag]

theorem forward {u v : Node G p q} (h : Link G p q u v) :
    number G p q u < number G p q v := by
  cases h <;> simp only [Fin.lt_def,number,joinFin,root,entry,hub,branch,sink,Equiv.trans_apply,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd] <;> omega

theorem nonlocal_demand (hn : 0 < n) :
    ∃ v i, (dag G p q).dem v i = true ∧ (dag G p q).src i ≠ v := by
  let r : Terminal n := (false,⟨0,hn⟩)
  refine ⟨number G p q (sink G p q r),r.2,(dem G p q _ _).mpr (.ask r),?_⟩
  exact fun h => by cases (number G p q).injective h
end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.listens, ``Pipe.width, ``Pipe.joinFin, ``Pipe.number, ``Pipe.Link, ``Pipe.Request, ``Pipe.dag, ``Pipe.adj, ``Pipe.dem, ``Pipe.forward, ``Pipe.nonlocal_demand] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
