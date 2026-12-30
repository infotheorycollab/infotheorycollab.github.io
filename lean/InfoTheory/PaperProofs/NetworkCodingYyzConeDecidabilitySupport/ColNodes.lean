import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Gadget
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Sort
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

abbrev Fragment := Σ A : Part n, Fin (w (src A))
abbrev Port (n : ℕ) := Sig n ⊕ Sink n
abbrev Wire := Σ l : Label n, Option (Port n) × Fin (w l)
abbrev Node := Unit ⊕ Label n ⊕ Port n ⊕ Wire w

def home : Node w := .inl ()
def store (l : Label n) : Node w := .inr (.inl l)
def gate (p : Port n) : Node w := .inr (.inr (.inl p))
def relay (a : Wire w) : Node w := .inr (.inr (.inr a))

def need : Port n → Finset (Label n) := Sum.elim inputs side
def producer : Label n → Node w := Sum.elim (fun _ => home w) (fun x => gate w (.inl x))
def start (a : Wire w) : Node w :=
  match a.2.1 with
  | none => producer w a.1
  | some _ => store w a.1
def finish (a : Wire w) : Node w :=
  match a.2.1 with
  | none => store w a.1
  | some p => gate w p
def live (a : Wire w) : Prop :=
  match a.2.1 with
  | none => True
  | some p => a.1 ∈ need p

def depth : Label n → ℕ
  | .inl _ => 0
  | .inr (.v _) | .inr (.e _) | .inr (.prime _) => 1
  | .inr (.w _) | .inr (.helper _) => 2

def stage : Port n → ℕ
  | .inl x => depth (sig x)
  | .inr _ => 3

lemma precedes {l : Label n} {p : Port n} (h : l ∈ need p) : depth l < stage p := by
  rcases p with x|y
  · change l ∈ inputs x at h
    cases x <;> simp only [inputs,vs,mem_singleton,mem_image,mem_insert] at h
    all_goals first
      | subst l; exact Nat.zero_lt_succ _
      | obtain ⟨i,_,rfl⟩ := h; exact Nat.lt_succ_self 1
      | rcases h with rfl|⟨i,_,rfl⟩ <;> norm_num [depth,src,stage,sig]
  · change depth l < 3
    rcases l with A|x
    · exact Nat.zero_lt_succ _
    cases x <;> norm_num [depth]

def phase : Node w → ℕ
  | .inl _ => 0
  | .inr (.inl l) => 4 * depth l + 2
  | .inr (.inr (.inl p)) => 4 * stage p
  | .inr (.inr (.inr a)) =>
    match a.2.1 with
    | none => 4 * depth a.1 + 1
    | some _ => 4 * depth a.1 + 3

lemma steps (a : Wire w) (ha : live w a) :
    phase w (start w a) < phase w (relay w a) ∧ phase w (relay w a) < phase w (finish w a) := by
  rcases a with ⟨l,(_|p),k⟩
  · cases l <;> simp [phase,start,finish,relay,producer,home,gate,store,stage,sig,depth]
  · have hh : depth l < stage p := precedes (l:=l) (p:=p) ha
    simp only [phase,start,finish,relay,store,gate]
    omega

private def key (a : Node w) := toLex (phase w a,(Fintype.equivFin (Node w)) a)
private def lin : LinearOrder (Node w) :=
  LinearOrder.lift' (key w) (by
    intro a b h
    exact (Fintype.equivFin (Node w)).injective
      (congrArg (fun z => (ofLex z).2) h))

/-- Keep the kernel from enumerating the vertex set during reduction. -/
private theorem number_exists (a : ℕ) : ∃ b : ℕ, a = b := ⟨a,rfl⟩
def V := Classical.choose (number_exists (Fintype.card (Node w)))
def K := Classical.choose (number_exists (Fintype.card (Fragment w)))
lemma vertices : Fintype.card (Node w) = V w := Classical.choose_spec (number_exists _)
lemma fragments : Fintype.card (Fragment w) = K w := Classical.choose_spec (number_exists _)

def number : Node w ≃ Fin (V w) :=
  letI := lin w
  (Fintype.orderIsoFinOfCardEq (Node w) (vertices w)).symm.toEquiv

lemma earlier {a b : Node w} (h : phase w a < phase w b) : number w a < number w b := by
  letI := lin w
  apply (Fintype.orderIsoFinOfCardEq (Node w) (vertices w)).symm.strictMono
  change key w a < key w b
  exact Prod.Lex.lt_iff.mpr (.inl h)

def frag : Fragment w ≃ Fin (K w) := Fintype.equivFinOfCardEq (fragments w)

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.precedes, ``Gadget.Col.steps, ``Gadget.Col.earlier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
