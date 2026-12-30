import Mathlib.Tactic.DeriveFintype
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

abbrev Part (n : ℕ) := {A : Finset (Fin n) // A.Nonempty}
abbrev Proper (n : ℕ) := {A : Part n // A.val ≠ univ}
abbrev Pair (n : ℕ) := {p : Part n × Fin n // p.2 ∉ p.1.val}
def full (n : ℕ) [NeZero n] : Part n := ⟨univ,univ_nonempty⟩

inductive Sig (n : ℕ) where
  | v (i : Fin n)
  | e (A : Proper n)
  | w (p : Pair n)
  | prime (p : Pair n)
  | helper (p : Pair n)
  deriving DecidableEq, Fintype

inductive Sink (n : ℕ) where
  | all
  | one (A : Proper n)
  | upper (p : Pair n)
  | lower (p : Pair n)
  deriving DecidableEq, Fintype

abbrev Label (n : ℕ) := Part n ⊕ Sig n
def src (A : Part n) : Label n := .inl A
def sig (x : Sig n) : Label n := .inr x

def vs (A : Finset (Fin n)) : Finset (Label n) := A.image (fun i => sig (.v i))

def inputs : Sig n → Finset (Label n)
  | .v _ | .e _ | .prime _ => {src (full n)}
  | .w p => insert (src p.val.1) (vs p.val.1.val)
  | .helper p => vs (insert p.val.2 p.val.1.val)

def target : Sink n → Part n
  | .lower p => p.val.1
  | _ => full n

def side : Sink n → Finset (Label n)
  | .all => vs univ
  | .one A => insert (sig (.e A)) (vs A.val.val)
  | .upper p => {src p.val.1,sig (.w p),sig (.prime p)}
  | .lower p => {sig (.w p),sig (.v p.val.2),sig (.helper p)}

def cost (g : Finset (Fin n) → ℝ) : Sig n → ℝ
  | .v i => g {i}
  | .e A => g univ - g A.val.val
  | .w p => g p.val.1.val
  | .prime p => g univ - g p.val.1.val
  | .helper p => g (insert p.val.2 p.val.1.val) - g {p.val.2}

def weight (g : Finset (Fin n) → ℝ) : Label n → ℝ :=
  Sum.elim (fun A => g A.val) (cost g)

def total (g : Finset (Fin n) → ℝ) := ∑ x, cost g x

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.inputs, ``Gadget.target, ``Gadget.side, ``Gadget.cost, ``Gadget.weight, ``Gadget.total] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
