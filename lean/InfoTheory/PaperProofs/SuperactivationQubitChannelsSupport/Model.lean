import InfoTheory.Core.Quantum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

abbrev Op (X : Type) := Matrix X X ℂ

variable {X B E R : Type} [Fintype X] [Fintype B] [Fintype E]

def IsState (ρ : Op X) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

def trR (ρ : Op (X × B)) : Op X :=
  Matrix.of fun x y => ∑ b, ρ (x,b) (y,b)

def trL (ρ : Op (X × B)) : Op B :=
  Matrix.of fun b c => ∑ x, ρ (x,b) (x,c)

def extend (L : Op X → Op B) (ρ : Op (R × X)) : Op (R × B) :=
  Matrix.of fun i j => L (Matrix.of fun x y => ρ (i.1,x) (j.1,y)) i.2 j.2

def S [DecidableEq X] (ρ : Op X) : ℝ :=
  (ρ.charpoly.roots.map (fun z => negPLogP z.re)).sum

structure Chan (X B E : Type) [Fintype B] [Fintype E] [DecidableEq X] where
  V : Matrix (B × E) X ℂ
  iso : Vᴴ * V = 1

variable [DecidableEq X] (N : Chan X B E)

def Chan.out (ρ : Op X) : Op B := trR (N.V * ρ * N.Vᴴ)

def Chan.env (ρ : Op X) : Op E := trL (N.V * ρ * N.Vᴴ)

def Chan.refOut (ρ : Op (R × X)) : Op (R × B) := extend N.out ρ

def Chan.refEnv (ρ : Op (R × X)) : Op (R × E) := extend N.env ρ

def Chan.choi : Op (X × B) := Matrix.of fun i j =>
  (∑ e, N.V (i.2,e) i.1 * conj (N.V (j.2,e) j.1)) / (Fintype.card X : ℂ)

def Chan.ic [DecidableEq B] [DecidableEq E] (ρ : Op X) := S (N.out ρ) - S (N.env ρ)

def Chan.Q1 [DecidableEq B] [DecidableEq E] :=
  sSup {r | ∃ ρ : Op X, IsState ρ ∧ N.ic ρ = r}

def Chan.compl [DecidableEq B] [DecidableEq E] : Chan X E B where
  V := Matrix.of fun i j => N.V (i.2,i.1) j
  iso := by
    ext i j
    rw [← N.iso]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Fintype.sum_prod_type]
    exact Finset.sum_comm

def Chan.AD [DecidableEq E] : Prop :=
  ∃ (m : ℕ) (D : Chan E B (Fin m)), ∀ ρ : Op X, D.out (N.env ρ) = N.out ρ


open Lean in
run_cmd do
  for n in #[``Op, ``IsState, ``trR, ``trL, ``extend, ``S, ``Chan, ``Chan.out, ``Chan.env, ``Chan.refOut, ``Chan.refEnv, ``Chan.choi, ``Chan.ic, ``Chan.Q1, ``Chan.compl, ``Chan.AD] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
