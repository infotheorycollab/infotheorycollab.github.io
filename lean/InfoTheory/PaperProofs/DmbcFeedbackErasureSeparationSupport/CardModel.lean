import InfoTheory.Core.Entropy
import Mathlib.Analysis.Convex.StdSimplex

/-! Entropy coordinates of a finite forward auxiliary channel, using unnormalized
rows so that conditioning at zero probability needs no convention. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset
open scoped Classical

variable {Z X U I W : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : I → Type} [∀ i, Fintype (Y i)]

def Valid (K : Z → X → U → ℝ) : Prop := ∀ z x, K z x ∈ stdSimplex ℝ U

def rowEnt (q : X → ℝ) : ℝ :=
  (∑ x, negPLogP (q x)) - negPLogP (∑ x, q x)

def pushRow (f : X → W) (q : X → ℝ) (y : W) : ℝ :=
  ∑ x, if f x = y then q x else 0

def entVec (f : ∀ i, X → Y i) (q : X → ℝ) : ℝ × (I → ℝ) :=
  (rowEnt q, fun i => rowEnt (pushRow (f i) q))

def base (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) : ℝ × (I → ℝ) :=
  ∑ z, entVec f (fun x => μ.pmf (z,x))

def residual (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) : ℝ × (I → ℝ) :=
  ∑ z, ∑ u, entVec f (fun x => μ.pmf (z,x) * K z x u)

def gains (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    (K : Z → X → U → ℝ) : ℝ × (I → ℝ) :=
  base μ f - residual μ f K

def tuples (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) : Set (ℝ × (I → ℝ)) :=
  {a | ∃ (U : Type) (_ : Fintype U) (K : Z → X → U → ℝ), Valid K ∧ gains μ f K = a}

abbrev bound (X I : Type) [Fintype X] [Fintype I] := Fintype.card X + Fintype.card I + 1

end
end InfoTheory.PaperProofs.Dmbc
