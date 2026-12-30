import Mathlib.Analysis.Matrix.Order
import InfoTheory.Core.Quantum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
namespace CQ
open Matrix Set
open scoped Kronecker Classical ComplexOrder

/-- A wire is a family of states indexed by the latent classical experiment. -/
structure Wire (L : Type) where
  dim : ℕ
  atLabel : L → DensityMatrix dim

variable {L X Y : Type} {d e : ℕ}

def pureLabel (j : Fin d) : DensityMatrix d where
  mat := diagonal fun i => if i=j then 1 else 0
  posSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    split <;> simp
  trace_one := by simp

def tensor (A : DensityMatrix d) (B : DensityMatrix e) : DensityMatrix (d * e) where
  mat := (A.mat ⊗ₖ B.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  posSemidef := (A.posSemidef.kronecker B.posSemidef).submatrix _
  trace_one := by
    calc
      _ = (A.mat ⊗ₖ B.mat).trace := Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
      _ = 1 := by rw [Matrix.trace_kronecker,A.trace_one,B.trace_one,one_mul]

def Wire.pair (a b : Wire L) : Wire L :=
  ⟨a.dim*b.dim,fun l => tensor (a.atLabel l) (b.atLabel l)⟩

def Wire.pull (a : Wire X) (g : L → X) : Wire L := ⟨a.dim,a.atLabel ∘ g⟩

def label [Fintype Y] (f : L → Y) : Wire L :=
  ⟨Fintype.card Y,fun l => pureLabel (Fintype.equivFin Y (f l))⟩

def empty (L : Type) : Wire L := label (fun _ => ())

variable [Fintype L]

def S (p : ProbDist L) (a : Wire L) :=
  matEntropy (∑ l, (p.pmf l : ℂ) • (a.atLabel l).mat)

def cond (p : ProbDist L) (a q : Wire L) := S p (q.pair a) - S p q
def info (p : ProbDist L) (q a : Wire L) := S p a - cond p a q

structure Channel (X Y : Type) (d : ℕ) where
  f : X → Y
  state : X → DensityMatrix d

variable [Fintype Y] (N : Channel X Y d)

def first (x : L → X) : Wire L := label (N.f ∘ x)
def second (x : L → X) : Wire L := ⟨d,N.state ∘ x⟩

abbrev Rate := ℝ × ℝ

/-- Hidden labels may repeat a channel input. Averaging the memory over
labels having the same input gives the conditional state in the c-q-q form. -/
def region : Set Rate := {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
  ∃ (A : Type) (inst : Fintype A) (p : ProbDist A) (x : A → X) (q : Wire A),
    r.1 ≤ S p (first N x) ∧ r.2 ≤ info p q (second N x) ∧
    r.1+r.2 ≤ S p (second N x) + S p (q.pair (first N x)) - S p (q.pair (second N x))}

def gap (p : ProbDist L) (x : L → X) (q : Wire L) :=
  S p (q.pair (first N x)) - S p (q.pair (second N x))

def gaps : Set ℝ := {v |
  ∃ (A : Type) (inst : Fintype A) (p : ProbDist A) (x : A → X) (q : Wire A), gap N p x q = v}

lemma sum_id (p : ProbDist L) (x : L → X) (q : Wire L) :
    cond p (first N x) q + info p q (second N x) = S p (second N x) + gap N p x q := by
  unfold info cond gap
  ring

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.sum_id] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
