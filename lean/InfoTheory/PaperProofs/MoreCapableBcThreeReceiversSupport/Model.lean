import InfoTheory.Problems.MoreCapableBcThreeReceivers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set InfoTheory.Problems.MoreCapableBcThreeReceivers

abbrev Rate := ℝ × ℝ × ℝ
def Positive (r : Rate) : Prop := 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2

variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

/-- Finite conditional laws of the input indexed by one auxiliary. -/
structure Layer (X : Type) [Fintype X] where
  U : Type
  [fu : Fintype U]
  weight : ProbDist U
  row : U → ProbDist X

attribute [instance] Layer.fu

def Layer.mix (l : Layer X) : ProbDist X where
  pmf x := ∑ u, l.weight.pmf u * (l.row u).pmf x
  nonneg x := Finset.sum_nonneg fun u _ => mul_nonneg (l.weight.nonneg u) ((l.row u).nonneg x)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,ProbDist.sum_one,mul_one,ProbDist.sum_one]

def Layer.avg (l : Layer X) (A : DMC X Y) :=
  ∑ u, l.weight.pmf u * A.mutualInfo (l.row u)

def Layer.info (l : Layer X) (A : DMC X Y) := A.mutualInfo l.mix - l.avg A

/-- U₃ indexes the outer law. The pair of the outer and inner indices is U₂. -/
structure Tower (X : Type) [Fintype X] where
  U : Type
  [fu : Fintype U]
  weight : ProbDist U
  inner : U → Layer X

attribute [instance] Tower.fu

def Tower.outer (l : Tower X) : Layer X where
  U := l.U
  weight := l.weight
  row u := (l.inner u).mix

def Tower.avg (l : Tower X) (A : DMC X Y) :=
  ∑ u, l.weight.pmf u * (l.inner u).avg A

def Tower.middle (l : Tower X) (B : DMC X Z) := l.outer.avg B - l.avg B

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)

def MC := ∀ P, B.mutualInfo P ≤ A.mutualInfo P
def LN := ∀ l : Layer X, l.info B ≤ l.info A
def Degrades := ∃ Q : DMC Y Z, ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z

def product : BroadcastChannel3 X Y Z T where
  trans x y := A.trans x y.1 * (B.trans x y.2.1 * C.trans x y.2.2)
  nonneg x y := mul_nonneg (A.nonneg _ _) (mul_nonneg (B.nonneg _ _) (C.nonneg _ _))
  sum_one x := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, DMC.sum_one, mul_one]

def capacity : Set Rate := bc3CapacityRegion (product A B C)

/-- El Gamal's two-user region when A is more capable than B. -/
def pairRegion : Set (ℝ × ℝ) := {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ l : Layer X,
  r.2 ≤ l.info B ∧ r.1 ≤ l.avg A ∧ r.1 + r.2 ≤ A.mutualInfo l.mix}

def supMC : Set Rate := {r | Positive r ∧ ∃ l : Tower X,
  r.2.2 ≤ l.outer.info C ∧ r.2.1 ≤ l.middle B ∧ r.1 ≤ l.avg A ∧
  r.1 + r.2.1 ≤ l.outer.avg A ∧ r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix}

def outerA : Set Rate := {r | Positive r ∧ ∃ l : Tower X,
  r.2.2 ≤ l.outer.info C ∧ r.2.1 ≤ l.middle B ∧
  r.1 + r.2.1 ≤ l.middle B + l.avg A ∧ r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix}

open Lean in
run_cmd do
  for n in #[``Layer.mix,``Layer.avg,``Tower.avg,``MC,``LN,``Degrades,``capacity,
      ``pairRegion,``supMC,``outerA] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
