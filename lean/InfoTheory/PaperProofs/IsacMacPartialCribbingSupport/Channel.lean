import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Information
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set
variable {A B X Y G H O D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [Fintype G] [Fintype H] [Fintype O]

structure Channel (A B X Y G H O D E : Type) [Fintype A] [Fintype B] [Fintype O] where
  a : ProbDist A
  b : ProbDist B
  g : X → G
  h : Y → H
  W : A → B → X × Y → ProbDist O
  d : A → B → D → ℝ
  e : B → A → E → ℝ

structure Cloud (X Y : Type) [Fintype X] [Fintype Y] where
  n : ℕ
  w : ProbDist (Fin n)
  x : Fin n → ProbDist X
  y : Fin n → ProbDist Y

namespace Cloud
variable (U : Cloud X Y)

def atLabel (i : Fin U.n) := (U.x i).prod (U.y i)

def law : ProbDist (X × Y) where
  pmf p := ∑ i, U.w.pmf i * (U.atLabel i).pmf p
  nonneg p := sum_nonneg fun i _ => mul_nonneg (U.w.nonneg i) ((U.atLabel i).nonneg p)
  sum_one := by
    rw [sum_comm]
    simp only [← mul_sum,ProbDist.sum_one,mul_one]

def avg (f : Fin U.n → ℝ) := ∑ i, U.w.pmf i * f i

theorem avg_le {f : Fin U.n → ℝ} {r : ℝ} (h : ∀ i, f i ≤ r) : U.avg f ≤ r := by
  calc
    _ ≤ ∑ i, U.w.pmf i * r := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (U.w.nonneg i)
    _ = _ := by rw [← sum_mul,U.w.sum_one,one_mul]

end Cloud

namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

def tag (x : X × Y) := (C.g x.1,C.h x.2)
def first (x : X × Y) := (C.tag x,x.2)
def second (x : X × Y) := (C.tag x,x.1)
def budget₁ := U.avg fun i => shannonEntropy ((U.x i).map C.g)
def budget₂ := U.avg fun i => shannonEntropy ((U.y i).map C.h)
def cut {T : Type} (f : X × Y → T) :=
  U.avg fun i => stateGain C.a C.b (U.atLabel i) C.W f
def joint := stateGain C.a C.b U.law C.W (fun _ => ())

def feasible (z x : Point) :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ z.2.2.1 ≤ x.2.2.1 ∧ z.2.2.2 ≤ x.2.2.2 ∧
  ∃ r s : ℝ, r ∈ Icc 0 x.1 ∧ s ∈ Icc 0 x.2.1 ∧
    x.1-r+(shannonEntropy C.a-z.1) ≤ C.budget₁ U ∧
    x.2.1-s+(shannonEntropy C.b-z.2.1) ≤ C.budget₂ U ∧
    r ≤ C.cut U C.first ∧ s ≤ C.cut U C.second ∧ r+s ≤ C.cut U C.tag ∧
    total x ≤ C.joint U

def region (t : ℕ) : Set Point := {x | ∃ z, protocol C.d C.e t C.a C.b z ∧
  ∃ V : Cloud X Y, C.feasible V z x}

end Channel
open Lean in
run_cmd do
  for n in #[``Cloud.avg_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
