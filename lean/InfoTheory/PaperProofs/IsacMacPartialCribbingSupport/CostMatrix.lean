import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.UniformSubset
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Experiment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Thinning
open scoped Classical
namespace Strategy
variable {A D : Type} [Fintype A] [Fintype D] [Nonempty A] [Nonempty D]

theorem uniform_mean (f : A → ℝ) :
    ∑ a, (ProbDist.uniform : ProbDist A).pmf a * f a = avg univ f := by
  simp only [ProbDist.uniform,← mul_sum,avg,card_univ]
  ring

theorem uniform_risk {B : Type} (f : A → D → B → ℝ) (g : A → B) :
    risk ProbDist.uniform ProbDist.uniform f g = matrix (fun x y => f x y (g x)) := by
  simp only [risk,matrix,mul_assoc,← mul_sum]
  rw [uniform_mean]
  simp_rw [uniform_mean]

theorem uniform_mistake (E : Experiment) (u : A → E.K) (v : D → E.L) (d : E.Y → A × D) :
    mistake ProbDist.uniform ProbDist.uniform u v E.W d =
    matrix (fun x y => ∑ z, (E.W (u x,v y)).pmf z * miss (d z) (x,y)) := by
  unfold mistake expectation
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.prod,Function.comp_apply,Prod.map_apply,mul_assoc,← mul_sum]
  rw [uniform_mean]
  simp_rw [uniform_mean]
  rfl

structure MatrixCode (E : Experiment) (A D : Type) where
  u : A → E.K
  v : D → E.L
  d : E.Y → A × D
  a : A → E.A
  b : D → E.B

namespace MatrixCode
variable {E : Experiment} (C : MatrixCode E A D)

def err (x : A) (y : D) := ∑ z, (E.W (C.u x,C.v y)).pmf z * miss (C.d z) (x,y)
def left (x : A) (y : D) := E.left (C.u x) (C.v y) (C.a x)
def right (x : A) (y : D) := E.right (C.v y) (C.u x) (C.b y)
def costs : Fin 3 → A → D → ℝ := ![C.err,C.left,C.right]
end MatrixCode
end Strategy
open Lean in
run_cmd do
  for n in #[``Strategy.uniform_mean, ``Strategy.uniform_risk, ``Strategy.uniform_mistake, ``Strategy.MatrixCode.err, ``Strategy.MatrixCode.left, ``Strategy.MatrixCode.right, ``Strategy.MatrixCode.costs] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
