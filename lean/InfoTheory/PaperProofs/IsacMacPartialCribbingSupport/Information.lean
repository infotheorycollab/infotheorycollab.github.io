import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {X Y G : Type} [Fintype X] [Fintype Y]

/-- Information through a channel when the decoder already has the
deterministic tag g. The inner probability is the unnormalized joint mass
of the observed tag and output. -/
def fiber (p : ProbDist X) (g : X → G) (x : X) :=
  ∑ u, if g u = g x then p.pmf u else 0

def jointMass (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) (x : X) (y : Y) :=
  ∑ u, if g u = g x then p.pmf u * (W u).pmf y else 0

def gain (p : ProbDist X) (W : X → ProbDist Y) (g : X → G) :=
  ∑ x, p.pmf x * ∑ y, (W x).pmf y *
    log2 ((W x).pmf y * fiber p g x / jointMass p W g x y)

theorem revealed (p : ProbDist X) (W : X → ProbDist Y) {g : X → G}
    (hg : Function.Injective g) : gain p W g = 0 := by
  unfold gain
  refine sum_eq_zero fun x _ => ?_
  by_cases hp : p.pmf x = 0
  · rw [hp,zero_mul]
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : (W x).pmf y = 0
  · rw [hy,zero_mul]
  have h : fiber p g x = p.pmf x := by simp [fiber,hg.eq_iff]
  have k : jointMass p W g x y = p.pmf x * (W x).pmf y := by simp [jointMass,hg.eq_iff]
  rw [h,k,mul_comm ((W x).pmf y) (p.pmf x),div_self (mul_ne_zero hp hy)]
  simp [log2]

variable {A B : Type} [Fintype A] [Fintype B]

def stateGain (a : ProbDist A) (b : ProbDist B) (p : ProbDist X)
    (W : A → B → X → ProbDist Y) (g : X → G) :=
  ∑ i, a.pmf i * ∑ j, b.pmf j * gain p (W i j) g

theorem state_revealed (a : ProbDist A) (b : ProbDist B) (p : ProbDist X)
    (W : A → B → X → ProbDist Y) {g : X → G} (hg : Function.Injective g) :
    stateGain a b p W g = 0 := by
  simp [stateGain,fun i j => revealed p (W i j) hg]

open Lean in
run_cmd do
  for n in #[``revealed, ``state_revealed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
