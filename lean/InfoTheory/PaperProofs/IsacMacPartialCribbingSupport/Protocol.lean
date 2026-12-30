import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ClosedBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

variable {A B Y Z : Type} [Fintype A] [Fintype B]

/-- The next public message is specified by its distribution and the
speaker's posterior given each possible letter. -/
structure Split (a : ProbDist A) where
  n : ℕ
  w : ProbDist (Fin n)
  row : Fin n → ProbDist A
  mean : ∀ x, ∑ i, w.pmf i * (row i).pmf x = a.pmf x

namespace Split
variable {a : ProbDist A} (s : Split a)

def kernel (x : A) : ProbDist (Fin s.n) where
  pmf i := if a.pmf x = 0 then s.w.pmf i else s.w.pmf i * (s.row i).pmf x / a.pmf x
  nonneg i := by
    split
    · exact s.w.nonneg i
    exact div_nonneg (mul_nonneg (s.w.nonneg i) ((s.row i).nonneg x)) (a.nonneg x)
  sum_one := by
    by_cases h : a.pmf x = 0
    · simp [h,s.w.sum_one]
    simp only [h,if_false,← sum_div,s.mean,div_self h]

theorem bayes (x : A) (i : Fin s.n) :
    a.pmf x * (s.kernel x).pmf i = s.w.pmf i * (s.row i).pmf x := by
  by_cases h : a.pmf x = 0
  · have k := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (s.w.nonneg j) ((s.row j).nonneg x))).mp ((s.mean x).trans h) i (mem_univ i)
    rw [h,zero_mul,k]
  simp [kernel,h,mul_div_cancel₀]

end Split

def mix {n : ℕ} (w : ProbDist (Fin n)) (z : Fin n → Point) : Point :=
  ∑ i, w.pmf i • z i

def risk (a : ProbDist A) (b : ProbDist B) (d : A → B → Y → ℝ) (g : A → Y) :=
  ∑ x, ∑ y, a.pmf x * b.pmf y * d x y (g x)

/-- The four entries record the two residual conditional entropies
and the expected losses. Each subtree inherits the remaining fixed
speaker schedule. Branching alphabets may be padded with unused labels. -/
inductive Turns (d : A → B → Y → ℝ) (e : B → A → Z → ℝ) :
    List Bool → ProbDist A → ProbDist B → Point → Prop where
  | leaf (a : ProbDist A) (b : ProbDist B) (g : A → Y) (h : B → Z) :
      Turns d e [] a b (shannonEntropy a,shannonEntropy b,risk a b d g,risk b a e h)
  | left {a : ProbDist A} {b : ProbDist B} {u : List Bool} (s : Split a)
      {z : Fin s.n → Point} (k : ∀ i, Turns d e u (s.row i) b (z i)) :
      Turns d e (false :: u) a b (mix s.w z)
  | right {a : ProbDist A} {b : ProbDist B} {u : List Bool} (s : Split b)
      {z : Fin s.n → Point} (k : ∀ i, Turns d e u a (s.row i) (z i)) :
      Turns d e (true :: u) a b (mix s.w z)

def protocol (d : A → B → Y → ℝ) (e : B → A → Z → ℝ) (t : ℕ)
    (a : ProbDist A) (b : ProbDist B) (v : Point) :=
  ∃ (n : ℕ) (w : ProbDist (Fin n)) (z : Fin n → Point),
    (∀ i, ∃ u : List Bool, u.length = t ∧ Turns d e u a b (z i)) ∧ v = mix w z

open Lean in
run_cmd do
  for n in #[``Split.bayes] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
