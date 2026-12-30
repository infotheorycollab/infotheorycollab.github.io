import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceCost
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceRate

/-! Finite information identity using the actual binary deletion channel,
with a separate output-entropy term for the passage to rates. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {n : ℕ} {d : ℝ}

def dist (n : ℕ) : ProbDist (Word n) where
  pmf x := X.prob (List.ofFn x)
  nonneg _ := X.nonneg _
  sum_one := X.total n

def traceLaw (d : ℝ) (n : ℕ) (y : Out n) :=
  ∑ x : Word n, X.prob (List.ofFn x) * deletionProb d (List.ofFn x) (wordOf y)

def traceH (d : ℝ) (n : ℕ) := (∑ y, negPLogP (X.traceLaw d n y)) * log 2

theorem finite_information (hd : 0 ≤ d) (hu : d ≤ 1) (n : ℕ) :
    deletionChannelMI d n (X.dist n) * log 2 =
      X.traceH d n - n * binaryEntropy d * log 2 + X.logEmb d n := by
  have hc (x : Word n) :
      (∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2 =
        n * binaryEntropy d * log 2 - ambiguity d (List.ofFn x) := by
    simpa only [List.length_ofFn] using conditional_cost hd hu (List.ofFn x) (n := n) (by simp)
  change ((∑ y, negPLogP (X.traceLaw d n y)) - ∑ x : Word n, X.prob (List.ofFn x) *
    ∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2 = _
  rw [sub_mul,← traceH,sum_mul]
  simp only [mul_assoc (X.prob _),hc,mul_sub,sum_sub_distrib,← sum_mul,X.total,one_mul,logEmb]
  ring

theorem rate_of_trace_limit (hd : 0 ≤ d) (hu : d ≤ 1) {h : ℝ}
    (ht : Tendsto (fun n => X.traceH d n / n) atTop (𝓝 h)) :
    Tendsto (fun n => deletionChannelMI d n (X.dist n) / n)
      atTop (𝓝 ((h + X.A d) / log 2 - binaryEntropy d)) := by
  have h₂ : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  refine ((((ht.add (X.embedding_limit hd hu)).div_const (log 2)).sub_const
    (binaryEntropy d))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  linarith [X.finite_information hd hu n]

open Lean in
run_cmd do
  for nm in #[``finite_information,``rate_of_trace_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
