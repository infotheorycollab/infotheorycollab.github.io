import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceScore
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Blocks
import Mathlib.Analysis.Subadditive

/-! Existence of the log-embedding rate for every stationary input. -/
noncomputable section
open Real Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ}

def logEmb (d : ℝ) (n : ℕ) :=
  ∑ x : Word n, X.prob (List.ofFn x) * ambiguity d (List.ofFn x)

theorem logEmb_le (hd : 0 ≤ d) (hu : d ≤ 1) (n : ℕ) :
    X.logEmb d n ≤ n * log 2 := by
  refine le_trans (sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (ambiguity_le hd hu (List.ofFn x)) (X.nonneg _))) ?_
  simp [List.length_ofFn, ← sum_mul,X.total]

theorem neg_logEmb_subadd (hd : 0 ≤ d) (hu : d ≤ 1) :
    Subadditive (fun n => - X.logEmb d n) := by
  intro m n
  rw [← neg_add,neg_le_neg_iff]
  unfold logEmb
  rw [sum_join (fun z => X.prob z * ambiguity d z)]
  refine le_trans ?_ (sum_le_sum (fun x _ => sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left (ambiguity_join hd hu (List.ofFn x) (List.ofFn y))
      (X.nonneg _))))
  simp only [mul_add,sum_add_distrib,← sum_mul,X.marginal_right]
  apply le_of_eq
  congr 1
  rw [sum_comm]
  simp only [← sum_mul,X.marginal_left]

def A (d : ℝ) := -sInf ((fun n : ℕ => - X.logEmb d n / n) '' Set.Ici 1)

theorem embedding_limit (hd : 0 ≤ d) (hu : d ≤ 1) :
    Tendsto (fun n => X.logEmb d n / n) atTop (𝓝 (X.A d)) := by
  have hb : BddBelow (Set.range (fun n : ℕ => - X.logEmb d n / n)) := by
    refine ⟨-log 2, ?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    | succ n =>
      rw [le_div_iff₀ (by positivity)]
      linarith [X.logEmb_le hd hu (n+1)]
  simpa [A,Subadditive.lim,neg_div] using ((X.neg_logEmb_subadd hd hu).tendsto_lim hb).neg

open Lean in
run_cmd do
  for nm in #[``logEmb_le,``neg_logEmb_subadd,``embedding_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
