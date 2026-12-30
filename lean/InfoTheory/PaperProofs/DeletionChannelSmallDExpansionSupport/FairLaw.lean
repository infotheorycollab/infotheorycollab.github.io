import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineRun
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunRate

/-! Fair bits form a stationary alternating renewal law with geometric run lengths. Its every geometric thinning is again fair. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def fair : StationaryLaw where
  prob w := (1/2:ℝ)^w.length
  consistent := by
    refine ⟨by simp,?_⟩
    intro w
    simp [pow_succ]
    ring
  nonneg _ := by positivity

theorem fair_mass (w : List Bool) : fair.prob w = (1/2:ℝ)^w.length := rfl

theorem fair_tail (k : ℕ) : fairRun.tail k = (1/2:ℝ)^k := by
  induction k with
  | zero => simp [RunLaw.tail_zero]
  | succ k ih =>
    rw [fairRun.tail_step k] at ih
    change (1/2:ℝ)^(k+1) + _ = _ at ih
    rw [pow_succ] at ih ⊢
    linarith

theorem fair_residual : Residual fair fairRun 2 := by
  refine ⟨by norm_num,fairRun.mean_of_tail ?_,fun _ => fair.prob,fun _ => fair.consistent.1,?_⟩
  · rw [show fairRun.tail = fun k => (1/2:ℝ)^k from funext fair_tail]
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  · intro a k w
    simp only [fair_mass,fair_tail,runPrefix,List.length_append,List.length_replicate,
      List.length_cons,pow_add,pow_one]
    ring

theorem law_eq {X Y : StationaryLaw} (h : X.prob = Y.prob) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

theorem fair_thinned {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) : fair.thinned hd hu = fair := by
  apply law_eq
  funext w
  change thin fair.prob d w = _
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [fair.thin_initial hd hu w] at ih
    rw [thin]
    have hr (z : List Bool) : fair.prob ([a] ++ z) = (1/2:ℝ)*fair.prob ([] ++ z) := by
      simp [fair_mass,pow_succ,mul_comm]
    rw [future_ratio hr d w,ih,fair_mass,fair_mass,List.length_cons,pow_succ']

open Lean in
run_cmd do
  for nm in #[``fair_mass,``fair_tail,``fair_residual,``law_eq,``fair_thinned] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
