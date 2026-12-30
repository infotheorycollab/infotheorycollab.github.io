import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Blocks

/-! For a genuine probability law and positive thinning, domination by
the input cylinder permits the entire interval 0 ≤ d < 1. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)

include hd hu

theorem gap_summable (w : List Bool) (a : Bool) (u : List Bool) :
    Summable (fun k : ℕ => ((1-d)*d^k) *
      skip k (fun z => future X.prob d w (z ++ [a])) u) := by
  have hd' : 0 < 1-d := by linarith
  have hf (z : List Bool) : 0 ≤ future X.prob d w (z ++ [a]) ∧
      future X.prob d w (z ++ [a]) ≤ X.prob z := by
    obtain ⟨ha,hb⟩ := future_bounds X.consistent X.nonneg hd hu w (z ++ [a])
    refine ⟨le_trans (mul_nonneg (by positivity) (X.nonneg _)) ha, hb.trans ?_⟩
    cases a <;> linarith [(X.consistent.2 z).2,X.nonneg (z ++ [false]),X.nonneg (z ++ [true])]
  have hs := skip_bounds X.consistent (f := fun z => future X.prob d w (z ++ [a])) hf
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hs k u).1)
    (fun k => mul_le_mul_of_nonneg_left (hs k u).2 (by positivity))
    (((hasSum_geometric_of_lt_one hd hu).mul_left (1-d)).mul_right (X.prob u)).summable

theorem gap_step (w u : List Bool) (a : Bool) :
    future X.prob d (a::w) u = (1-d) * future X.prob d w (u ++ [a]) +
      d * (future X.prob d (a::w) (u ++ [false]) + future X.prob d (a::w) (u ++ [true])) := by
  have hs := X.gap_summable hd hu w a
  simp only [future]
  rw [(hs u).tsum_eq_zero_add,← (hs (u ++ [false])).tsum_add (hs (u ++ [true])),
    ← tsum_mul_left]
  simp only [pow_zero,mul_one,skip]
  apply congrArg ((1-d)*future X.prob d w (u ++ [a]) + ·)
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

theorem gap_stationary (w u : List Bool) :
    future X.prob d w (false::u) + future X.prob d w (true::u) = future X.prob d w u := by
  induction w generalizing u with
  | nil => exact (X.consistent.2 u).1
  | cons a w ih =>
    simp only [future]
    rw [← (X.gap_summable hd hu w a (false::u)).tsum_add (X.gap_summable hd hu w a (true::u))]
    apply tsum_congr
    intro k
    rw [← mul_add]
    congr 1
    induction k generalizing u with
    | zero => exact ih (u ++ [a])
    | succ k ih' =>
      simp only [skip,List.cons_append]
      linarith [ih' (u ++ [false]),ih' (u ++ [true])]

open Lean in
run_cmd do
  for nm in #[``gap_summable,``gap_step,``gap_stationary] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
