import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FullOutput
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FiniteRate

/-! Prefix domination for a variable-length trace. A finite input can
run out of symbols before a prefix is completed. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def starts (w v : List Bool) : ℝ := if w <+: v then 1 else 0

theorem starts_cons (a b : Bool) (w v : List Bool) :
    starts (a::w) (b::v) = if a = b then starts w v else 0 := by
  by_cases h : a = b <;> simp [starts,h]

namespace StationaryLaw
variable (X : StationaryLaw) {d : ℝ}

def seen (d : ℝ) (n : ℕ) (w u : List Bool) :=
  ∑ x : Word n, X.prob (u ++ List.ofFn x) * traces d (List.ofFn x) (starts w)

theorem seen_step (n : ℕ) (a : Bool) (w u : List Bool) :
    X.seen d (n+1) (a::w) u = (1-d) * X.seen d n w (u ++ [a]) +
      d * (X.seen d n (a::w) (u ++ [false]) + X.seen d n (a::w) (u ++ [true])) := by
  unfold seen
  rw [sum_cons n (fun z => X.prob (u ++ z) * traces d z (starts (a::w)))]
  simp only [mul_add,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  cases a <;> simp [traces,starts_cons,traces_const] <;> ring

theorem seen_le (hd : 0 ≤ d) (hu : d < 1) (n : ℕ) (w u : List Bool) :
    X.seen d n w u ≤ future X.prob d w u := by
  induction n generalizing w u with
  | zero =>
    cases w with
    | nil => simp [Word,seen,starts,traces,future]
    | cons a w =>
      have hp := (future_bounds X.consistent X.nonneg hd hu (a::w) u).1
      refine le_trans ?_ hp
      simp [seen,Word,traces,starts]
      exact mul_nonneg (pow_nonneg (sub_pos.mpr hu).le _) (X.nonneg _)
  | succ n ih =>
    cases w with
    | nil =>
      have he : starts [] = fun _ => 1 := by funext z; simp [starts]
      simp only [seen,he,traces_const,mul_one,X.marginal_right,future,le_refl]
    | cons a w =>
      rw [seen_step,X.gap_step hd hu]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (sub_pos.mpr hu).le)
        (mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) hd)

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``starts_cons,``StationaryLaw.seen_step,``StationaryLaw.seen_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
