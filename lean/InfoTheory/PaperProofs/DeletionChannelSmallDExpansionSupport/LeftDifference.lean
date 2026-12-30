import Mathlib.Tactic.LinearCombination
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Cancellation

/-! Passing the left difference through a bounded signed-gap continuation. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {f g : Law} {t : ℝ}

theorem avg_difference (ht : 2 * |t| < 1) (hg : Bdd g) (h : Difference t f g) :
    Difference t (avg t f) (avg t g) := by
  obtain ⟨C,hc⟩ := hg
  have hs (u) := (avg_abs ht hc u).1
  intro v
  unfold avg
  rw [← (hs (false::v)).tsum_add (hs (true::v)), ← tsum_mul_left, ← tsum_mul_left,
      ← (hs v).tsum_sub (((hs (false::v)).add (hs (true::v))).mul_left t)]
  apply tsum_congr
  intro k
  linear_combination ((1-t)*t^k) * skip_difference h k v

theorem future_difference (ht : 2 * |t| < 1) (hg : Bdd g)
    (h : Difference t f g) (w : List Bool) :
    Difference t (future f t w) (future g t w) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨C,hc⟩ := future_bdd ht hg w
    exact avg_difference ht (f := fun u => future f t w (u ++ [a]))
      (g := fun u => future g t w (u ++ [a])) ⟨C, fun u => hc _⟩
      (fun u => ih (u ++ [a]))

theorem future_first (ht : 2 * |t| < 1) (hg : Bdd g)
    (h : Difference t f g) (w : List Bool) (a : Bool) :
    future f t (a::w) [] = future g t w [a] := by
  obtain ⟨C,hc⟩ := future_bdd ht hg w
  exact avg_cancel ht (f := fun u => future f t w (u ++ [a]))
    (g := fun u => future g t w (u ++ [a])) ⟨C,fun u => hc _⟩
    (fun u => future_difference ht hg h w (u ++ [a]))

open Lean in
run_cmd do
  for nm in #[``avg_difference, ``future_difference, ``future_first] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
