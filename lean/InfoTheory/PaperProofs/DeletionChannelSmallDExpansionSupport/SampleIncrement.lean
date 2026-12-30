import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AverageNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapTestBound
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.IncrementBound

/-! Mixed differences of the sampled log embedding count control its successive increments. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Mask
variable {M L : ℕ} {v : Word n → ℂ}

def curve (v : Word n → ℂ) (t z : ℂ) (M L j : ℕ) :=
  sampleTest v t M L (average (n := j) z) 0

theorem slice_subwindow (k : Fin M → ℕ) (x : Word n) {a m r : ℕ} (hr : a+m ≤ r) :
    slice (padded (subwindow k x 0 r)) a m = subwindow k x a m := by
  funext i
  simp [slice,padded,subwindow,show a+i.val < r by omega]

theorem curve_second (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    (t z : ℂ) (h : M+1+L ≤ n) (j : ℕ) (hj : j+1 ≤ M) :
    let H := curve v t z M L
    H (j+2) + H j - H (j+1) - H (j+1) =
      sampleTest v t M L (averageDiff (n := j+2) z) 0 := by
  intro H
  let G := fun r a (k : Fin M → ℕ) (x : Word n) => average z (subwindow k x a r)
  have hh (k : Fin M → ℕ) :
      (fun x : Word n => averageDiff z (subwindow k x 0 (j+2))) =
        G (j+2) 0 k + G j 1 k - G (j+1) 0 k - G (j+1) 1 k := by
    funext x
    rw [averageDiff,show j+2-2=j by omega,show j+2-1=j+1 by omega,
      slice_subwindow k x (show 1+j ≤ j+2 by omega),
      slice_subwindow k x (show 0+(j+1) ≤ j+2 by omega),
      slice_subwindow k x (show 1+(j+1) ≤ j+2 by omega)]
    rfl
  change H (j+2) + H j - H (j+1) - H (j+1) = truncated t M L _
  let T := fun r a (k : Fin M → ℕ) => test v (G r a k)
  have ht : (fun k : Fin M → ℕ => test v (fun x => averageDiff z (subwindow k x 0 (j+2)))) =
      T (j+2) 0 + T j 1 - T (j+1) 0 - T (j+1) 1 := by
    funext k
    rw [hh,map_sub,map_sub,map_add]
    rfl
  rw [ht,map_sub,map_sub,map_add]
  have hs (r) (hr : r ≤ M) : truncated t M L (T r 1) = H r :=
    sample_stationary hv t h (average z) hr
  rw [hs j (by omega),hs (j+1) hj]
  rfl

theorem curve_bound (hv : energy (defect v) ≤ (1/32:ℝ)^2) {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a)
    {t z : ℂ} (ht : 2 * ‖t‖ < 1) (hw : (‖1-t‖ / (1-2*‖t‖))^M ≤ 3)
    (hz : ‖z‖ * n ≤ 1/4) (h : M+1+L ≤ n) {b j : ℕ}
    (hb : 1000 ≤ b) (hj : b ≤ j) (hu : j+2 ≤ M+1) :
    let H := curve v t z M L
    ‖H (j+2) + H j - H (j+1) - H (j+1)‖ ≤
      3 * (4 * exp (n*a) * (n * (12*n * exp (-(b:ℝ)/1000)))) := by
  dsimp only
  rw [curve_second hv t z h j (by omega)]
  have hh : ((j+2 : ℕ):ℝ) ≤ n := by exact_mod_cast (show j+2 ≤ n by omega)
  have he : (b:ℝ) ≤ ((j+2 : ℕ):ℝ) := by exact_mod_cast (show b ≤ j+2 by omega)
  refine (sample_bound hv ha ht hw _ (by omega)).trans ?_
  have hs := average_norm (show 1000 ≤ j+2 by omega)
    ((mul_le_mul_of_nonneg_left hh (norm_nonneg z)).trans hz)
  gcongr
  exact hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
    (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity))

open Lean in
run_cmd do
  for nm in #[``slice_subwindow,``curve_second,``curve_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
