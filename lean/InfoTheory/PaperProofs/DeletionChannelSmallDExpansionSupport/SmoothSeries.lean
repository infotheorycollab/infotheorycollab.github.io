import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue

/-! Pass real derivatives through a series on a closed interval, including at its endpoints. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Set
open scoped Topology

variable {s : Set ℝ} {F G : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {x : ℝ}

theorem termwise_right (hs : Convex ℝ s) (hx : x ∈ s)
    (hf : ∀ y ∈ s, Summable (fun n => F n y)) (hu : Summable u)
    (hd : ∀ n y, y ∈ s → HasDerivWithinAt (F n) (G n y) s y)
    (hb : ∀ n y, y ∈ s → ‖G n y‖ ≤ u n) :
    HasDerivWithinAt (fun y => ∑' n, F n y) (∑' n, G n x) s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hh : ∀ᶠ y in 𝓝[s \ {x}] x, ∀ n, ‖slope (F n) x y‖ ≤ u n := by
    filter_upwards [self_mem_nhdsWithin] with y hy n
    have hn : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.2)
    rw [slope_def_field,norm_div,div_le_iff₀ hn]
    exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le (hd n) (hb n) hx hy.1
  refine (tendsto_tsum_of_dominated_convergence (f := fun y n => slope (F n) x y)
    hu (fun n => hasDerivWithinAt_iff_tendsto_slope.mp (hd n x hx)) hh).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [slope_def_field]
  rw [tsum_div_const,(hf y hy.1).tsum_sub (hf x hx)]

theorem derivative_series {J : ℕ} (hs : Convex ℝ s) (hv : UniqueDiffOn ℝ s)
    (f : ℕ → ℕ → ℝ → ℝ)
    (hb : ∀ j ≤ J, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n y, y ∈ s → ‖f j n y‖ ≤ u n)
    (hd : ∀ j < J, ∀ n y, y ∈ s → HasDerivWithinAt (f j n) (f (j+1) n y) s y)
    (j : ℕ) (hj : j ≤ J) (x : ℝ) (hx : x ∈ s) :
    iteratedDerivWithin j (fun y => ∑' n, f 0 n y) s x = ∑' n, f j n x := by
  induction j generalizing x with
  | zero => rw [iteratedDerivWithin_zero]
  | succ j ih =>
    obtain ⟨u,hu,hbu⟩ := hb j (by omega)
    obtain ⟨v,hw,hbv⟩ := hb (j+1) hj
    have hh (y) (hy : y ∈ s) : Summable (fun n => f j n y) :=
      hu.of_norm_bounded (fun n => hbu n y hy)
    rw [iteratedDerivWithin_succ,derivWithin_congr
      (f := fun y => ∑' n, f j n y) (fun y hy => ih (by omega) y hy) (ih (by omega) x hx)]
    exact (termwise_right hs hx hh hw (hd j hj) hbv).derivWithin (hv x hx)

open Lean in
run_cmd do
  for nm in #[``termwise_right,``derivative_series] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
