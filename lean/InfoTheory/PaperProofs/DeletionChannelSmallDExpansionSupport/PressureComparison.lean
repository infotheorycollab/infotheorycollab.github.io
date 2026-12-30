import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Interpolation

/-! A bound on the inserted observable suffices for comparison of two block pressures. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {v w : Word n → ℂ} {s : Set ℂ} {z : ℂ}
variable (hs : IsOpen s) (h : ∀ u ∈ s, energy (defect (mix v w u)) ≤ (1/32:ℝ)^2)

def variationValue (v w : Word n → ℂ) (z u : ℂ) :=
  (1-z) * (tested (mix v w u) (w-v) / overlap (defect (mix v w u)) /
    root (defect (mix v w u)) / n)

include hs h in
theorem pressure_derivative {u : ℂ} (hu : u ∈ s) :
    HasDerivAt (fun t => blockPressure n z (defect (mix v w t))) (variationValue v w z u) u :=
  (((((variation_formula v w hs h hu).clog (root_slit (h u hu))).div_const (n:ℂ)).const_add
    (Real.log 2:ℂ)).const_mul (1-z)).sub_const (Real.log 2:ℂ)

theorem variation_bound {u : ℂ} (hu : energy (defect (mix v w u)) ≤ (1/32:ℝ)^2)
    (hn : 1 ≤ n) (hz : ‖z‖ ≤ 1) :
    ‖variationValue v w z u‖ ≤ 4 * ‖tested (mix v w u) (w-v)‖ := by
  let K := defect (mix v w u)
  let a := ‖tested (mix v w u) (w-v)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 2/3 ≤ ‖overlap K‖ := overlap_lower hu
  have hc : 15/16 ≤ ‖root K‖ := multiplier_lower hu (limit_bound hu)
  have hd : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : ‖1-z‖ ≤ 2 := by
    have := norm_sub_le (1:ℂ) z
    rw [norm_one] at this
    linarith
  simp only [variationValue,norm_mul,norm_div,Complex.norm_natCast]
  change ‖1-z‖ * (a / ‖overlap K‖ / ‖root K‖ / n) ≤ 4 * a
  refine le_trans (mul_le_mul he (div_le_div_of_nonneg_left (by positivity : 0 ≤ a / ‖overlap K‖ / ‖root K‖)
    (by norm_num : (0:ℝ) < 1) hd) (by positivity) (by norm_num)) ?_
  rw [div_one]
  have ha' := div_le_div_of_nonneg_left ha (by norm_num : (0:ℝ) < 2/3) hb
  have hb' := div_le_div₀ (by positivity) ha' (by norm_num : (0:ℝ) < 15/16) hc
  linarith

include hs h in
theorem pressure_comparison (hd : Metric.closedBall (0:ℂ) 1 ⊆ s)
    (hn : 1 ≤ n) (hz : ‖z‖ ≤ 1) {C : ℝ}
    (hc : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖tested (mix v w u) (w-v)‖ ≤ C) :
    ‖blockPressure n z (defect w) - blockPressure n z (defect v)‖ ≤ 4*C := by
  have ht (u) (hu : u ∈ Metric.closedBall (0:ℂ) 1) := pressure_derivative (z := z) hs h (hd hu)
  have hb (u) (hu : u ∈ Metric.closedBall (0:ℂ) 1) :
      ‖deriv (fun t => blockPressure n z (defect (mix v w t))) u‖ ≤ 4*C := by
    rw [(ht u hu).deriv]
    exact (variation_bound (h u (hd hu)) hn hz).trans
      (mul_le_mul_of_nonneg_left (hc u (by simpa using hu)) (by norm_num))
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (ht u hu).differentiableAt) hb (convex_closedBall _ _)
    (show (0:ℂ) ∈ Metric.closedBall (0:ℂ) 1 by simp)
    (show (1:ℂ) ∈ Metric.closedBall (0:ℂ) 1 by simp)
  simpa [show mix v w 0 = v by ext; simp [mix],show mix v w 1 = w by ext; simp [mix]] using hh

open Lean in
run_cmd do
  for nm in #[``pressure_derivative,``variation_bound,``pressure_comparison] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
