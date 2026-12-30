import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunAbel

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A zero-free neighborhood with quantitative logarithm control. Bounds are in terms of the upper and reciprocal lower envelopes of a normalized probability. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Metric

theorem log_bound {z : ℂ} {a : ℝ} (ha : 1 ≤ a)
    (hu : ‖z‖ ≤ a) (hl : 1 ≤ 2 * a * z.re) :
    ‖Complex.log z‖ ≤ (2 + π)*a := by
  have hp : 0 < a := by linarith
  have hn : 1 ≤ 2*a*‖z‖ := hl.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm z)
    (by positivity))
  have hz : 0 < ‖z‖ := by by_contra! h; nlinarith
  have hi : ‖z‖⁻¹ ≤ 2*a := by rw [inv_le_iff_one_le_mul₀ hz]; exact hn
  have hh : |log ‖z‖| ≤ 2*a := by
    apply abs_le.mpr
    have hm := log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [log_inv] at hm
    constructor <;> linarith [log_le_sub_one_of_pos hz]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re,Complex.log_im]
  nlinarith [Complex.abs_arg_le_pi z,Real.pi_pos]

variable {f : ℂ → ℂ} {x : ℂ} {r a : ℝ}

theorem local_control (hr : 0 < r) (ha : 1 ≤ a) (hd : DifferentiableOn ℂ f (ball x r))
    (hu : ∀ z ∈ ball x r, ‖f z‖ ≤ a) (hl : 1 ≤ a * (f x).re)
    (z : ℂ) (hz : z ∈ closedBall x (r/(4*a^2))) :
    z ∈ ball x r ∧ 1 ≤ 2*a*(f z).re := by
  have hp : 0 < a := by linarith
  have hh : r/(4*a^2) < r := div_lt_self hr (by nlinarith)
  have hz' : z ∈ ball x r := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hh)
  have hm : Set.MapsTo f (ball x r) (closedBall (f x) (2*a)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hu w hw,hu x (mem_ball_self hr)])
  have he := (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz').trans
    (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (by positivity))
  rw [show 2*a / r * (r/(4*a^2)) = 1/(2*a) by field_simp; ring,dist_comm,dist_eq_norm] at he
  have hb := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re,le_div_iff₀ (by positivity : (0:ℝ) < 2*a)] at hb
  exact ⟨hz',by linarith⟩

open Lean in
run_cmd do
  for nm in #[``log_bound,``local_control] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
