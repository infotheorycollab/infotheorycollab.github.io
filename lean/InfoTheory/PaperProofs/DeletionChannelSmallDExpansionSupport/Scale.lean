import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Uniform scalar estimates on the disk of radius 1/(100 L). -/
noncomputable section
open Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {L : ℕ} {d : ℂ}

def tilt (d : ℂ) := -d/(1-d)

theorem disk_small (hl : 6 ≤ L) (hd : ‖d‖ ≤ (1/100 : ℝ)/L) :
    ‖d‖ * L ≤ 1/100 ∧ ‖d‖ ≤ 1/100 ∧ 1/2 ≤ ‖1-d‖ ∧ ‖tilt d‖ ≤ 2 * ‖d‖ := by
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < L)).mp hd
  have hx : ‖d‖ ≤ 1/100 := by nlinarith [norm_nonneg d]
  have hu : 1/2 ≤ ‖1-d‖ := by
    have hh := norm_add_le (1-d) d
    rw [sub_add_cancel, norm_one] at hh
    linarith
  refine ⟨h,hx,hu,?_⟩
  rw [tilt, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg d]

theorem disk_power (hd : ‖d‖ * L ≤ 1/100) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ 1 + 12 * ‖d‖) :
    x^(6*L-1) ≤ 3 := by
  have he : 1 + 12 * ‖d‖ ≤ exp (12 * ‖d‖) := by linarith [add_one_le_exp (12 * ‖d‖)]
  calc
    _ ≤ exp (12 * ‖d‖) ^ (6*L-1) := pow_le_pow_left₀ hx (hu.trans he) _
    _ ≤ exp (12 * ‖d‖) ^ (6*L) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg d]) (Nat.sub_le _ _)
    _ ≤ exp 1 := by
      rw [← exp_nat_mul]
      apply exp_le_exp.mpr
      push_cast
      linarith
    _ ≤ 3 := exp_one_lt_three.le

theorem gap_factor (hl : 6 ≤ L) (hd : ‖d‖ ≤ (1/100 : ℝ)/L) :
    2 * ‖tilt d‖ < 1 ∧ (‖1-tilt d‖ / (1-2*‖tilt d‖))^(6*L-1) ≤ 3 := by
  obtain ⟨h,hx,_,ht⟩ := disk_small hl hd
  have hp : 0 < 1-2*‖tilt d‖ := by linarith
  refine ⟨by linarith, disk_power h (by positivity) ?_⟩
  have hv := norm_sub_le (1:ℂ) (tilt d)
  rw [norm_one] at hv
  refine le_trans (b := 1 + 6 * ‖tilt d‖) ?_ (by linarith)
  rw [div_le_iff₀ hp]
  nlinarith [norm_nonneg (tilt d)]

theorem log_scale (hl : 6 ≤ L) : log (6*L) ≤ 2 * log L := by
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  rw [log_mul (by norm_num) (by positivity : (L:ℝ) ≠ 0)]
  linarith [log_le_log (by norm_num) hl']

open Lean in
run_cmd do
  for nm in #[``disk_small, ``disk_power, ``gap_factor, ``log_scale] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
