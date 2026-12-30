import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CurveDecay
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LiftPressure
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureComparison

/-! Exponential comparison of consecutive block pressures on the common complex disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {L : ℕ} {z : ℂ}

theorem lifted_sup (hl : 6 ≤ L) (h : 7*L ≤ n) (hz : ‖z‖ * n ≤ 7/1000000000)
    (x : Word n) : ‖lifted h z x‖ ≤ 1/1000000 := by
  have ht : ‖z‖ * L ≤ 7/1000000000 :=
    (mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ n by exact_mod_cast (show L ≤ n by omega))
      (norm_nonneg z)).trans hz
  have hd : ‖z‖ ≤ (1/100:ℝ)/L := by
    rw [le_div_iff₀ (show 0 < (L:ℝ) by positivity)]
    linarith
  refine (potential_bounds hl hd _).1.trans ?_
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < (L:ℝ) by positivity))
    (norm_nonneg z),norm_nonneg z]

theorem scale_error (hl : 1000 ≤ L) (hz : ‖z‖ ≤ (1/1000000000:ℝ)/((L:ℝ)+1)) :
    ‖finitePressure (L+1) z - finitePressure L z‖ ≤ 10^20 * exp (-(L:ℝ)/1000) := by
  let N := 7*(L+1)
  have h₁ : 7*L ≤ N := by unfold N; omega
  have h₂ : 7*(L+1) ≤ N := le_rfl
  have hx : ‖z‖ * N ≤ 7/1000000000 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < L+1)).mp hz
    unfold N
    push_cast
    linarith
  have ht : ‖z‖ * N < 7/100000000 := by linarith
  let v := lifted h₁ z
  let w := lifted h₂ z
  have hv : Small v := small_lift (by omega) h₁ ht.le
  have hw : Small w := small_lift (by omega) h₂ ht.le
  have he (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) 2) :=
    small_mix hv hw (u := u) (by simpa using hu)
  have hn : 1 ≤ N := by omega
  have hz' : ‖z‖ ≤ 1 := by
    have hh : (1:ℝ) ≤ N := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg z)]
  rw [← lift_equiv (by omega) h₂ ht,← lift_equiv (by omega) h₁ ht]
  refine le_trans (pressure_comparison Metric.isOpen_ball he
    (Metric.closedBall_subset_ball (by norm_num : (1:ℝ) < 2)) hn hz' ?_) (curve_decay hl)
  intro u hu
  have ha (x : Word N) : ‖mix v w u x‖ ≤ 1/100000 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have hu' : ‖1-u‖ ≤ 2 := by
      refine (norm_sub_le (1:ℂ) u).trans ?_
      rw [norm_one]
      linarith
    have h₃ : ‖v x‖ ≤ 1/1000000 := lifted_sup (by omega) h₁ hx x
    have h₄ : ‖w x‖ ≤ 1/1000000 := lifted_sup (by omega) h₂ hx x
    linarith [mul_le_mul_of_nonneg_right hu' (norm_nonneg (v x)),
      mul_le_mul_of_nonneg_right hu (norm_nonneg (w x))]
  exact paired_error (small_mix hv hw (by linarith : ‖u‖ < 2)) ha hl h₂ (by linarith)

open Lean in
run_cmd do
  for nm in #[``lifted_sup,``scale_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
