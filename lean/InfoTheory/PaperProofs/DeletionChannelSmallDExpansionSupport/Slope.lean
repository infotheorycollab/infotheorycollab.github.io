import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateGap
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Horizon
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Absorb

/-! Compare both the limiting and local slopes to the same two-block increment. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

def increment (d : ℝ) (L : ℕ) := X.logEmb d (2*L) - X.logEmb d L

theorem slope_limit (hd : 0 ≤ d) (hu : d ≤ 1/4000) {L : ℕ} (hl : 1000 ≤ L) :
    |L * X.A d - X.increment d L| ≤ L * X.chainError d L + 4 * L * exp (-(L:ℝ)/2000) := by
  have hh : d < 1 := by linarith
  have hg := abs_le.mp (X.dyadic_gap hd hh hl)
  have hf := abs_le.mp (X.affine_estimate hd hu hl (q := 2^L) (show 0 < (2:ℕ)^L by positivity) le_rfl)
  push_cast at hf
  have he : (1:ℝ) ≤ 2^L * exp (-(L:ℝ)/2000) := by
    have ht := tail_exp L
    have hi : exp (-(L:ℝ)/8) ≤ exp (-(L:ℝ)/2000) := exp_le_exp.mpr (by linarith)
    rw [mul_comm,← div_le_iff₀ (by positivity : (0:ℝ) < 2^L)]
    simp only [div_eq_mul_inv] at ht hi ⊢
    linarith
  have hb (n) : X.logEmb d n ≤ n := by
    have := X.logEmb_le hd hh.le n
    exact this.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have hk := hb (2*L)
  push_cast at hk
  have hL := X.logEmb_nonneg hd hh L
  have ht := X.logEmb_nonneg hd hh (2*L)
  have hi := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg L)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^L)
  conv_lhs => lhs; rw [← abs_of_pos (by positivity : (0:ℝ) < 2^L)]
  unfold increment
  rw [← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [hf.1,hf.2,hg.1,hg.2,hL,hk,ht,hb L,hi]

theorem slope_local (hd : 0 ≤ d) (hu : d ≤ 1/4000) {L : ℕ} (hl : 1000 ≤ L) :
    |X.logEmb d (6*L) - X.logEmb d (3*L) - 3 * X.increment d L| ≤ 9 * L * X.chainError d L := by
  have ht : L < 2^L := Nat.lt_two_pow_self
  have h6 := abs_le.mp (X.affine_estimate hd hu hl (q := 6) (by decide) (by omega))
  have h3 := abs_le.mp (X.affine_estimate hd hu hl (q := 3) (by decide) (by omega))
  push_cast at h6 h3
  unfold increment
  apply abs_le.mpr
  constructor <;> linarith only [h6.1,h6.2,h3.1,h3.2]

open Lean in
run_cmd do
  for nm in #[``slope_limit,``slope_local] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
