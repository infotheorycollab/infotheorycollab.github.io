import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Slope

/-! Uniform localization in terms of two finite block ambiguities. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
open Mask Align

variable (X : StationaryLaw) {d : ℝ}

theorem slope_error (hd : 0 ≤ d) (hu : d ≤ 1/4000) {L : ℕ} (hl : 1000 ≤ L) :
    |X.A d - (X.logEmb d (6*L) - X.logEmb d (3*L)) / (3*L)| ≤
      200*L*d*X.badMass L + 200 * exp (-(L:ℝ)/2000) := by
  have ha := abs_le.mp (X.slope_limit hd hu hl)
  have hb := abs_le.mp (X.slope_local hd hu hl)
  unfold chainError at ha hb
  have hp : 0 < (3*L:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  conv_lhs => lhs; rw [← abs_of_pos hp]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp.ne']
  have hm : 0 ≤ X.badMass L := sum_nonneg (fun _ _ => X.nonneg _)
  have he : 0 ≤ (L:ℝ) * exp (-(L:ℝ)/2000) := by positivity
  have hx : 0 ≤ (L:ℝ)^2 * d * X.badMass L := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hx,he]

open Lean in
run_cmd do
  for nm in #[``slope_error] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
