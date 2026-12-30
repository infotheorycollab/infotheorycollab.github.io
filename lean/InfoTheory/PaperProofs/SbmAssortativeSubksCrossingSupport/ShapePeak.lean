import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeSlope
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.PeakOrder
/-! Strict improvement over the single-edge KL slope in the path limit. -/
open Real Set Filter Topology MeasureTheory
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

theorem peak_gamma_lt {q : ℕ} (hq : 3 ≤ q) : peakR q 0 (gamma q) < 1/2 := by
  have g := zero_lt_one.trans (gamma_bounds hq).1
  obtain ⟨x,hx,e⟩ := peak_attained hq le_rfl g
  have ident (v : ℝ) :
      exp (-v) * exp (-gamma q * (v / gamma q)) = exp (-2*v) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have h₁ := expPay_int hq le_rfl g hx
  have h₂ := integrableOn_exp_mul_Ioi (show (-2:ℝ) < 0 by norm_num) 0
  rw [← e,meanR]
  calc
    _ < ∫ v : ℝ in Ioi 0, exp (-2*v) := by
      apply tail_strict h₁ h₂
      · intro v hv
        rw [← ident]
        exact mul_le_mul_of_nonneg_left (R_exp_le hq (div_nonneg hv.le g.le) hx)
          (exp_pos _).le
      · filter_upwards [(tendsto_id.atTop_div_const g).eventually
          (R_exp_eventually_lt hq hx)] with v hv
        rw [← ident]
        exact mul_lt_mul_of_pos_left hv (exp_pos _)
    _ = _ := by rw [integral_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0)]; norm_num

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for ax in ← Lean.collectAxioms ``peak_gamma_lt do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
