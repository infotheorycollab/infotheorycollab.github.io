import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScaleModel
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.InterScale

/-! The actual deletion pressures satisfy the joint real and complex approximation hypotheses with a single set of constants. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

open Spectral

theorem pressure_model :
    ∃ b c B : ℝ, ScaleModel finitePressure (fun x => excess x) 1000 b c B := by
  obtain ⟨b,c,C,hb,hc,hC,hs⟩ := pressure_disk
  let β := min b (1/1000000000:ℝ)
  let γ := min c (1/1000:ℝ)
  let D := max C (10^20:ℝ)
  have hβ : 0 < β := by unfold β; positivity
  have hγ : 0 < γ := by unfold γ; positivity
  have hD : 4 ≤ D := le_trans (by norm_num) (le_max_right _ (10^20:ℝ))
  have ht {L : ℕ} : β/L ≤ b/L :=
    div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  refine ⟨β,γ,D,by norm_num,hβ,hγ,hD,?_,?_,?_,?_⟩
  · intro L hl
    obtain ⟨ha,_,hv,_⟩ := hs L hl
    exact ⟨by positivity,by norm_num,fun z hz => ha z (le_trans hz ht),
      fun z hz => hv z (hz.trans ht)⟩
  · exact fun L hl => (hs L hl).2.1
  · intro L hl z hz
    refine (scale_error hl (hz.trans (div_le_div_of_nonneg_right
      (min_le_right _ _) (by positivity)))).trans ?_
    refine mul_le_mul (le_max_right _ _) (exp_le_exp.mpr ?_) (exp_pos _).le (by linarith)
    have hh := mul_le_mul_of_nonneg_right (show γ ≤ 1/1000 from min_le_right _ _)
      (Nat.cast_nonneg (α := ℝ) L)
    linarith
  · intro L hl x hx hu
    have hL : (1000:ℝ) ≤ L := by exact_mod_cast hl
    have hg : 0 ≤ log L := log_nonneg (by linarith)
    refine ((hs L hl).2.2.2 x hx (hu.trans (div_le_div_of_nonneg_right
      (min_le_left _ _) (by positivity)))).trans ?_
    exact mul_le_mul (le_max_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg L)))
      (exp_pos _).le (by linarith)

open Lean in
run_cmd do
  for nm in #[``pressure_model] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
