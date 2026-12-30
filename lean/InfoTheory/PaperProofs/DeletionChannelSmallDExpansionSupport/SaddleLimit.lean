import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleLower
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SaddleUpper

/-! A sharp saddle limit for every nonnegative sequence with w_k/(k log k) tending to a positive constant. Initial zero terms permit any fixed lower cutoff. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {w : ℕ → ℝ} {b c : ℝ}

theorem tilt_parameters (hb : 0 < b) (hc : b*(exp (-1)/log 2) < c) :
    ∃ a B : ℝ, 0 < a ∧ a < log 2 ∧ b < B ∧ B*(exp (-1)/a) < c := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hc' := (by positivity : 0 < b*(exp (-1)/log 2)).trans hc
  rw [← mul_div_assoc,div_lt_iff₀ hp,mul_comm c] at hc
  obtain ⟨a,ha,hu⟩ := exists_between ((div_lt_iff₀ hc').mpr hc)
  have ha' := (by positivity : 0 < b*exp (-1)/c).trans ha
  rw [div_lt_iff₀ hc',mul_comm a] at ha
  obtain ⟨B,hB,hv⟩ := exists_between ((lt_div_iff₀ (exp_pos _)).mpr ha)
  exact ⟨a,B,ha',hu,hB,by rw [← mul_div_assoc,div_lt_iff₀ ha']; exact (lt_div_iff₀ (exp_pos _)).mp hv⟩

theorem saddle (h : RegularWeight w b) :
    Tendsto (momentRoot w) atTop (𝓝 (b/(exp 1*log 2))) := by
  rw [show b/(exp 1*log 2) = b*(exp (-1)/log 2) by rw [exp_neg]; ring]
  refine tendsto_order.mpr ⟨fun _ hc => h.lower hc,?_⟩
  intro c hc
  obtain ⟨a,B,ha,hu,hb,hh⟩ := tilt_parameters h.pos hc
  exact h.upper ha hu hb hh

open Lean in
run_cmd do
  for nm in #[``tilt_parameters,``saddle] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
