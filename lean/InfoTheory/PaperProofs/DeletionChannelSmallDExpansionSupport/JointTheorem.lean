import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SelectFamily

/-! Joint holomorphy and exponentially small summands for the actual stationary affine-renewal family, including local existence of inputs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

theorem joint_embedding :
    ∃ τ : ℝ, ∃ W, Family W τ 18 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∃ X, Source t X) ∧
      DifferentiableOn ℂ (extension W) (domain τ) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ z ∈ domain τ, ‖term (W z.1) z.2 n‖ ≤ majorant 18 n) ∧
      (∀ t : ℝ, ∀ X, Source t X → W t = cylinders X) ∧
      (∀ t d : ℝ, ‖(t:ℂ)‖ < τ → 0 ≤ d → d < 1/10000 → ∀ X, Source t X →
        extension W (t,d) = (X.A d:ℂ)) := by
  obtain ⟨r,hr,h⟩ := affine_envelope center
  obtain ⟨τ,W,hW,he⟩ := h.select hr (affine_zero center)
  have hx (t : ℝ) (X) (ht : Source t X) : W t = cylinders X := by
    obtain ⟨p,μ,hm,_,hx⟩ := ht
    exact he t p X μ hm hx
  exact ⟨τ,W,hW,source_exists,hW.holomorphic,
    fun n hn z hz => term_bound hW.nonneg (hW.bound _ hz.1) hz.2.le hn,hx,
    fun t d ht hd hu X hs => hW.value ht hd hu (hx t X hs)⟩

open Lean in
run_cmd do
  for nm in #[``joint_embedding] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
