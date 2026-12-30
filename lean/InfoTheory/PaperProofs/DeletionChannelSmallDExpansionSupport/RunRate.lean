import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunLimit
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Variational

/-! Stationary renewal entropy rate and the channel rate identity conditional on the output cylinder factorization. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

open Filter
open scoped Topology
variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

theorem Residual.rate (h : Residual X p μ) : X.rate = p.entropy/μ := by
  have hl := increment_limit h
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · obtain ⟨b,hb,hu⟩ := exists_between ht
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds hu))
    have hneg : Tendsto (fun n => -X.H n / n) atTop (𝓝 (-X.rate)) := by
      simpa only [neg_div] using X.rate_limit.neg
    apply (not_le.mpr (neg_lt_neg hb))
    apply rate_step hneg (n := 1) (M := M) (by decide)
    intro n hm
    have he : b < X.H (n+1) - X.H n := hM n hm
    push_cast
    linarith
  · obtain ⟨b,hb,hu⟩ := exists_between ht
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hb))
    apply (not_le.mpr hu)
    apply rate_step X.rate_limit (n := 1) (M := M) (by decide)
    intro n hm
    have he : X.H (n+1) - X.H n < b := hM n hm
    push_cast
    linarith

theorem output_rate {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
    (h : Residual (X.thinned hd hu) p μ) :
    stationaryExcess hd hu X = -d*log 2 + X.A d - (1-d)/μ*p.divergence := by
  have hp := h.pos
  rw [stationaryExcess,h.rate,p.divergence_eq h.mean]
  field_simp
  ring

open Lean in
run_cmd do
  for nm in #[``Residual.rate,``output_rate] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
