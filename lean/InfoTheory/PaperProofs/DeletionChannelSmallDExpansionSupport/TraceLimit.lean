import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceScale

/-! Passage to rates and the first assertion of Proposition 1. -/
noncomputable section
open Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
variable (X : StationaryLaw) {d : ℝ}

theorem trace_entropy_limit (hd : 0 ≤ d) (hu : d < 1) :
    Tendsto (fun n => X.traceH d n / n) atTop (𝓝 ((1-d)*(X.thinned hd hu).rate)) := by
  let Y := X.thinned hd hu
  obtain ⟨hm,hf⟩ := cutoff_limits hu
  have hl : Tendsto (fun n : ℕ => Y.H (cutoff d n) / n) atTop (𝓝 ((1-d)*Y.rate)) := by
    refine (hf.mul (Y.rate_limit.comp hm)).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply]
    have : (cutoff d n : ℝ) ≠ 0 := by positivity
    field_simp
  have hc := ((X.short_limit hd hu).mul hf).mul_const (log 2)
  have hlow := hl.sub (hc.add (length_cost_limit 0))
  have hhigh := (hl.add (length_cost_limit 1)).add
    ((((tendsto_const_nhds (x := 1-d)).sub hf).mul_const (log 2)).add hc)
  simp only [zero_mul,add_zero,sub_self,sub_zero,pow_zero,pow_one] at hlow hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := X.trace_lower hd hu n (cutoff d n)
    change Y.H _ ≤ _ at h
    have : (0:ℝ) < n := by positivity
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := X.trace_upper hd hu n (cutoff d n)
    unfold Y
    have : (0:ℝ) < n := by positivity
    field_simp
    linarith

theorem stationary_information (hd : 0 ≤ d) (hu : d < 1) :
    ∃ I : ℝ, Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
      (I - 1 + binaryEntropy d) * log 2 =
        (1-d) * (X.thinned hd hu).rate + X.A d - log 2 := by
  refine ⟨_,X.rate_of_trace_limit hd hu.le (X.trace_entropy_limit hd hu),?_⟩
  have : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp
  ring

open Lean in
run_cmd do
  for nm in #[``trace_entropy_limit,``stationary_information] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
