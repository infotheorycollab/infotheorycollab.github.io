import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealTerm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.HolomorphicSum
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateStep

/-! Identify the holomorphic series with the log embedding rate by telescoping its second differences and using the existing rate limit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Filter
open scoped Topology

theorem step_limit {u : ℕ → ℝ} {r s : ℝ}
    (hr : Tendsto (fun n => u n / n) atTop (𝓝 r))
    (hs : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 s)) : r = s := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · obtain ⟨b,hb,hu⟩ := exists_between ht
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hs.eventually (lt_mem_nhds hu))
    have hneg : Tendsto (fun n => -u n / n) atTop (𝓝 (-r)) := by
      simpa only [neg_div] using hr.neg
    apply (not_le.mpr (neg_lt_neg hb))
    apply rate_step hneg (n := 1) (M := M) (by decide)
    intro n hm
    have he : b < u (n+1) - u n := hM n hm
    push_cast
    linarith
  · obtain ⟨b,hb,hu⟩ := exists_between ht
    obtain ⟨M,hM⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds hb))
    apply (not_le.mpr hu)
    apply rate_step hr (n := 1) (M := M) (by decide)
    intro n hm
    have he : u (n+1) - u n < b := hM n hm
    push_cast
    linarith

theorem Family.value {W : ℂ → List Bool → ℂ} {τ B : ℝ} (h : Family W τ B)
    {t d : ℝ} (ht : ‖(t:ℂ)‖ < τ) (hd : 0 ≤ d) (hu : d < 1/10000)
    {X : StationaryLaw} (hx : W t = cylinders X) :
    extension W (t,d) = (X.A d:ℂ) := by
  have hz : ‖(d:ℂ)‖ ≤ 1/10000 := by simpa [abs_of_nonneg hd] using hu.le
  have hs : Summable (fun k : ℕ => term (W t) d (k+2)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => term_bound h.nonneg (h.bound _ ht) hz (by omega : 2 ≤ k+2))
      (majorant_sum B))
  have he (n : ℕ) : (∑ k ∈ range n, term (W t) d (k+2)) =
      ((X.logEmb d (n+1) - X.logEmb d n : ℝ):ℂ) := by
    rw [hx]
    simp_rw [real_term,← Complex.ofReal_sum]
    rw [sum_range_sub (fun k => X.logEmb d (k+1) - X.logEmb d k)]
    have he0 : X.logEmb d (0+1) - X.logEmb d 0 = 0 := first_increment X d
    rw [he0,sub_zero]
  have hh := hs.hasSum.tendsto_sum_nat
  simp only [he] at hh
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hh
  simp only [Function.comp_def,Complex.ofReal_re] at hr
  have hl := step_limit (X.embedding_limit hd (by linarith)) hr
  exact (tendsto_nhds_unique hh ((Complex.continuous_ofReal.tendsto _).comp
    (show Tendsto (fun n => X.logEmb d (n+1) - X.logEmb d n) atTop (𝓝 (X.A d)) by
      rw [hl]; exact hr)))

open Lean in
run_cmd do
  for nm in #[``step_limit,``Family.value] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
