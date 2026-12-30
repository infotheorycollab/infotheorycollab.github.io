import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TightFamily

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-! Real analytic continuation retains the two marginal identities on both sides of zero. Nonnegativity is only used for short cylinders. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Set Metric
open scoped Topology

variable {W : ℂ → List Bool → ℂ} {τ c d : ℝ}

def trialLaw (W : ℂ → List Bool → ℂ) (d : ℝ) (w : List Bool) := (W d w).re

theorem right_identity {f g : ℝ → ℝ} (ht : 0 < τ)
    (hf : AnalyticOnNhd ℝ f (ball 0 τ)) (hg : AnalyticOnNhd ℝ g (ball 0 τ))
    (he : ∀ᶠ x in 𝓝[≥] (0:ℝ), f x = g x) (hd : |d| < τ) : f d = g d := by
  refine hf.eqOn_of_preconnected_of_mem_closure hg (convex_ball _ _).isPreconnected
    (mem_ball_self ht) ?_ (by simpa using hd : d ∈ ball (0:ℝ) τ)
  obtain ⟨r,hr,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp he
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr hε)
  exact ⟨x,⟨hu (show x ∈ Icc 0 r from ⟨hx.le,(lt_min_iff.mp hx').1.le⟩),hx.ne'⟩,
    by simpa [Real.dist_eq,abs_of_pos hx] using (lt_min_iff.mp hx').2⟩

theorem BenchmarkFamily.real_source (h : BenchmarkFamily W τ c) :
    ∀ᶠ x : ℝ in 𝓝[≥] (0:ℝ), ∃ Y, W x = cylinders Y := by
  obtain ⟨a,ha,he⟩ := source_exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min ha one_pos))] with x hx hb
  obtain ⟨X,hX⟩ := he x hx (lt_min_iff.mp hb).1
  exact ⟨_,h.channel x hx (lt_min_iff.mp hb).2 X hX⟩

theorem BenchmarkFamily.real_axis (h : BenchmarkFamily W τ c) (hd : |d| < τ) :
    Consistent (trialLaw W d) ∧ ∀ w, W d w = (trialLaw W d w:ℂ) := by
  have hu (w) (x : ℝ) (hx : x ∈ ball (0:ℝ) τ) :
      AnalyticAt ℂ (fun z => W z w) (x:ℂ) :=
    (h.diff w).analyticAt ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(x:ℂ)‖ < τ by simpa [Real.norm_eq_abs] using hx))
  have hr (w) : AnalyticOnNhd ℝ (fun x => trialLaw W x w) (ball 0 τ) :=
    fun x hx => (hu w x hx).re_ofReal
  have hc : ∀ᶠ x in 𝓝[≥] (0:ℝ), Consistent (trialLaw W x) := by
    filter_upwards [h.real_source] with x hx
    obtain ⟨Y,hY⟩ := hx
    rw [show trialLaw W x = Y.prob by ext w; simp [trialLaw,hY,cylinders]]
    exact Y.consistent
  constructor
  · refine ⟨right_identity h.pos (hr []) (g:=fun _ => 1) (fun _ _ => analyticAt_const)
      (hc.mono (fun _ hx => hx.1)) hd,fun w => ?_⟩
    exact ⟨right_identity h.pos (fun x hx => (hr (false::w) x hx).add (hr (true::w) x hx))
      (hr w) (hc.mono (fun _ hx => (hx.2 w).1)) hd,
      right_identity h.pos (fun x hx => (hr (w++[false]) x hx).add (hr (w++[true]) x hx))
        (hr w) (hc.mono (fun _ hx => (hx.2 w).2)) hd⟩
  intro w
  have hi : (W d w).im = 0 := by
    refine right_identity (f:=fun x => (W x w).im) (g:=fun _ => 0) h.pos
      (fun x hx => (hu w x hx).im_ofReal) (fun _ _ => analyticAt_const) ?_ hd
    filter_upwards [h.real_source] with x hx
    obtain ⟨Y,hY⟩ := hx
    simp [hY,cylinders]
  exact Complex.ext rfl hi

open Lean in
run_cmd do
  for nm in #[``right_identity,``BenchmarkFamily.real_source,``BenchmarkFamily.real_axis] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
