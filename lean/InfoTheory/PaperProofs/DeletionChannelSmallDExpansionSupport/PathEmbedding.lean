import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.JointTheorem
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealPath

/-! A single scalar analytic germ agrees with the embedding term along the prescribed real analytic path for every sufficiently small exit probability. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Set
open scoped Topology

variable {T : ℂ → ℂ} {t : ℝ → ℝ}

theorem path_embedding (ha : AnalyticAt ℂ T 0) (hz : T 0 = 0)
    (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧
      ∀ᶠ x : ℝ in 𝓝[≥] 0, ∀ X, Source (t x) X → A x = (X.A x:ℂ) := by
  obtain ⟨τ,W,hw,_,hd,_,_,he⟩ := joint_embedding
  have hh : ∀ᶠ z : ℂ in 𝓝 0, ‖T z‖ < τ :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (by simpa [hz] using hw.rad))
  have hv : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1/10000 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  refine ⟨fun z => extension W (T z,z),?_,?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hh,hv,ha.eventually_analyticAt] with z ht hu hs
    have h : (T z,z) ∈ domain τ := ⟨ht,hu⟩
    exact (hd.differentiableAt ((open_domain _).mem_nhds h)).comp (f := fun w => (T w,w)) z
      (hs.differentiableAt.prodMk differentiableAt_id)
  have ho : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt _ (Ici (0:ℝ)) 0).tendsto
  filter_upwards [self_mem_nhdsWithin,ho.eventually hh,ho.eventually hv,
    hm.filter_mono nhdsWithin_le_nhds] with x hx ht hu hm' X hX
  rw [hm'] at ht ⊢
  exact he _ _ ht hx (by simpa [abs_of_nonneg (show 0 ≤ x from hx)] using hu) X hX

open Lean in
run_cmd do
  for nm in #[``path_embedding] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
