import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputRatio
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PathWindow
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.KLRegularity

/-! Real and complex envelopes on the same interval yield finite-order regularity for the actual divergence. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Metric Filter
open Set hiding center
open scoped Topology

variable {T : ℂ → ℂ} {t : ℝ → ℝ} {δ L b B : ℝ}

theorem regularity (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (ha : AnalyticAt ℂ T 0) (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ))
    (J : ℕ) : ∃ r K L ε : ℝ, 0 < r ∧ KLBounds (ratio T) (Icc 0 r) J K L ε := by
  obtain ⟨L,hL,hU,hJ⟩ := choose_base J
  have hpL : 0 < L := by linarith
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  obtain ⟨a,b,hs⟩ := disk_exists ha hz (by rw [lt_div_iff₀ hpL]; linarith : 1 < 2/L)
    (by rw [div_lt_iff₀ hpL]; linarith)
  obtain ⟨δ,hd⟩ := hs.shrink center
  obtain ⟨r,hr,hw⟩ := window_exists ht hb hp hm hL hd.rad
  let K := max 2 (2*size center b)
  have hk : 2 ≤ K := le_max_left _ _
  have he (x) (hx : x ∈ Icc (0:ℝ) r) : ball (x:ℂ) (δ/2) ⊆ region δ := by
    intro z h
    change ‖z‖ < δ
    have hx' : ‖(x:ℂ)‖ < δ/2 := by simpa [abs_of_nonneg hx.1] using (hw x hx).near
    have hu := mem_ball_iff_norm.mp h
    have hn := norm_add_le (z-x) (x:ℂ)
    rw [sub_add_cancel] at hn
    linarith
  refine ⟨r,K,L,δ/2,hr,by linarith,hL.le,half_pos hd.rad,hJ,?_,?_,?_⟩
  · exact fun n x hx => ((hd.analytic_output n).mono (he x hx)).mul_const _
  · exact fun n x hx z hz => hd.ratio_upper (le_max_right _ _) hL.le n z (he x hx hz)
  intro n x hx
  have hw' := hw x hx
  obtain ⟨X,p,μ,hp',_,hh⟩ := hw'.real_source
  obtain ⟨q,ν,hq⟩ := hh.output hw'.lo hw'.hi
  exact ratio_lower hw'.match_t hp' hw'.nonneg hw'.small hh hw'.lo hw'.hi hq hk hL.le hw'.lower n

open Lean in
run_cmd do
  for nm in #[``regularity] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
