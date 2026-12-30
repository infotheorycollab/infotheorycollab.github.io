import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainTrack

/-! Low-order coefficients of the normalizing factor when its denominator differs from one only at second order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey Filter
open Singular (coeff_add coeff_mul)
open scoped Topology

def normalizer (f : ℂ → ℂ) (z : ℂ) := (1-f z)⁻¹

theorem normalizer_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h0 : coefficient f 0 = 0) (h1 : coefficient f 1 = 0) :
    AnalyticAt ℂ (normalizer f) 0 ∧ coefficient (normalizer f) 0 = 1 ∧
    coefficient (normalizer f) 1 = 0 ∧ coefficient (normalizer f) 2 = coefficient f 2 ∧
    coefficient (normalizer f) 3 = coefficient f 3 := by
  have h : f 0 = 0 := by simpa [coefficient] using h0
  have hv : AnalyticAt ℂ (fun z => 1-f z) 0 := analyticAt_const.sub hf
  have hn : 1-f 0 ≠ 0 := by simp [h]
  have ha : AnalyticAt ℂ (normalizer f) 0 := hv.inv hn
  have he : normalizer f =ᶠ[𝓝 0] (fun _ => 1) + f*normalizer f := by
    filter_upwards [hv.continuousAt.eventually_ne hn] with z hz
    change (1-f z)⁻¹ = 1+f z*(1-f z)⁻¹
    change 1-f z ≠ 0 at hz
    field_simp
    ring
  have ht (m : ℕ) : coefficient (normalizer f) m =
      coefficient (fun _ => 1) m +
      ∑ k ∈ range (m+1), coefficient f k * coefficient (normalizer f) (m-k) := by
    rw [← coeff_mul hf ha,← coeff_add analyticAt_const (hf.mul ha),coefficient,
      he.iteratedDeriv_eq]
    rfl
  have hzero : coefficient (normalizer f) 0 = 1 := by simp [coefficient,normalizer,h]
  have hc (m : ℕ) : coefficient (fun _ => 1) (m+1) = 0 := by
    simp [coefficient,iteratedDeriv_const]
  have hone : coefficient (normalizer f) 1 = 0 := by
    simpa [hc,sum_range_succ,h0,h1] using ht 1
  refine ⟨ha,hzero,hone,?_,?_⟩
  · simpa [hc,sum_range_succ,h0,h1,hzero] using ht 2
  · simpa [hc,sum_range_succ,h0,h1,hzero,hone] using ht 3

theorem Tracks.normalized {f g : ℂ → ℂ} {r : ℂ} (h : Tracks f g 0 0 r 0 0) :
    Tracks (normalizer f) (normalizer g) 1 0 r 0 0 := by
  obtain ⟨ha,hz,hu,hr,ht⟩ := normalizer_coeff h.left h.f0 h.f1
  obtain ⟨hb,hw,hv,hs,he⟩ := normalizer_coeff h.right h.g0 h.g1
  exact ⟨ha,hb,hz,hw,hu,hv,hr.trans h.f2,hs.trans h.g2,by rw [ht,he,h.diff]⟩

open Lean in
run_cmd do
  for nm in #[``normalizer_coeff,``Tracks.normalized] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
