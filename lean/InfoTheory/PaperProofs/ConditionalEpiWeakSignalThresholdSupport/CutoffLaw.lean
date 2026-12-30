import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.EffectiveGap
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Deficits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


open scoped ContDiff
open Potential

theorem curvature_trace_positive {W : Measure E} [IsProbabilityMeasure W]
    (hq : Integrable (fun x : E => ‖x‖^2) Q) (hw : Integrable (fun x => ‖x‖^2) W)
    {V : E → ℝ} (hV : Law V Q) {A C : E →L[ℝ] E} (hA : Upper V A)
    (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0) :
    0 < LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap) := by
  by_contra! ht
  have hzero : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), scaled W Q t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    have hi := hV.signal_bound hA hw hc ht'
    rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)] at hi
    simp [scaled,le_zero_iff.mp hi]
  have hl : Tendsto (scaled W Q) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
  exact (fisher_pos hq hC hn).ne' (tendsto_nhds_unique (hV.signal_limit hA hw hc).1 hl)

theorem explicit_cutoff_law {W : Measure E} [IsProbabilityMeasure W]
    (hq : finiteLaw Q) (hp : finiteLaw P) (hw : finiteLaw W)
    {C A : E →L[ℝ] E} (hc : Moments (center W) C) (hC : C.IsPositive) (hn : C ≠ 0)
    {V : E → ℝ} (hV : Law V Q) (hcurv : Upper V A)
    {p : ℝ} (hp₁ : 2 < p) (hp₂ : p ≤ 3)
    (hM : Integrable (fun w => ‖w‖^p) (center W))
    {φ ψ : E → E} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {B₁ D₁ H₁ B₂ D₂ H₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hb₁ : ∀ x, ‖φ x‖ ≤ B₁) (hb₂ : ∀ x, ‖ψ x‖ ≤ B₂)
    (hd₁ : ∀ x, ‖fderiv ℝ φ x‖ ≤ D₁) (hd₂ : ∀ x, ‖fderiv ℝ ψ x‖ ≤ D₂)
    (hh₁ : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H₁)
    (hh₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ H₂) :
    let τ := LinearMap.trace ℝ E (C.toLinearMap.comp A.toLinearMap)
    let δ := power Q * power P *
      ((CR.objective Q C φ + CR.objective P C ψ)/finrank ℝ E) - power W * power (Q ∗ P)
    let A₁ := (rateK p B₁ D₁ H₁ + rateK p B₂ D₂ H₂) * moment (center W) p
    let A₂ := 2*(B₁*D₁+B₂*D₂)*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap)
    let t₀ := cutoff (finrank ℝ E) τ (power Q * power P) (power W * power (Q ∗ P)) A₁ A₂ p δ
    0 < A₁ → 0 < A₂ → 0 < δ →
      0 < t₀ ∧ ∀ t > 0, t ≤ t₀ → δ/4 ≤ commonGap Q P W t := by
  dsimp only
  intro h₁ h₂ hδ
  have he₁ : (rateK p B₁ D₁ H₁ + rateK p B₂ D₂ H₂) * moment (center W) p =
      rateK p B₁ D₁ H₁ * moment (center W) p + rateK p B₂ D₂ H₂ * moment (center W) p := by ring
  have he₂ : 2*(B₁*D₁+B₂*D₂)*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap) =
      2*B₁*D₁*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap) +
      2*B₂*D₂*‖C‖*√(LinearMap.trace ℝ E C.toLinearMap) := by ring
  rw [he₁] at h₁ ⊢
  rw [he₂] at h₂ ⊢
  refine positive_cutoff hq hp hw.2 (curvature_trace_positive hq.2 hw.2 hV hcurv hc hC hn)
    h₁ h₂ hp₁ (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hδ
  · convert hV.signal_bound hcurv hw.2 hc ht using 2 <;> ring
  · exact explicit_rate Q hp₁ hp₂ ht hB₁ hw.2 hM hc (hφ.differentiable (by simp))
      ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) hb₁ hd₁ hh₁
  · exact explicit_rate P hp₁ hp₂ ht hB₂ hw.2 hM hc (hψ.differentiable (by simp))
      ((hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) hb₂ hd₂ hh₂

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.curvature_trace_positive, ``Reverse.explicit_cutoff_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
