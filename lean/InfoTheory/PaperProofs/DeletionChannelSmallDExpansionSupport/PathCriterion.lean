import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RatioWindow
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RateJet

/-! The right Taylor coefficients of the actual path have the required signs and growth once the output ratios satisfy the uniform approximation. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter
open scoped Topology

variable {T A : ℂ → ℂ} {t : ℝ → ℝ} {B : ℝ}

def signedPath (T A : ℂ → ℂ) (m : ℕ) := (-1:ℝ)^(m+1) * rightCoeff (pathExcess T A) m

theorem path_growth (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (ha : AnalyticAt ℂ T 0) (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ))
    (he : AnalyticAt ℂ A 0) (h : RatioLimit T B) :
    (∀ᶠ m in atTop, 0 < signedPath T A m) ∧
      Tendsto (normalizedRoot (signedPath T A)) atTop (𝓝 (B/(exp 1*log 2))) := by
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  have hg : AffineLimit (byLength (ratio T)) B := by
    refine ⟨hp,?_,fun ε hε => ?_⟩
    · filter_upwards [ratio_window hp ha hz hm h,eventually_ge_atTop (1:ℕ)] with k hk hu
      cases k with
      | zero => omega
      | succ k => exact hk
    filter_upwards [h ε hε,eventually_ge_atTop (1:ℕ)] with k hk hu
    cases k with
    | zero => omega
    | succ k => exact hk
  have hf : ∀ k, AnalyticAt ℂ (byLength (ratio T) k) 0 := by
    rintro (_|k)
    · exact analyticAt_const
    exact (ratio_germ ha hz).self_of_nhds k
  have hu : ∀ k, byLength (ratio T) k 0 = 1 := by
    rintro (_|k)
    · rfl
    exact ratio_zero hz k
  have hw : weightPath T 0 = (((log 2)⁻¹ * (1/2):ℝ):ℂ) := by
    simp [weightPath,factor_zero hz]
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  rw [show signedPath T A = signedSeries (weightPath T) (analyticPart A) (byLength (ratio T))
    from (funext (path_signed ht hb hp ha hm he)).symm]
  exact hg.growth hf hu (weightPath_analytic hz ha) hw (by positivity) (part_analytic he)

open Lean in
run_cmd do
  for nm in #[``path_growth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
