import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainRatioJets
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainLog

/-! Remove the linear variation of output mass from each entropy coefficient. The adjusted terms through fourth order depend only on output coefficients through degree three. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey
open Singular (coeff_mul)

def adjusted (f : ℂ → ℂ) (m : ℕ) :=
  coefficient (f*(Complex.log ∘ f)) m - coefficient f m

theorem adjusted_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hz : f 0 = 1) :
    adjusted f 1 = 0 ∧
    adjusted f 2 = (coefficient f 1)^2/2 ∧
    adjusted f 3 = coefficient f 1*coefficient f 2 - (coefficient f 1)^3/6 ∧
    adjusted f 4 = coefficient f 1*coefficient f 3 + (coefficient f 2)^2/2
      -(coefficient f 1)^2*coefficient f 2/2 + (coefficient f 1)^4/12 := by
  have hl : AnalyticAt ℂ (Complex.log ∘ f) 0 := hf.clog (by simp [hz])
  have hc : coefficient f 0 = 1 := by simp [coefficient,hz]
  obtain ⟨h0,h1,h2,h3,h4⟩ := log_coeff hf hz
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [adjusted,coeff_mul hf hl,sum_range_succ,sum_range_zero,Nat.reduceSub,
      hc,h0,h1,h2,h3,h4] <;> ring

theorem adjusted_ratio (a : Direction) (n : ℕ) :
    adjusted (ratio a n) 1 = 0 ∧
    adjusted (ratio a n) 2 = (Z n)^2/2 ∧
    adjusted (ratio a n) 3 = Z n*(H a n+B Z n)-(Z n)^3/6 ∧
    adjusted (ratio a n) 4 = Z n*coefficient (ratio a n) 3 + (H a n+B Z n)^2/2
      -(Z n)^2*(H a n+B Z n)/2 + (Z n)^4/12 := by
  simpa only [ratio_first,ratio_second] using
    adjusted_coeff (output_track a a n).left (ratio_zero a n)

theorem adjusted_difference (a b : Direction) (n : ℕ) :
    adjusted (ratio a n) 4-adjusted (ratio b n) 4 =
      Z n*B (Δ a b) n + Δ a b n*(B Z n-(Z n)^2/2)
      + ((H a n)^2-(H b n)^2)/2 := by
  rw [(adjusted_ratio a n).2.2.2,(adjusted_ratio b n).2.2.2]
  have ht := ratio_third_difference a b n
  rw [← ht,Δ]
  ring

open Lean in
run_cmd do
  for nm in #[``adjusted_coeff,``adjusted_ratio,``adjusted_difference] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
