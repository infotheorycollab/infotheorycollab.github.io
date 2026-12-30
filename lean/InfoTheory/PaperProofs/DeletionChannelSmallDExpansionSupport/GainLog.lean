import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GainTrack
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LogBranch

/-! Logarithm coefficients for a normalized analytic series follow from multiplying its logarithmic derivative by the series. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
open Renewal
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Gevrey Filter
open Singular (coeff_mul)
open scoped Topology

theorem deriv_coeff (f : ℂ → ℂ) (m : ℕ) :
    coefficient (deriv f) m = (m+1:ℂ)*coefficient f (m+1) := by
  rw [coefficient,coefficient,iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  have h : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : m+1 ≠ 0)
  have ht : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem log_relation {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hz : f 0 = 1) (m : ℕ) :
    (m+1:ℂ)*coefficient f (m+1) = ∑ i ∈ range (m+1), coefficient f i *
      ((m-i+1:ℕ) * coefficient (Complex.log ∘ f) (m-i+1)) := by
  have hs : ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ Complex.slitPlane :=
    hf.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have he : deriv f =ᶠ[𝓝 0] f * deriv (Complex.log ∘ f) := by
    filter_upwards [hs,hf.eventually_analyticAt] with z h ha
    rw [Pi.mul_apply,((Complex.hasDerivAt_log h).comp z ha.differentiableAt.hasDerivAt).deriv]
    have hn := Complex.slitPlane_ne_zero h
    field_simp
  have hl : AnalyticAt ℂ (Complex.log ∘ f) 0 := hf.clog (by simp [hz])
  have hh : coefficient (deriv f) m = coefficient (f*deriv (Complex.log ∘ f)) m := by
    rw [coefficient,coefficient,he.iteratedDeriv_eq]
  rw [← deriv_coeff,hh,coeff_mul hf hl.deriv]
  simp only [deriv_coeff,Nat.cast_add,Nat.cast_one]

theorem log_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hz : f 0 = 1) :
    coefficient (Complex.log ∘ f) 0 = 0 ∧
    coefficient (Complex.log ∘ f) 1 = coefficient f 1 ∧
    coefficient (Complex.log ∘ f) 2 = coefficient f 2 - (coefficient f 1)^2/2 ∧
    coefficient (Complex.log ∘ f) 3 = coefficient f 3 - coefficient f 1*coefficient f 2
      + (coefficient f 1)^3/3 ∧
    coefficient (Complex.log ∘ f) 4 = coefficient f 4 - coefficient f 1*coefficient f 3
      -(coefficient f 2)^2/2 + (coefficient f 1)^2*coefficient f 2 - (coefficient f 1)^4/4 := by
  have h0 : coefficient f 0 = 1 := by simp [coefficient,hz]
  have h1 := log_relation hf hz 0
  have h2 := log_relation hf hz 1
  have h3 := log_relation hf hz 2
  have h4 := log_relation hf hz 3
  norm_num [sum_range_succ,h0] at h1 h2 h3 h4
  rw [← h1] at h2 h3 h4
  have he : coefficient (Complex.log ∘ f) 2 = coefficient f 2 - (coefficient f 1)^2/2 := by
    linear_combination -h2/2
  rw [he] at h3 h4
  have ht : coefficient (Complex.log ∘ f) 3 = coefficient f 3 - coefficient f 1*coefficient f 2
      + (coefficient f 1)^3/3 := by linear_combination -h3/3
  rw [ht] at h4
  exact ⟨by simp [coefficient,hz],h1.symm,he,ht,by linear_combination -h4/4⟩

open Lean in
run_cmd do
  for nm in #[``deriv_coeff,``log_relation,``log_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gain
end
