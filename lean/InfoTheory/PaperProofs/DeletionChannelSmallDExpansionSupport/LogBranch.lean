import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticProduct
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LogKernel

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Normalized Taylor coefficients of the model logarithmic branch at unit negative distance. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Gevrey Filter
open scoped Topology

def branch (z : ℂ) := (z+1)*Complex.log (z+1)

theorem branch_analytic : AnalyticAt ℂ branch 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z+1) 0 := analyticAt_id.add analyticAt_const
  exact ha.mul (ha.clog (by simp))

theorem branch_deriv :
    deriv branch =ᶠ[𝓝 0] (fun z => 1+Complex.log (z+1)) := by
  have hs : ∀ᶠ z : ℂ in 𝓝 0, z+1 ∈ Complex.slitPlane :=
    (continuousAt_id.add_const (1:ℂ)).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [hs] with z hz
  have hh := (hasDerivAt_id' z).add_const (1:ℂ)
  have ht := hh.mul ((Complex.hasDerivAt_log hz).comp z hh)
  change deriv ((fun z : ℂ => z+1) * (Complex.log ∘ (fun z => z+1))) z = _
  rw [ht.deriv]
  simp [Complex.slitPlane_ne_zero hz,add_comm]

theorem branch_coeff (m : ℕ) :
    coefficient branch m = (-1:ℂ)^m * (logKernel m:ℂ) := by
  rcases m with _|m
  · simp [coefficient,branch,kernel_zero]
  rw [coefficient,iteratedDeriv_succ',branch_deriv.iteratedDeriv_eq]
  rcases m with _|m
  · norm_num [logKernel]
  rw [iteratedDeriv_const_add (by omega),iteratedDeriv_comp_add_const]
  simp only [zero_add,
    iteratedDeriv_succ_log Complex.one_mem_slitPlane]
  simp only [one_zpow,mul_one,Nat.factorial_succ,logKernel,ite_eq_right (by omega : m+1+1 ≠ 0),
    ite_eq_right (by omega : m+1+1 ≠ 1),pow_succ]
  push_cast
  have hm : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hh : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : m+1 ≠ 0)
  have ht : (m:ℂ)+1+1 ≠ 0 := by exact_mod_cast (by omega : m+1+1 ≠ 0)
  rw [add_sub_cancel_right]
  field_simp

open Lean in
run_cmd do
  for nm in #[``branch_analytic,``branch_deriv,``branch_coeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
