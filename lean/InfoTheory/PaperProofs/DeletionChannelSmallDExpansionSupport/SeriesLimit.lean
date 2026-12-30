import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ScaleModel

/-! The absolutely convergent coefficient sum is the limit of the finite-scale Taylor coefficients. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

open Filter
open scoped Topology
variable {P : ℕ → ℂ → ℂ} {E : ℝ → ℂ} {N : ℕ} {b c B : ℝ}

def scaleCoeff (P : ℕ → ℂ → ℂ) (N j : ℕ) :=
  seriesCoeff (pieces (fun k => P (N+k))) j

theorem ScaleModel.coeff_limit (h : ScaleModel P E N b c B) (j : ℕ) :
    Tendsto (fun k => coefficient (P k) j) atTop (𝓝 (scaleCoeff P N j)) := by
  let F := fun k => P (N+k)
  have ha (k) : AnalyticAt ℂ (F k) 0 := by
    apply (h.disk (N+k) (by omega)).analytic
    exact (norm_zero : ‖(0:ℂ)‖ = 0).le.trans (h.disk (N+k) (by omega)).radius.le
  have hd (k) : coefficient (pieces F (k+1)) j = coefficient (F (k+1)) j - coefficient (F k) j := by
    rw [pieces,coefficient,iteratedDeriv_fun_sub (ha _).contDiffAt (ha _).contDiffAt,mul_sub]
    rfl
  have he (r : ℕ) :
      (∑ k ∈ range (r+1), coefficient (pieces F k) j) = coefficient (P (r+N)) j := by
    rw [sum_range_succ']
    simp only [hd,sum_range_sub (fun k => coefficient (F k) j),show pieces F 0 = F 0 by rfl,sub_add_cancel]
    rw [Nat.add_comm r N]
  have hs : Tendsto (fun r => ∑ k ∈ range r, coefficient (pieces F k) j) atTop
      (𝓝 (scaleCoeff P N j)) := (h.to_pieces.coeff_summable j).of_norm.hasSum.tendsto_sum_nat
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [he] using (tendsto_add_atTop_iff_nat 1).mpr hs

open Lean in
run_cmd do
  for nm in #[``ScaleModel.coeff_limit] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
