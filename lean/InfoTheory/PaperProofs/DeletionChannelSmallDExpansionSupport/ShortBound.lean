import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchTransfer

/-! Any fixed finite collection of analytic terms contributes at most an exponentially growing Taylor remainder in the order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Filter Gevrey
open scoped Topology

theorem analytic_bound {F : ℂ → ℂ} (h : AnalyticAt ℂ F 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → |signedCoeff F m| ≤ K^m := by
  let C := ‖F 0‖+1
  have hc : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  have hp := zero_lt_one.trans_le hc
  have hh : ∀ᶠ z : ℂ in 𝓝 0, ‖F z‖ < C := h.continuousAt.norm.eventually
    (gt_mem_nhds (by unfold C; linarith))
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.eventually_analyticAt.and hh)
  have hu (z : ℂ) (hz : ‖z‖ ≤ r) := he (show z ∈ Metric.closedBall (0:ℂ) r by simpa using hz)
  have hd : DiskBound F r C := ⟨hr,hp.le,fun z hz => (hu z hz).1,fun z hz => (hu z hz).2.le⟩
  refine ⟨C/r,by positivity,fun m hm => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,div_pow]
  exact (hd.cauchy m).trans (div_le_div_of_nonneg_right
    ((pow_one C).symm.le.trans (pow_le_pow_right₀ hc hm)) (by positivity))

theorem short_bound {A : ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
    (ha : AnalyticAt ℂ A 0) (hq : ∀ k, AnalyticAt ℂ (Q k) 0) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
      |(∑ k ∈ range N, signedCoeff (Q k) m) - signedCoeff A m| ≤ K^m := by
  induction N with
  | zero =>
    obtain ⟨K,hK,he⟩ := analytic_bound ha
    exact ⟨K,hK,fun m hm => by simpa using he m hm⟩
  | succ n ih =>
    obtain ⟨K,hK,he⟩ := ih
    obtain ⟨L,hL,hl⟩ := analytic_bound (hq n)
    refine ⟨K+L,by positivity,fun m hm => ?_⟩
    rw [sum_range_succ,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (he m hm) (hl m hm)).trans
      (pow_add_pow_le hK.le hL.le (by omega)))

open Lean in
run_cmd do
  for nm in #[``analytic_bound,``short_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
