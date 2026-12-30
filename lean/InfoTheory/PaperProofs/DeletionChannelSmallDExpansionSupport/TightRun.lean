import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SharpCylinder

/-! The output run distribution is analytic with any prescribed geometric envelope strictly above the fair distribution, after shrinking the disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

theorem tight_run {α : ℝ} (hl : 1/2 < α) (hu : α ≤ ρ) :
    ∃ τ : ℝ, 0 < τ ∧ SharpEnvelope benchmarkRun τ α α := by
  have hp : 0 < α := by linarith
  obtain ⟨R,hR,hR'⟩ := exists_between (show 1/α < 2 by rw [div_lt_iff₀ hp]; linarith)
  have hr : 1 < R := lt_trans (by rw [lt_div_iff₀ hp]; linarith [hu.trans_lt rho_lt]) hR
  have hpR : 0 < R := by linarith
  obtain ⟨u,b,h⟩ := disk_exists (T:=id) analyticAt_id rfl hr hR'
  obtain ⟨a,ha⟩ := h.shrink center
  have hg : 1 < α*R := by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_ge_atTop (2*size center b)))
  have hf : ∀ᶠ z in 𝓝 (0:ℂ), ∀ k : Fin N, ‖benchmarkRun z k.val‖ ≤ α*α^k.val := by
    apply eventually_all.mpr
    intro k
    have hc : ContinuousAt (fun z => benchmarkRun z k.val) 0 :=
      ((ha.analytic_output k.val).differentiableAt (show region a ∈ 𝓝 0 from
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using ha.rad))).continuousAt
    refine hc.norm.eventually (ge_mem_nhds ?_)
    change ‖benchmarkRun 0 k.val‖ < α*α^k.val
    rw [benchmark_zero k.val,Complex.norm_real,Real.norm_eq_abs,← pow_succ']
    change |(1/2:ℝ)^(k.val+1)| < _
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_left₀ hl (by norm_num) (by omega)
  obtain ⟨r,hr',hδ⟩ := Metric.mem_nhds_iff.mp hf
  have ht : ∀ z, ‖z‖ < min r a → ∀ k, ‖benchmarkRun z k‖ ≤ α*α^k := by
    intro z hz k
    by_cases hk : k < N
    · exact hδ (show z ∈ Metric.ball (0:ℂ) r by simpa using hz.trans_le (min_le_left _ _)) ⟨k,hk⟩
    apply le_of_mul_le_mul_right _ (pow_pos hpR (k+1))
    refine (ha.output_le z (hz.trans_le (min_le_right _ _)) k).trans ?_
    rw [← pow_succ',← mul_pow]
    exact hN _ (by omega)

  refine ⟨min r a,lt_min hr' ha.rad,⟨hp.le,?_,?_⟩,hl.le,hu,ht⟩
  · intro k
    exact (ha.analytic_output k).mono (show region (min r a) ⊆ region a from fun z hz =>
      (show ‖z‖ < min r a from hz).trans_le (min_le_right _ _))
  exact fun z hz k => (ht z hz k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu k) hp.le)

open Lean in
run_cmd do
  for nm in #[``tight_run] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
