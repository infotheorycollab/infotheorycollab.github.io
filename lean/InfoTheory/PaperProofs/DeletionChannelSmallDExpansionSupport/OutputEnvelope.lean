import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineLaw
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RatioGerm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SelectFamily

/-! An analytic extension of all benchmark output cylinders with one common exponential envelope, obtained by shrinking the disk for finitely many short runs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

def benchmarkRun (z : ℂ) := outputC center z z

theorem benchmark_zero : Matches benchmarkRun 0 fairRun := by
  intro k
  rw [benchmarkRun,outputC]
  simp [raw_at_identity,raw_at_zero,affine]

theorem output_envelope : ∃ τ : ℝ, 0 < τ ∧ Envelope benchmarkRun τ ρ := by
  let R := (19999/10000:ℝ)
  have hr : 1 < R := by norm_num [R]
  have hp : 0 < R := by linarith
  obtain ⟨u,b,hu⟩ := disk_exists (T:=id) analyticAt_id rfl hr (by norm_num [R])
  obtain ⟨a,ha⟩ := hu.shrink center
  have hg : 1 < ρ*R := by norm_num [R,ρ]
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_ge_atTop (2*size center b)))
  have hf : ∀ᶠ z in 𝓝 (0:ℂ), ∀ k : Fin N, ‖benchmarkRun z k.val‖ ≤ ρ*ρ^k.val := by
    apply eventually_all.mpr
    intro k
    have hc : ContinuousAt (fun z => benchmarkRun z k.val) 0 :=
      ((ha.analytic_output k.val).differentiableAt (show region a ∈ 𝓝 0 from
        (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using ha.rad))).continuousAt
    refine hc.norm.eventually (ge_mem_nhds ?_)
    change ‖benchmarkRun 0 k.val‖ < ρ*ρ^k.val
    rw [benchmark_zero k.val,Complex.norm_real,Real.norm_eq_abs,← pow_succ']
    change |(1/2:ℝ)^(k.val+1)| < _
    rw [abs_of_pos (by positivity)]
    exact pow_lt_pow_left₀ (by norm_num [ρ]) (by norm_num) (by omega)
  obtain ⟨r,hr',hδ⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨min r a,lt_min hr' ha.rad,rho_pos.le,
    fun k => (ha.analytic_output k).mono (show region (min r a) ⊆ region a from fun z hz => (show ‖z‖ < min r a from hz).trans_le (min_le_right _ _)),?_⟩
  intro z hz k
  by_cases hk : k < N
  · exact hδ (show z ∈ Metric.ball (0:ℂ) r by simpa using hz.trans_le (min_le_left _ _)) ⟨k,hk⟩
  apply le_of_mul_le_mul_right _ (pow_pos hp (k+1))
  refine (ha.output_le z (hz.trans_le (min_le_right _ _)) k).trans ?_
  rw [← pow_succ',← mul_pow]
  exact hN _ (by omega)

theorem benchmark_family : ∃ τ W, Family W τ 18 ∧ W 0 = cylinders fair ∧
    ∀ d : ℝ, ∀ hd : 0 ≤ d, ∀ hu : d < 1, ∀ X, Source d X →
      W d = cylinders (X.thinned hd hu) := by
  obtain ⟨τ,ht,hv⟩ := output_envelope
  obtain ⟨δ,W,hw,he⟩ := hv.select ht benchmark_zero
  refine ⟨δ,W,hw,he _ _ _ _ benchmark_zero fair_residual,?_⟩
  rintro d hd hu X ⟨p,μ,hm,_,h⟩
  obtain ⟨q,ν,hq⟩ := h.output hd hu
  exact he _ q _ _ (fun k => output_real hm h hd hu hq k) hq

open Lean in
run_cmd do
  for nm in #[``benchmark_zero,``output_envelope,``benchmark_family] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
