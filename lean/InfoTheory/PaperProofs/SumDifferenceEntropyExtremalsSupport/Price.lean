import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Vanish
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

theorem slope_limit :
    Tendsto (fun q => slope q*ell q) near (𝓝 (2*log 2)) := by
  have h : Tendsto (fun q => 8 / ell q) near (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
  have h₁ := h.const_sub (2*log 2)
  have h₂ := h.const_add (2*log 2)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_tiny] with q H
    linarith only [(abs_le.mp H.scaled).1]
  filter_upwards [eventually_tiny] with q H
  linarith only [(abs_le.mp H.scaled).2]

theorem price_limit :
    Tendsto (fun q => slope q*(-log (massLimit q))) near (𝓝 (2*log 2)) := by
  have h : Tendsto (fun q => log 20 / ell q) near (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
  have h' := slope_limit.mul ((h.const_sub 1).sub (relative_log.const_mul 2))
  simp only [sub_zero,mul_zero,mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_tiny] with q H
  have hp := H.pos
  have hl := H.lp
  rw [massLimit,log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',
    log_pow,show log q.val = -ell q by simp [ell]]
  push_cast
  field_simp
  ring

theorem prices {ε : ℝ} (he : 0 < ε) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u+v = 1 ∧
      2*(-log u) < 2*log 2 ∧ -log v < log 2 + ε := by
  have h : exp (-(log 2 + ε)) < 1/2 := by
    rw [show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]]
    exact exp_lt_exp.mpr (by linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between h
  have hp := (exp_pos _).trans hv
  refine ⟨1-v,v,by linarith,hp,by ring,?_,?_⟩
  · have hu := log_lt_log (by norm_num : (0:ℝ) < 1/2) (show 1/2 < 1-v by linarith)
    rw [one_div,log_inv] at hu
    linarith
  linarith only [(lt_log_iff_exp_lt hp).mpr hv]

open Lean in
run_cmd do
  for n in #[``slope_limit, ``price_limit, ``prices] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
