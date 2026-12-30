import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Edge
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric Filter Topology

variable {j : ℕ → ℕ} {z : ℕ → ℂ} {w : ℂ} {x : ℝ}

theorem edge_param (hw : ‖w‖ ≤ 1) (he : 1 < mag 4 w) (h₀ : mag 0 w = 1) :
    ∃ x ∈ Set.Icc (1:ℝ) 2, ‖w‖ = 1/x ∧ log (mag 4 w) = target x := by
  rw [mag_extreme h₀,lt_abs] at he
  have hl : 1/2 < ‖w‖ := by rcases he with h|h <;> linarith [norm_nonneg w]
  have hp : 0 < ‖w‖ := by linarith
  refine ⟨1/‖w‖,⟨(one_le_div hp).mpr hw,(div_le_iff₀ hp).mpr (by linarith)⟩,
    by simp,?_⟩
  unfold target
  rw [mag_extreme h₀,abs_of_neg (by linarith : 1-4*‖w‖ < 0)]
  congr 1
  field_simp
  <;> ring

theorem F_limit (hj : Tendsto j atTop atTop) (hz : Tendsto z atTop (𝓝 w))
    (h₀ : mag 0 w = 1) (hx : 0 < x) (hw : ‖w‖ = 1/x)
    {c : ℝ} (hc : 1 ≤ c) (hn : c ≠ x) :
    Tendsto (fun n => F (j n) (z n) c) atTop (𝓝 (-kernel x c)) := by
  have hq := (quant_limit hc).comp hj
  have hm : Tendsto (fun n => mag (quant (j n) c) (z n)) atTop (𝓝 (mag c w)) := by
    have hg : Continuous (fun y : ℝ × ℂ => mag y.1 y.2) := by unfold mag;fun_prop
    have hh := (hg.continuousAt (x := (c,w))).tendsto.comp (hq.prodMk_nhds hz)
    simpa only [Function.comp_def] using hh
  have ht := cut_tendsto hj hm (norm_nonneg _)
  have he : mag c w = |x-c| / x := by
    rw [mag_extreme h₀,hw,show 1-c*(1/x) = (x-c)/x by field_simp <;> ring,
      abs_div,abs_of_pos hx]
  have hu := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have h := ht.log (by rw [he];positivity)
  rw [he,Real.log_div hu.ne' hx.ne',show log |x-c| - log x = -kernel x c by unfold kernel;ring] at h
  exact h

theorem F_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ c ∂μ, c ∈ Set.Icc (1:ℝ) 2) (n : ℕ) (w : ℂ) :
    Integrable (F n w) μ := (quadrature hμ n (fun c => cutLog (mesh n) (mag c w))).1

theorem upper_convergence {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ c ∂μ, c ∈ Set.Icc (1:ℝ) 2) (hi : Integrable (kernel x) μ)
    (hn : ∀ᵐ c ∂μ, c ≠ x) (hj : Tendsto j atTop atTop) (hz : Tendsto z atTop (𝓝 w))
    (h₀ : mag 0 w = 1) (hx : 0 < x) (hw : ‖w‖ = 1/x) (hu : ∀ n, ‖z n‖ ≤ 1) :
    Tendsto (fun n => ∫ c, max (F (j n) (z n) c) (-kernel x c) ∂μ) atTop
      (𝓝 (-(∫ c, kernel x c ∂μ))) := by
  rw [← integral_neg]
  apply tendsto_integral_of_dominated_convergence (fun c => ‖kernel x c‖)
  · exact fun n => (F_integrable hμ (j n) (z n)).aestronglyMeasurable.sup
      hi.neg.aestronglyMeasurable
  · exact hi.norm
  · intro n
    filter_upwards [hμ] with c hc
    have h := F_nonpos (hu n) hc (j n)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_abs_self _)) (le_max_right _ _)
    exact max_le (h.trans (abs_nonneg _)) (neg_le_abs _)
  filter_upwards [hμ,hn] with c hc h
  simpa only [max_self] using (F_limit hj hz h₀ hx hw hc.1 h).max
    (tendsto_const_nhds (x := -kernel x c))

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.edge_param, ``Carleman.F_limit, ``Carleman.F_integrable, ``Carleman.upper_convergence] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
