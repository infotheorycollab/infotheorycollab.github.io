import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Admissible
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Set Function

variable {a b : ℝ} {μ : Measure ℝ}

theorem Params.small (h : Params a b) : a^2 < 2 := by
  have h₁ := h.al
  have h₂ := h.au
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem dual_support (h : Params a b) (hβ : beta a b < b) :
    ∀ᵐ x ∂sigma a b, x ∈ Icc (1:ℝ) (a^2) := law_mem h.al (dual_combo h hβ).meas

theorem candidate (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b) :
    Admissible (nu a b) := by
  refine ⟨?_,(primal_cost h he hβ).1, fun _ hx _ _ => primal_fits h he hβ hx⟩
  filter_upwards [law_mem h.al (primal_combo h hβ).meas] with c hc
  exact ⟨zero_le_one.trans hc.1,by linarith [hc.2,h.small]⟩

theorem abs_integral (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b)
    {c : ℝ} (hc : c ∈ Ico (0:ℝ) 4) :
    ∫ x, ‖kernel x c‖ ∂sigma a b ≤
       (1+4*(sigma a b).real Set.univ)*expense c := by
  haveI : IsFiniteMeasure (sigma a b) := (dual_combo h hβ).finite a
  have hi := (dual_value h hβ c).1
  have hc' : Integrable (fun _ : ℝ => 4*expense c) (sigma a b) := integrable_const _
  have hb : ∀ᵐ x ∂sigma a b, ‖kernel x c‖ ≤ kernel x c + 4*expense c := by
    filter_upwards [dual_support h hβ] with x hx
    rw [Real.norm_eq_abs,abs_le]
    have hg := neg_control (show x ∈ Icc (1:ℝ) 2 from ⟨hx.1,hx.2.trans h.small.le⟩) hc
    constructor <;> linarith [expense_nonneg hc]
  apply le_trans (integral_mono_ae hi.norm (hi.add hc') hb)
  simp only [Pi.add_apply,integral_add hi hc',integral_const,smul_eq_mul]
  linarith only [dual_fits h he hβ hc]

theorem kernel_fubini (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b)
    (hm : Admissible μ) :
    Integrable (uncurry kernel) ((sigma a b).prod μ) := by
  haveI : IsFiniteMeasure (sigma a b) := (dual_combo h hβ).finite a
  haveI := hm.sfinite
  have hg : AEStronglyMeasurable (uncurry kernel) ((sigma a b).prod μ) := by
    have : Measurable (uncurry kernel) := by unfold uncurry kernel;fun_prop
    exact this.aestronglyMeasurable
  rw [integrable_prod_iff' hg]
  refine ⟨Filter.Eventually.of_forall fun c => (dual_value h hβ c).1,?_⟩
  apply (hm.finite.const_mul (1+4*(sigma a b).real Set.univ)).mono'
    hg.norm.prod_swap.integral_prod_right'
  filter_upwards [hm.support] with c hc
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact abs_integral h he hβ hc

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.Params.small, ``Carleman.dual_support, ``Carleman.candidate, ``Carleman.abs_integral, ``Carleman.kernel_fubini] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
