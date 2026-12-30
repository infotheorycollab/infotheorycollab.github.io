import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Fubini
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Set Function

variable {a b : ℝ} {μ : Measure ℝ}

theorem dual_objective (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b) :
    Integrable target (sigma a b) ∧
    (∫ x, target x ∂sigma a b) = objective a b*log 2 := by
  haveI : IsFiniteMeasure (sigma a b) := (dual_combo h hβ).finite a
  haveI : IsFiniteMeasure (nu a b) := (primal_combo h hβ).finite a
  have hi := kernel_fubini h he hβ (candidate h he hβ)
  have ha : (fun x => ∫ c, kernel x c ∂nu a b) =ᵐ[sigma a b] target := by
    filter_upwards [dual_support h hβ] with x hx
    rw [(primal_value h hβ x).2]
    exact (on_support h he hx).1
  have hb : (fun c => ∫ x, kernel x c ∂sigma a b) =ᵐ[nu a b] expense := by
    filter_upwards [law_mem h.al (primal_combo h hβ).meas] with c hc
    rw [(dual_value h hβ c).2,expense_eq (by linarith [hc.2,h.small])]
    exact (on_support h he hc).2
  refine ⟨hi.integral_prod_left.congr ha,?_⟩
  rw [← integral_congr_ae ha,integral_integral_swap hi,integral_congr_ae hb]
  exact (div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp (primal_cost h he hβ).2

theorem weak_duality (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b)
    (hm : Admissible μ) : ∫ x, target x ∂sigma a b ≤ ∫ c, expense c ∂μ := by
  haveI : IsFiniteMeasure (sigma a b) := (dual_combo h hβ).finite a
  haveI := hm.sfinite
  have hi := kernel_fubini h he hβ hm
  have h₀ : ∀ᵐ x ∂sigma a b, ∀ᵐ c ∂μ, c ≠ x := by
    rw [Measure.ae_ae_comm (p := fun x c => c ≠ x)
      (measurableSet_eq_fun measurable_snd measurable_fst).compl]
    exact Filter.Eventually.of_forall fun c =>
      (law_avoid h.al (dual_combo h hβ).meas c).mono fun x hx => Ne.symm hx
  calc
    _ ≤ ∫ x, ∫ c, kernel x c ∂μ ∂sigma a b := by
      apply integral_mono_ae (dual_objective h he hβ).1 hi.integral_prod_left
      filter_upwards [dual_support h hβ,hi.prod_right_ae,h₀] with x hx hf hn
      exact hm.feasible x ⟨hx.1,hx.2.trans h.small.le⟩ hn hf
    _ = ∫ c, ∫ x, kernel x c ∂sigma a b ∂μ := integral_integral_swap hi
    _ ≤ _ := integral_mono_ae hi.integral_prod_right hm.finite
      (hm.support.mono fun _ hc => dual_fits h he hβ hc)

def objectives := {s : ℝ | ∃ μ, Admissible μ ∧ s = (∫ c, expense c ∂μ)/log 2}

/-- Theorem 4, primal attainment and the matching positive dual certificate. -/
theorem strong_duality (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b) :
    Admissible (nu a b) ∧
    (∫ c, expense c ∂nu a b)/log 2 = objective a b ∧
    (∫ x, target x ∂sigma a b)/log 2 = objective a b ∧
    IsLeast objectives (objective a b) := by
  have hc := candidate h he hβ
  have hp := (primal_cost h he hβ).2
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hd := (div_eq_iff hl.ne').mpr (dual_objective h he hβ).2
  refine ⟨hc,hp,hd,⟨_,hc,hp.symm⟩,?_⟩
  rintro _ ⟨μ,hm,rfl⟩
  exact hd.ge.trans (div_le_div_of_nonneg_right (weak_duality h he hβ hm) hl.le)

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.dual_objective, ``Carleman.weak_duality, ``Carleman.strong_duality] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
