import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.MixtureLaw
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Feasible
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.BoundaryCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory

def kernel (x c : ℝ) := log x - log |x-c|
def target (x : ℝ) := log ((4-x)/x)
def expense (c : ℝ) := kernel 4 c
def nu (a b : ℝ) := law a (primal a b)
def sigma (a b : ℝ) := law a (dual a b)

variable {a b x : ℝ}

theorem primal_value (h : Params a b) (hβ : beta a b < b) (x : ℝ) :
    Integrable (kernel x) (nu a b) ∧ ∫ c, kernel x c ∂nu a b = U a b x := by
  have hw := primal_combo h hβ
  haveI := hw.finite a
  obtain ⟨hi,he⟩ := hw.log_integral h.al x
  unfold nu
  refine ⟨(integrable_const _).sub hi,?_⟩
  unfold kernel U
  rw [integral_sub (integrable_const _) hi,hw.mass a,he]
  ring

theorem dual_value (h : Params a b) (hβ : beta a b < b) (c : ℝ) :
    Integrable (fun x => kernel x c) (sigma a b) ∧ ∫ x, kernel x c ∂sigma a b = V a b c := by
  have hw := dual_combo h hβ
  obtain ⟨hi,he⟩ := hw.log_integral h.al 0
  obtain ⟨hi',he'⟩ := hw.log_integral h.al c
  have eq : (fun x => kernel x c) = fun x => log |0-x| - log |c-x| := by
    funext x
    rw [kernel,zero_sub,abs_neg,abs_sub_comm c x,Real.log_abs x]
  rw [eq]
  refine ⟨hi.sub hi',?_⟩
  unfold sigma V
  rw [integral_sub hi hi',he,he']
  ring

theorem primal_fits (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b)
    (hx : x ∈ Set.Icc (1:ℝ) 2) :
    target x ≤ ∫ c, kernel x c ∂nu a b := by
  rw [(primal_value h hβ x).2]
  rcases le_or_gt x (a^2) with hx'|hx'
  · exact (on_support h he ⟨hx.1,hx'⟩).1.ge
  exact (above_support h he hβ hx' (by linarith [hx.2])).1.le

theorem expense_eq (hx : x < 4) : expense x = log (4/(4-x)) := by
  rw [expense,kernel,abs_of_pos (sub_pos.mpr hx),Real.log_div (by norm_num) (by linarith)]

theorem dual_fits (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b)
    (hx : x ∈ Set.Ico (0:ℝ) 4) :
    ∫ z, kernel z x ∂sigma a b ≤ expense x := by
  rw [expense_eq hx.2,(dual_value h hβ x).2]
  rcases lt_or_ge x 1 with hl|hl
  · exact below_support h hβ hx.1 hl
  rcases le_or_gt x (a^2) with hu|hu
  · exact (on_support h he ⟨hl,hu⟩).2.le
  exact (above_support h he hβ hu hx.2).2.le

theorem primal_cost (h : Params a b) (he : rootEq a = log 3) (hβ : beta a b < b) :
    Integrable expense (nu a b) ∧
    (∫ c, expense c ∂nu a b)/log 2 = objective a b := by
  obtain ⟨hi,hv⟩ := primal_value h hβ 4
  refine ⟨hi,?_⟩
  unfold expense
  rw [hv,terminal_value h he,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.primal_value, ``Carleman.dual_value, ``Carleman.primal_fits, ``Carleman.expense_eq, ``Carleman.dual_fits, ``Carleman.primal_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
