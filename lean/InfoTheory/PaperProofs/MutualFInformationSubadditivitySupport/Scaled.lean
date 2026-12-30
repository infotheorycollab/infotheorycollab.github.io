import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Duo

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo
variable {t : ℝ}

def ratioF (f : ℝ → ℝ) (x : ℝ) := f x / x

def meanF (f : ℝ → ℝ) (t : ℝ) :=
  (1-t^3)*f (b t) + t*ratioF f (big t)
def meanGrad (f : ℝ → ℝ) (t : ℝ) :=
  (1-t^3)*(b t*deriv f (b t)) + t*deriv f (big t)
def scaledJ (f : ℝ → ℝ) (t : ℝ) :=
  c t*((1-t^3)*f (low t)) + ratioF f (high t)
def scaledT (f : ℝ → ℝ) (t : ℝ) :=
  t*((1-t^3)*(b t*(b t-1)*deriv f (b t))) + (1-t^2)*deriv f (big t) +
    (c t-t)*(meanF f t - meanGrad f t)

theorem meanF_eq (h : small t) (f : ℝ → ℝ) :
    (law h).E (fun i => f (A t i)) = meanF f t := by
  rw [expect]
  change (1-t^3)*f (b t) + t^3*f (big t) = _
  simp only [meanF,ratioF,big,div_div_eq_mul_div]
  ring

theorem meanGrad_eq (h : small t) (f : ℝ → ℝ) :
    (law h).E (fun i => A t i * deriv f (A t i)) = meanGrad f t := by
  rw [expect]
  change (1-t^3)*(b t*deriv f (b t)) + t^3*(big t*deriv f (big t)) = _
  unfold meanGrad
  congr 1
  have ht := h.1
  unfold big
  field_simp

theorem scaledJ_eq (h : small t) (f : ℝ → ℝ) :
    t*J f (law h) (A t) (A t) = scaledJ f t := by
  rw [J,cross_eq,← mul_assoc,mul_div_cancel₀ _ h.1.ne',expect]
  change c t*((1-t^3)*f (b t*b t/(c t/t)) + t^3*f (big t*big t/(c t/t))) = _
  rw [low_eq h,high_eq h,scaledJ,ratioF,high,div_div_eq_mul_div]
  ring

theorem scaledT_eq (h : small t) (f : ℝ → ℝ) :
    t*T f (law h) (A t) (A t) = scaledT f t := by
  rw [T,Law.sub,meanF_eq h,meanGrad_eq h,d,cross_eq,expect]
  change t*((1-t^3)*(b t*(b t-1)*deriv f (b t)) +
    t^3*(big t*(big t-1)*deriv f (big t)) + (c t/t-1)*(meanF f t - meanGrad f t)) = _
  have he : t*(t^3*(big t*(big t-1)*deriv f (big t))) = (1-t^2)*deriv f (big t) := by
    have ht := h.1
    unfold big
    field_simp <;> ring
  rw [scaledT,mul_add,mul_add,he,← mul_assoc t (c t/t-1),mul_sub t (c t/t),mul_div_cancel₀ _ h.1.ne',mul_one]

theorem scaled_bound (f : ℝ → ℝ) (h4 : Four f) (h : small t) :
    scaledJ f t - t*meanF f t - t*meanF f t ≤
      scaledT f t + scaledT f t - deriv (deriv f) 1 * (c t - t) := by
  have he := mul_le_mul_of_nonneg_left (h4 (by norm_num) _ _ _ (col h) (col h)) h.1.le
  rw [F,mul_sub,mul_sub,scaledJ_eq h,meanF_eq h,mul_sub,mul_add,scaledT_eq h,
    mul_left_comm t (deriv (deriv f) 1),d,cross_eq,mul_sub,mul_div_cancel₀ _ h.1.ne',mul_one] at he
  exact he

end Duo

open Lean in
run_cmd do
  for n in #[``Duo.ratioF, ``Duo.meanF, ``Duo.meanGrad, ``Duo.scaledJ, ``Duo.scaledT, ``Duo.meanF_eq, ``Duo.meanGrad_eq, ``Duo.scaledJ_eq, ``Duo.scaledT_eq, ``Duo.scaled_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
