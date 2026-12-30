import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellTail
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CriticalIdentity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ}

def randomIntercept (p : ℝ) := log 2-log (1+2*sqrt (p*(1-p)))

theorem bsc_factor_range {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    0 < 2*sqrt (p*(1-p)) ∧ 2*sqrt (p*(1-p)) < 1 := by
  have h : 0 < p*(1-p) := mul_pos hp.1 (by linarith [hp.2])
  exact ⟨by positivity,by nlinarith [sq_sqrt h.le,sq_pos_of_ne_zero (show p-1/2 ≠ 0 by linarith [hp.2])]⟩

theorem random_parameters {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    0 < shellDistance p ∧ shellDistance p < 1/2 ∧
    0 < randomIntercept p ∧ randomIntercept p < bscB p := by
  obtain ⟨ha,hb⟩ := bsc_factor_range hp
  let b := 2*sqrt (p*(1-p))
  have hh : 0 < 1+b := by unfold b; positivity
  refine ⟨div_pos ha hh,(div_lt_iff₀ hh).mpr (by unfold b; linarith),
    sub_pos.mpr (log_lt_log hh (by linarith)),?_⟩
  unfold bscB randomIntercept
  have h := log_lt_log (mul_pos (show (0:ℝ)<2 by norm_num) ha)
    (show 2*(2*sqrt (p*(1-p))) < 1+2*sqrt (p*(1-p)) by linarith)
  rw [log_mul (by norm_num) ha.ne'] at h
  linarith

theorem random_tilt {p : ℝ} (hp : 0 < p ∧ p < 1/2) (u : Word m) :
    ((2:ℝ)^m)⁻¹ * exp (-wordWeight u*bscB p) =
      exp (-(m:ℝ)*randomIntercept p) * rowProduct (1-shellDistance p) (shellDistance p) u := by
  obtain ⟨hd,hd',_⟩ := random_parameters hp
  have ht := (bsc_factor_range hp).1
  have h₀ : 0 < 1-shellDistance p := by linarith
  have h₁ : 1-shellDistance p = (1+2*sqrt (p*(1-p)))⁻¹ := by
    unfold shellDistance
    field_simp
    ring
  have h₂ : shellDistance p/(1-shellDistance p) = 2*sqrt (p*(1-p)) := by
    rw [h₁,shellDistance]
    field_simp
  apply log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (mul_pos (exp_pos _) (row_pos h₀ hd u)))
  rw [log_mul (by positivity) (exp_pos _).ne',log_inv,log_pow,log_exp,
    log_mul (exp_pos _).ne' (row_pos h₀ hd u).ne',log_exp,row_log h₀ hd,h₂,h₁,log_inv]
  unfold bscB randomIntercept
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``random_parameters,``random_tilt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
