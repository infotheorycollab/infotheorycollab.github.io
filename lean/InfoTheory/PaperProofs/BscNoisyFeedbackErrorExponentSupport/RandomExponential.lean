import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RandomSlopes

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

theorem shell_sqrt {K m n R ρ H T : ℝ} (hK : 0 < K) (hc : K ≤ 2*exp (n*R)) (hr : 0 < ρ) :
    sqrt ((K*exp (-m*H))^ρ * exp (-m*T)) ≤
      exp ((log 2*ρ)/2)*exp ((n*ρ*R-m*(ρ*H+T))/2) := by
  have h := log_le_log hK hc
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  rw [rpow_def_of_pos (mul_pos hK (exp_pos _)),log_mul hK.ne' (exp_pos _).ne',log_exp,
    ← exp_add,← exp_half,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h hr.le]

def randomPrefactor (B ρ : ℝ) := 4*exp B + 4*exp (log 2*ρ/2) + 8

theorem random_exponential {J B R H T ε ρ α E K n m l : ℝ}
    (hJ : 0 < J) (hB : J < B) (hA : 0 < ρ*H+T)
    (h₁ : E ≤ prefixSlope J B R α) (h₂ : E ≤ rivalSlope J (ρ*H+T) R ρ α)
    (h₃ : E ≤ tailSlope J ε R α) (hK : 0 < K) (hc : K ≤ 2*exp (n*R))
    (hr : 0 < ρ) (hn : 0 ≤ n) (hm : n*(1-α) ≤ m) (hl : n*α-1 ≤ l) :
    K * exp (-m*J) * (2*exp (-l*B) + 2*sqrt ((K*exp (-m*H))^ρ * exp (-m*T)) +
      4*exp (-m*(2*ε^2))) ≤ randomPrefactor B ρ * exp (-n*E) := by
  have hw := shell_sqrt (m:=m) (H:=H) (T:=T) hK hc hr
  have hb : 0 < B := hJ.trans hB
  have h₁' : exp (n*R)*exp (-m*J)*exp (-l*B) ≤ exp B*exp (-n*E) := by
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
    unfold prefixSlope at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hn,mul_le_mul_of_nonneg_right hm hJ.le,
      mul_le_mul_of_nonneg_right hl hb.le]
  have h₂' : exp (n*R)*exp (-m*J)*exp ((n*ρ*R-m*(ρ*H+T))/2) ≤ exp (-n*E) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold rivalSlope at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hn,mul_le_mul_of_nonneg_right hm hJ.le,
      mul_le_mul_of_nonneg_right hm hA.le]
  have h₃' : exp (n*R)*exp (-m*J)*exp (-m*(2*ε^2)) ≤ exp (-n*E) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold tailSlope at h₃
    linarith only [mul_le_mul_of_nonneg_left h₃ hn,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ J+2*ε^2 by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left hw
      (show (0:ℝ) ≤ 2 by norm_num)) _) _) (by positivity) (by positivity)).trans ?_
  unfold randomPrefactor
  linarith only [h₁',mul_le_mul_of_nonneg_left h₂' (exp_pos (log 2*ρ/2)).le,h₃']

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``random_exponential
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "random_exponential depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
