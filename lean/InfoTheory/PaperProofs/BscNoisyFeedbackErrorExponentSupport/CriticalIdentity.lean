import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def criticalBias (p : ℝ) := sqrt p / (sqrt p + sqrt (1-p))

def shellDistance (p : ℝ) := 2*sqrt (p*(1-p))/(1+2*sqrt (p*(1-p)))

def expurgatedRate (p : ℝ) := log 2 - Real.binEntropy (shellDistance p)
def criticalRate (p : ℝ) := log 2 - Real.binEntropy (criticalBias p)

def identificationInfo (p q δ : ℝ) :=
  Real.binEntropy ((1+(1-δ)*((1-2*p)*(1-2*q)))/2) -
  (1-δ)*Real.binEntropy ((1+(1-2*p)*(1-2*q))/2) - δ*log 2

theorem critical_parameters {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    let x := criticalBias p
    let d := shellDistance p
    0 < x ∧ x < 1 ∧ d = 2*x*(1-x) ∧ p*(1-d) = x^2 := by
  intro x d
  have ha := hp.1
  have hb : 0 < 1-p := by linarith [hp.2]
  have hx : 0 < sqrt p + sqrt (1-p) := by positivity
  have h₁ : 0 < x := div_pos (sqrt_pos.mpr ha) hx
  have h₂ : x < 1 := (div_lt_iff₀ hx).mpr (by linarith [sqrt_pos.mpr hb])
  have hd : d = 2*sqrt p*sqrt (1-p)/(sqrt p + sqrt (1-p))^2 := by
    unfold d shellDistance
    rw [sqrt_mul ha.le, show (sqrt p+sqrt (1-p))^2 = 1 + 2*(sqrt p*sqrt (1-p)) by
      linarith only [sq_sqrt ha.le,sq_sqrt hb.le],mul_assoc]
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [hd]
    unfold x criticalBias
    field_simp
    ring
  · rw [hd]
    unfold x criticalBias
    field_simp
    nlinarith [sq_sqrt ha.le,sq_sqrt hb.le,
      congrArg (fun u : ℝ => p*u) (sq_sqrt ha.le),
      congrArg (fun u : ℝ => p*u) (sq_sqrt hb.le)]

theorem xor_grouping {p d x : ℝ} (hp : 0 < p ∧ p < 1) (hx : 0 < x ∧ x < 1)
    (hd : d = 2*x*(1-x)) (he : p*(1-d) = x^2) :
    2*Real.binEntropy x = Real.binEntropy d + (1-d)*Real.binEntropy p + d*log 2 := by
  have hx' := sub_pos.mpr hx.2
  have hp' := sub_pos.mpr hp.2
  have hd' : 0 < 1-d := by nlinarith [sq_nonneg (x-1/2)]
  have hf : (1-p)*(1-d) = (1-x)^2 := by linarith only [he,hd]
  have hl : log d = log 2 + log x + log (1-x) := by
    rw [hd,log_mul (mul_pos (by norm_num) hx.1).ne' hx'.ne', log_mul (by norm_num) hx.1.ne']
  have hm : log p = 2*log x-log (1-d) := by
    have h := congrArg log he
    rw [log_mul hp.1.ne' hd'.ne',log_pow] at h
    norm_num at h
    linarith
  have hn : log (1-p) = 2*log (1-x)-log (1-d) := by
    have h := congrArg log hf
    rw [log_mul hp'.ne' hd'.ne',log_pow] at h
    norm_num at h
    linarith
  simp only [Real.binEntropy,log_inv,hl,hm,hn]
  linarith only [congrArg (fun y : ℝ => y * log x) he,
    congrArg (fun y : ℝ => y * log (1-x)) hf,
    congrArg (fun y : ℝ => y * log x) hd,
    congrArg (fun y : ℝ => y * log (1-x)) hd]

/-- Theorem 6(1) in natural units. -/
theorem critical_rate_identity {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    expurgatedRate p + identificationInfo p 0 (shellDistance p) = criticalRate p := by
  obtain ⟨h₁,h₂,hd,he⟩ := critical_parameters hp
  have hg := xor_grouping ⟨hp.1,show p < 1 by linarith [hp.2]⟩ ⟨h₁,h₂⟩ hd he
  unfold expurgatedRate identificationInfo criticalRate
  rw [show (1+(1-shellDistance p)*((1-2*p)*(1-2*0)))/2 = 1-criticalBias p by
    linarith only [hd,he],show (1+(1-2*p)*(1-2*0))/2 = 1-p by ring,
    Real.binEntropy_one_sub,Real.binEntropy_one_sub]
  linarith only [hg]

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``critical_rate_identity
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "critical_rate_identity depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
