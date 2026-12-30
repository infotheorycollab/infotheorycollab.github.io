import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def renyiObjective (p E c : ℝ) := (E + log (renyiLimit p c))/c
def renyiConstant (p E : ℝ) := sInf (renyiObjective p E '' Ioi 0)

theorem renyi_limit_ge {p : ℝ} (hp : 0 < p ∧ p < 1) (c : ℝ) :
    1 ≤ renyiLimit p c := by
  unfold renyiLimit
  linarith only [mul_le_mul_of_nonneg_left (one_le_cosh (2*p*c)) (sub_nonneg.mpr hp.2.le),
    mul_le_mul_of_nonneg_left (one_le_cosh (2*(1-p)*c)) hp.1.le]

theorem constant_bound {p E : ℝ} (hp : 0 < p ∧ p < 1) (hE : 0 ≤ E) :
    renyiConstant p E ≤ 2*sqrt (2*E) := by
  have h (c : ℝ) (hc : 0 < c) : renyiConstant p E ≤ (E+2*c^2)/c := by
    have ht : renyiConstant p E ≤ renyiObjective p E c := by
      unfold renyiConstant
      refine csInf_le ?_ ⟨c,hc,rfl⟩
      refine ⟨0,?_⟩
      rintro _ ⟨d,hd,rfl⟩
      exact div_nonneg (add_nonneg hE (log_nonneg (renyi_limit_ge hp d))) (le_of_lt hd)
    have hcosh (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) : cosh (2*a*c) ≤ exp (2*c^2) := by
      refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
      have h₁ : a^2 ≤ 1 := by nlinarith [ha.1,ha.2]
      linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg c)]
    have hh : renyiLimit p c ≤ exp (2*c^2) := by
      unfold renyiLimit
      linarith only [mul_le_mul_of_nonneg_left (hcosh p ⟨hp.1.le,hp.2.le⟩) (sub_nonneg.mpr hp.2.le),
        mul_le_mul_of_nonneg_left (hcosh (1-p) ⟨sub_nonneg.mpr hp.2.le,by linarith [hp.1]⟩) hp.1.le]
    have hl := log_le_log (renyi_limit_pos hp c) hh
    rw [log_exp] at hl
    exact ht.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hl) hc.le)
  rcases hE.eq_or_lt with h₀|h₀
  · rw [← h₀,mul_zero,sqrt_zero,mul_zero]
    by_contra! H
    have hh := h (renyiConstant p 0/4) (by linarith)
    rw [← h₀,le_div_iff₀ (by linarith : 0 < renyiConstant p 0/4)] at hh
    nlinarith
  · have hs := sqrt_pos.mpr (show 0 < 2*E by positivity)
    refine (h (sqrt (2*E)/2) (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < sqrt (2*E)/2)]
    nlinarith [sq_sqrt (show 0 ≤ 2*E by positivity)]

theorem objective_below_limit {p E : ℝ} (hp : 0 < p ∧ p < 1/2) (hE : p < exp (-E)) :
    ∃ c : ℝ, 0 < c ∧ renyiObjective p E c < 2*(1-p) := by
  let z := exp (-E)-p
  let c := (|log z|+1)/(2*(1-p)-2*p)
  have hz : 0 < z := sub_pos.mpr hE
  have hd : 0 < 2*(1-p)-2*p := by linarith [hp.2]
  have hc : 0 < c := div_pos (by positivity) hd
  have ht : exp (2*p*c-2*(1-p)*c) < z := by
    rw [← log_lt_log_iff (exp_pos _) hz, log_exp]
    have he : c*(2*(1-p)-2*p) = |log z|+1 := div_mul_cancel₀ _ hd.ne'
    linarith only [he,neg_le_abs (log z)]
  rw [exp_sub,div_lt_iff₀ (exp_pos _)] at ht
  have hcosh (x : ℝ) (hx : 0 ≤ x) : cosh x ≤ exp x := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -x ≤ x by linarith)]
  have hb : 0 < 1-p := by linarith [hp.2]
  have h₁ := hcosh (2*p*c) (by have := hp.1; positivity)
  have h₂ := hcosh (2*(1-p)*c) (by positivity)
  have h : renyiLimit p c < exp (2*(1-p)*c - E) := by
    rw [sub_eq_add_neg,exp_add]
    unfold renyiLimit
    unfold z at ht
    linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂ hp.1.le,
      mul_pos hp.1 (cosh_pos (2*p*c))]
  have hl := log_lt_log (renyi_limit_pos ⟨hp.1,by linarith [hp.2]⟩ c) h
  rw [log_exp] at hl
  exact ⟨c,hc,(div_lt_iff₀ hc).mpr (by linarith only [hl])⟩

theorem constant_attained {p E : ℝ} (hp : 0 < p ∧ p < 1/2) (hE : 0 < E)
    (hB : E ≤ -log (2*sqrt (p*(1-p)))/2) :
    ∃ c : ℝ, 0 < c ∧ renyiConstant p E = renyiObjective p E c := by
  have hp' : 0 < p ∧ p < 1 := ⟨hp.1,by linarith [hp.2]⟩
  have hs : p < 2*sqrt (p*(1-p)) := by
    have ht := sq_sqrt (mul_pos hp.1 (sub_pos.mpr hp'.2)).le
    nlinarith [hp.1,hp.2,sqrt_nonneg (p*(1-p))]
  have he : p < exp (-E) := by
    rw [← log_lt_log_iff hp.1 (exp_pos _),log_exp]
    linarith [log_lt_log hp.1 hs]
  obtain ⟨a,ha,ha'⟩ := objective_below_limit hp he
  let A := renyiObjective p E a
  have hpos : 0 < A := div_pos (add_pos_of_pos_of_nonneg hE (log_nonneg (renyi_limit_ge hp' a))) ha
  let l := E/A
  let u := -(E+log (p/2))/(2*(1-p)-A)
  have hl : 0 < l := div_pos hE hpos
  have sublevel (c : ℝ) (hc : 0 < c) (h : renyiObjective p E c ≤ A) : c ∈ Icc l u := by
    have h₁ := (div_le_iff₀ hc).mp h
    have h₂ : p/2*exp (2*(1-p)*c) ≤ renyiLimit p c := by
      have ht : exp (2*(1-p)*c) ≤ 2*cosh (2*(1-p)*c) := by
        rw [cosh_eq]
        linarith [exp_pos (-(2*(1-p)*c))]
      unfold renyiLimit
      linarith only [mul_le_mul_of_nonneg_left ht hp.1.le,
        mul_pos (sub_pos.mpr hp'.2) (cosh_pos (2*p*c))]
    have hh := log_le_log (mul_pos (div_pos hp.1 (by norm_num)) (exp_pos _)) h₂
    rw [log_mul (by have := hp.1; positivity) (exp_pos _).ne',log_exp] at hh
    exact ⟨(div_le_iff₀ hpos).mpr (by linarith only [h₁,log_nonneg (renyi_limit_ge hp' c)]),
      (le_div_iff₀ (sub_pos.mpr ha')).mpr (by linarith only [hh,h₁])⟩
  have hcont : ContinuousOn (renyiObjective p E) (Icc l u) := by
    have hc : Continuous (renyiLimit p) := by unfold renyiLimit; fun_prop
    exact (continuous_const.add (hc.log fun c => (renyi_limit_pos hp' c).ne')).continuousOn.div
      continuousOn_id fun c h => (hl.trans_le h.1).ne'
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMinOn ⟨a,sublevel a ha le_rfl⟩ hcont
  have hb' := hl.trans_le hb.1
  refine ⟨b,hb',IsLeast.csInf_eq ⟨⟨b,hb',rfl⟩,?_⟩⟩
  rintro _ ⟨c,hc,rfl⟩
  rcases le_total (renyiObjective p E c) A with h|h
  · exact hm (sublevel c hc h)
  · exact (hm (sublevel a ha le_rfl)).trans h
end
open Lean Elab Command in
run_cmd do
  for result in #[``constant_bound,``constant_attained] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
