import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateOldRoot
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateRateWindow

/-! Finite inequalities yielding a uniform upper bound for every prior root. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section

structure Prior where
  d : ℚ
  t : ℚ
  gv : TwoLogs
  div : TwoLogs
  intercept : Wide
  slope : Wide
  prior : TwoLogs

namespace Prior

def check (v : Prior) (w : Window) (p u : ℚ) : Bool :=
  v.gv.check v.d v.d (1-v.d) &&
  v.div.check v.d (v.d/p) ((1-v.d)/(1-p)) &&
  v.intercept.check (1-w.u)⁻¹ &&
  v.slope.check (p/(1-p)) &&
  v.prior.check v.t (v.t/u) ((1-v.t)/(1-u)) &&
  decide ((p < v.d ∧ v.d < 1/2) ∧ lnHi+v.gv.cost v.d < w.lo ∧
    0 < -v.slope.value ∧ (0 < v.t ∧ v.t < 1/2) ∧
    3*(v.div.cost v.d - (lnLo-v.intercept.value-w.hi)) ≤ v.t*(-v.slope.value) ∧
    (0 < u ∧ u < 1) ∧ v.prior.cost v.t < 2*w.lo)

theorem bound {v : Prior} {w : Window} {p r u : ℚ} (hw : w.Valid p r)
    (h : v.check w p u = true) : ∀ y, priorRoot p (lpOne p) y → y < (u:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hg,hk⟩,hi⟩,hs⟩,hb⟩,hd,hlo,hpos,ht,hup,hu,hdiv⟩ := h
  have hp : 0 < p ∧ p < 1 := by
    have hp' : 0 < p ∧ p < 1/2 := by
      have h₀ := hw.hp
      rw [← halfQ_cast] at h₀
      exact_mod_cast h₀
    exact ⟨hp'.1,by linarith [hp'.2]⟩
  refine prior_upper (d:=v.d) (t:=v.t) (s:=-(v.slope.value:ℝ)) hw.hp
    ⟨hw.pos,hw.interval.2⟩ (by rw [← halfQ_cast]; exact_mod_cast hd) ?_ (TwoLogs.kl_hi hp hk)
    ⟨by exact_mod_cast hpos,?_⟩ (by rw [← halfQ_cast]; exact_mod_cast ht) ?_ (by exact_mod_cast hu.1) ?_
  · have h₀ : (lnHi:ℝ)+(v.gv.cost v.d:ℝ) < (w.lo:ℝ) := by exact_mod_cast hlo
    unfold gvRate
    linarith only [h₀,TwoLogs.entropy_lo hg,hw.lower,ln_bounds.2]
  · have h₀ := Wide.bound hs
    push_cast at h₀
    rw [← inv_div,log_inv] at h₀
    unfold gvSlope
    linarith only [h₀]
  · have h₀ : 3*((v.div.cost v.d:ℝ) - ((lnLo:ℝ)-v.intercept.value-w.hi)) ≤
        (v.t:ℝ)*(-(v.slope.value:ℝ)) := by exact_mod_cast hup
    have h₁ := Wide.bound hi
    push_cast at h₁
    linarith only [h₀,h₁,hw.upper,ln_bounds.1,intercept_bracket hw.hp hw.shell.2 hw.hd.2.2]
  · have h₀ : (v.prior.cost v.t:ℝ) < 2*(w.lo:ℝ) := by exact_mod_cast hdiv
    linarith only [h₀,TwoLogs.kl_hi hu hb,hw.lower]

end Prior

end
open Lean Elab Command in
run_cmd do
  for result in #[``Prior.bound] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
