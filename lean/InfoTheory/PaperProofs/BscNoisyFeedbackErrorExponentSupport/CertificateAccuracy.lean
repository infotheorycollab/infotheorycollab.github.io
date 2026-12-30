import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateLog
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ZeroRemainder
import Mathlib.Analysis.Real.Pi.Bounds

/-! Outward rounding for the analytical lower bound in Table III. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real
noncomputable section

theorem base_bounds :
    510825623/10^9 ≤ bscB (1/10) ∧ bscB (1/10) ≤ 510825625/10^9 := by
  have h₀ : logCheck (3/5) (-510825623/10^9) = true := by decide +kernel
  have h₁ : logCheck (5/3) (510825625/10^9) = true := by decide +kernel
  have h₂ := Certificate.log_le h₀
  have h₃ := Certificate.log_le h₁
  push_cast at h₂ h₃
  have h₄ : sqrt ((1:ℝ)/10*(1-1/10)) = 3/10 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ)<3/10)]
    norm_num
  rw [bscB,h₄,show (2:ℝ)*(3/10)=3/5 by norm_num]
  rw [show (5:ℝ)/3=(3/5)⁻¹ by norm_num,log_inv] at h₃
  constructor <;> linarith

theorem angular_upper : angularFactor ≤ 7024816/10^6 := by
  have h : sqrt 5 ≤ (2236068:ℝ)/10^6 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_mul h Real.pi_lt_d6.le pi_pos.le (by norm_num)).trans (by norm_num)

theorem proxy_lower {u s : ℝ} (hu : 0 < u ∧ u < 1) (hs : 0 < s)
    (hl : log ((1-u)/(1+u)) ≤ -s) :
    u^2/(4*(1+2*u/s)) ≤ ksGain u := by
  have ht : s ≤ log ((1+u)/(1-u)) := by
    rw [← inv_div,log_inv] at hl
    linarith
  have hc : ksProxy u ≤ 2*u/s := by
    rw [ksProxy,ite_eq_right hu.1.ne']
    exact div_le_div_of_nonneg_left (by linarith [hu.1]) hs ht
  have hb := (proxy_bounds hu).1
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_right hc _) (by norm_num))

theorem lower_rival {b a B A c : ℝ} (hb : 0 < b) (ha : 0 < a) (hB : b ≤ B)
    (hA : a ≤ A) (hc : angularFactor ≤ c) :
    b/2+1/(1/a+c/b) ≤ rivalLimit B A := by
  have hB' := hb.trans_le hB
  have hA' := ha.trans_le hA
  have h₀ := angular_pos
  have hi : A/rivalRatio B A = 1/(1/A+angularFactor/B) := by
    unfold rivalRatio
    field_simp
    <;> ring
  rw [rivalLimit,hi]
  refine add_le_add (by linarith) (one_div_le_one_div_of_le (by positivity) ?_)
  exact add_le_add (one_div_le_one_div_of_le ha hA) ((div_le_div_of_nonneg_left h₀.le hb hB).trans (div_le_div_of_nonneg_right hc hb.le))

end
open Lean Elab Command in
run_cmd do
  for result in #[``base_bounds,``angular_upper,``proxy_lower,``lower_rival] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
