import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateRateWindow

/-! Lower bound the information by reflecting both arguments to [0,1/2]. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real Set
noncomputable section

theorem reflection (s : ℝ) : binEntropy ((1+s)/2) = binEntropy ((1-s)/2) := by
  rw [show (1+s)/2 = 1-(1-s)/2 by ring,binEntropy_one_sub]

theorem signal_lower {p q d l u s : ℝ} (hs : s = (1-2*p)*(1-2*q))
    (hs' : 0 < s ∧ s < 1) (hd : l ≤ d ∧ d ≤ u) (hb : 0 < l ∧ l ≤ u ∧ u < 1/2) :
    binEntropy ((1-(1-l)*s)/2) - (1-l)*binEntropy ((1-s)/2) - u*log 2 ≤
    identificationInfo p q d := by
  have hx : 0 ≤ (1-(1-l)*s)/2 := by nlinarith [hs'.1,hs'.2,hb.1]
  have hy : (1-(1-d)*s)/2 ≤ 1/2 := by
    linarith only [mul_nonneg (show 0 ≤ 1-d by linarith [hd.2,hb.2.2]) hs'.1.le]
  have hh := h_mono hx (show (1-(1-l)*s)/2 ≤ (1-(1-d)*s)/2 by
    linarith only [mul_nonneg (sub_nonneg.mpr hd.1) hs'.1.le]) hy
  have he := binEntropy_nonneg (p:=(1-s)/2) (by linarith [hs'.2]) (by linarith [hs'.1])
  rw [identificationInfo,← hs,reflection,reflection s]
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hd.1) he,
    mul_nonneg (sub_nonneg.mpr hd.2) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

structure Signal where
  tilted : TwoLogs
  bare : TwoLogs
  shell : TwoLogs

namespace Signal

def check (v : Signal) (w : Window) (p q : ℚ) : Bool :=
  let s := (1-2*p)*(1-2*q)
  let x := (1-(1-w.l)*s)/2
  let y := (1-s)/2
  v.tilted.check x x (1-x) &&
  v.bare.check y y⁻¹ (1-y)⁻¹ &&
  v.shell.check w.u w.u⁻¹ (1-w.u)⁻¹ &&
  decide ((0 < q ∧ q < 1/2) ∧ (0 < s ∧ s < 1) ∧
    w.hi < lnLo-v.shell.cost w.u-v.tilted.cost x-(1-w.l)*v.bare.cost y-w.u*lnHi)

theorem bound {v : Signal} {w : Window} {p r q : ℚ} (hw : w.Valid p r)
    (h : v.check w p q = true) :
    (0 < (q:ℝ) ∧ (q:ℝ) < 1/2) ∧
    lpOne p < expurgatedRate p + identificationInfo p q (shellDistance p) := by
  let s := (1-2*p)*(1-2*q)
  let x := (1-(1-w.l)*s)/2
  let y := (1-s)/2
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hq,hs,hr⟩ := h
  refine ⟨by rw [← halfQ_cast]; exact_mod_cast hq,?_⟩
  have hi := signal_lower (q:=q) (p:=p) (s:=s) (by unfold s; push_cast; rfl)
    (by exact_mod_cast hs) hw.shell hw.hd
  have ha' : -(v.tilted.cost x:ℝ) ≤ binEntropy ((1-(1-(w.l:ℝ))*s)/2) := by
    have ht := TwoLogs.entropy_lo (x:=x) ha
    rw [show (x:ℝ) = (1-(1-(w.l:ℝ))*s)/2 by unfold x; push_cast; rfl] at ht
    exact ht
  have hb' : binEntropy ((1-(s:ℝ))/2) ≤ (v.bare.cost y:ℝ) := by
    have ht := TwoLogs.entropy_hi (x:=y) hb
    rw [show (y:ℝ) = (1-(s:ℝ))/2 by unfold y; push_cast; rfl] at ht
    exact ht
  have hc' := (h_mono (random_parameters hw.hp).1.le hw.shell.2 hw.hd.2.2.le).trans
    (TwoLogs.entropy_hi hc)
  have h₀ : (w.hi:ℝ) < (lnLo:ℝ)-v.shell.cost w.u-v.tilted.cost x-
      (1-(w.l:ℝ))*v.bare.cost y-(w.u:ℝ)*lnHi := by exact_mod_cast hr
  have h₁ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 1-(w.l:ℝ) by linarith [hw.hd.2.1,hw.hd.2.2])
  have h₂ := mul_le_mul_of_nonneg_left ln_bounds.2 (hw.hd.1.le.trans hw.hd.2.1)
  unfold expurgatedRate
  linarith only [h₀,h₁,h₂,hi,ha',hc',hw.upper,ln_bounds.1]
end Signal

end
open Lean Elab Command in
run_cmd do
  for result in #[``reflection,``signal_lower,``Signal.bound] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
