import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiSlope
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def ksProxy (u : ℝ) := if u = 0 then 1 else 2*u/log ((1+u)/(1-u))
def ksGain (u : ℝ) := u^2/(4*(1+ksProxy u))

theorem ks_proxy_artanh {u : ℝ} (hu : 0 < u ∧ u < 1) :
    ksProxy u = u/artanh u := by
  rw [ksProxy,ite_eq_right hu.1.ne',artanh_eq_half_log (by constructor <;> linarith [hu.1,hu.2])]
  ring

theorem proxy_bounds {u : ℝ} (hu : 0 < u ∧ u < 1) :
    0 < ksProxy u ∧ 1-u^2 ≤ ksProxy u ∧ ksProxy u ≤ 1 := by
  rw [ks_proxy_artanh hu]
  have ht := artanh_pos (show u ∈ Ioo 0 1 from hu)
  have hx : u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hu.1],hu.2⟩
  have hv : 0 < 1-u^2 := by nlinarith [hu.1,hu.2]
  have hs := sqrt_pos.mpr hv
  have h₁ := sinh_le_mul_cosh ht.le
  rw [sinh_artanh hx,cosh_artanh hx,← mul_div_assoc,mul_one] at h₁
  have h₂ := self_le_sinh_iff.mpr ht.le
  rw [sinh_artanh hx] at h₂
  have h₃ : 1-u^2 ≤ sqrt (1-u^2) := le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg u) hv.le])
  exact ⟨div_pos hu.1 ht,(le_div_iff₀ ht).mpr (by
    linarith only [(le_div_iff₀ hs).mp h₂,mul_le_mul_of_nonneg_right h₃ ht.le]),
    (div_le_one ht).mpr ((div_le_div_iff_of_pos_right hs).mp h₁)⟩

theorem ks_gain_bounds {u : ℝ} (hu : 0 < u ∧ u < 1) :
    u^2/8 ≤ ksGain u ∧ ksGain u ≤ u^2/4 ∧ ksGain u-u^2/8 ≤ u^4/8 := by
  obtain ⟨ha,hb,hc⟩ := proxy_bounds hu
  have hd : 0 < 4*(1+ksProxy u) := by positivity
  unfold ksGain
  refine ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg u)]
  · nlinarith [mul_nonneg (sq_nonneg u) ha.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg u),mul_nonneg (show 0 ≤ u^4 by positivity) ha.le]

end
open Lean Elab Command in
run_cmd do
  for result in #[``ks_gain_bounds,``ks_proxy_artanh,``proxy_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def hyperbolicRatio (x : ℝ) := sinh x/(x*cosh x)

theorem hyperbolic_antitone : AntitoneOn hyperbolicRatio (Ioi 0) := by
  let D := fun x : ℝ => (x-sinh x*cosh x)/(x*cosh x)^2
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt hyperbolicRatio (D x) x := by
    have h := (hasDerivAt_sinh x).div ((hasDerivAt_id' x).mul (hasDerivAt_cosh x))
      (mul_pos hx (cosh_pos x)).ne'
    convert h using 1
    · rfl
    · unfold D
      simp only [Pi.mul_apply]
      congr 1
      linarith only [congrArg (fun y => x*y) (cosh_sq_sub_sinh_sq x)]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  have h := self_le_sinh_iff.mpr hx'.le
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (h.trans (le_mul_of_one_le_right (hx'.le.trans h) (one_le_cosh x))))
    (sq_nonneg _)

theorem log_cosh_tangent {t : ℝ} (ht : 0 < t) (z : ℝ) :
    log (cosh z) ≤ log (cosh t) + hyperbolicRatio t*(z^2-t^2)/2 := by
  let F := fun x : ℝ => log (cosh x) - hyperbolicRatio t*x^2/2
  let D := fun x : ℝ => sinh x/cosh x - hyperbolicRatio t*x
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    have h := ((hasDerivAt_cosh x).log (cosh_pos x).ne').sub
      ((((hasDerivAt_id' x).pow 2).const_mul (hyperbolicRatio t)).div_const 2)
    convert h using 1
    · unfold D
      norm_num
      ring
  have he (x : ℝ) (hx : 0 < x) : D x = (hyperbolicRatio x - hyperbolicRatio t)*x := by
    unfold D hyperbolicRatio
    rw [sub_mul]
    have := cosh_pos x
    field_simp
  have hm : MonotoneOn F (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [he x hx.1]
    exact mul_nonneg (sub_nonneg.mpr (hyperbolic_antitone hx.1 ht hx.2.le)) hx.1.le
  have hn : AntitoneOn F (Ici t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    have hx' : t ≤ x := interior_subset hx
    have h₀ := ht.trans_le hx'
    rw [he x h₀]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hyperbolic_antitone ht h₀ hx')) h₀.le
  have hh : F |z| ≤ F t := by
    rcases le_total |z| t with hz|hz
    · exact hm ⟨abs_nonneg _,hz⟩ ⟨ht.le,le_rfl⟩ hz
    · exact hn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz) hz
  unfold F at hh
  rw [sq_abs,show cosh |z| = cosh z by rcases le_total 0 z with h|h
                                       · rw [abs_of_nonneg h]
                                       · rw [abs_of_nonpos h,cosh_neg]] at hh
  linarith only [hh]

end
open Lean Elab Command in
run_cmd do
  for result in #[``log_cosh_tangent,``hyperbolic_antitone] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def signMoment (u s : ℝ) := (1+u)/2*exp s + (1-u)/2*exp (-s)

theorem signMoment_zero (s : ℝ) : signMoment 0 s ≤ exp (s^2/2) := by
  refine le_trans (le_of_eq ?_) (cosh_le_exp_half_sq s)
  rw [signMoment,cosh_eq]
  ring

theorem ks_moment {u : ℝ} (hu : 0 < u ∧ u < 1) (s : ℝ) :
    signMoment u s ≤ exp (u*s+ksProxy u*s^2/2) := by
  let t := artanh u
  have ht : 0 < t := artanh_pos hu
  have hx : u ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hu.1],hu.2⟩
  have he : sinh t = u*cosh t := by
    unfold t
    rw [sinh_artanh hx,cosh_artanh hx,mul_one_div]
  have hk : hyperbolicRatio t = ksProxy u := by
    rw [ks_proxy_artanh hu,hyperbolicRatio,he]
    change u*cosh t/(t*cosh t) = u/t
    have := cosh_pos t
    field_simp
  have hkt : ksProxy u*t = u := by
    rw [ks_proxy_artanh hu]
    exact div_mul_cancel₀ _ ht.ne'
  have h : signMoment u s = cosh (t+s)/cosh t := by
    rw [eq_div_iff (cosh_pos t).ne',cosh_add,he,signMoment,cosh_eq s,sinh_eq s]
    ring
  rw [h,← log_le_log_iff (div_pos (cosh_pos _) (cosh_pos _)) (exp_pos _),
    log_div (cosh_pos _).ne' (cosh_pos _).ne',log_exp]
  have hh := log_cosh_tangent ht (t+s)
  rw [hk] at hh
  linarith only [hh,congrArg (fun x => x*s) hkt]

theorem ks_moment_signed {u : ℝ} (hu : |u| < 1) (s : ℝ) :
    signMoment u s ≤ exp (u*s+ksProxy |u| *s^2/2) := by
  rcases lt_trichotomy u 0 with h|h|h
  · have he : signMoment u s = signMoment (-u) (-s) := by
      unfold signMoment
      rw [neg_neg]
      ring
    rw [he,abs_of_neg h]
    have h' := ks_moment ⟨neg_pos.mpr h,by linarith [(abs_lt.mp hu).1]⟩ (-s)
    simpa only [neg_mul_neg,neg_sq] using h'
  · subst u
    simpa [ksProxy] using signMoment_zero s
  · rw [abs_of_pos h]
    exact ks_moment ⟨h,(abs_lt.mp hu).2⟩ s

end
open Lean Elab Command in
run_cmd do
  for result in #[``ks_moment,``ks_moment_signed,``signMoment_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
