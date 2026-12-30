import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TaylorBounds

/-! Extrapolate a cubic from four positive arguments. A uniform holomorphic bound controls the discrepancy at the negative test point without assuming the proxy has vanishing first derivative. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular

variable {n : ℕ}

open Gevrey

def cubicEval (a b c e x : ℝ) := a + b*x + c*x^2 + e*x^3

theorem cubic_reflection (a b c e t : ℝ) :
    cubicEval a b c e (-t) =
      10*cubicEval a b c e t - 20*cubicEval a b c e (2*t) +
        15*cubicEval a b c e (3*t) - 4*cubicEval a b c e (4*t) := by
  unfold cubicEval
  ring

def jetEval (F : ℂ → ℂ) :=
  cubicEval (coefficient F 0).re (coefficient F 1).re (coefficient F 2).re (coefficient F 3).re

theorem jetEval_trunc (F : ℂ → ℂ) (x : ℝ) :
    (trunc F 4 x).re = jetEval F x := by
  simp only [trunc,sum_range_succ,sum_range_zero,pow_zero,mul_one,zero_add,pow_one,
    ← Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  rfl

theorem jetEval_bound {F : ℂ → ℂ} {R C x : ℝ} (h : DiskBound F R C)
    (hs : 4*R^5 ≤ R/2) (hx : |x| ≤ 4*R^5) :
    |(F x).re - jetEval F x| ≤ 512*C*R^16 := by
  have hr := h.radius
  have hc := h.nonneg
  rw [← jetEval_trunc,← Complex.sub_re]
  have hu : ‖(x:ℂ)‖ ≤ 4*R^5 := by simpa using hx
  refine ((Complex.abs_re_le_norm _).trans (h.remainder (hu.trans hs) 4)).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hu hr.le) 4) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem cubic_lower {F : ℂ → ℂ} {R C D a b c : ℝ} (h : DiskBound F R C)
    (hs : 4*R^5 ≤ R/2) (hp : 0 ≤ (F (-(R^5:ℝ):ℝ)).re)
    (he : ∀ x : ℝ, 0 < x → x ≤ 4*R^5 →
      |(F x).re - cubicEval 0 a b c x| ≤ D*R^16) :
    -(49*D + 25600*C)*R^16 ≤ cubicEval 0 a b c (-(R^5)) := by
  have hr := h.radius
  have ht : 0 < R^5 := by positivity
  have hh (x : ℝ) (hx : 0 < x) (hu : x ≤ 4*R^5) :
      |jetEval F x - cubicEval 0 a b c x| ≤ (D+512*C)*R^16 := by
    have hw := jetEval_bound h hs (show |x| ≤ 4*R^5 by rwa [abs_of_pos hx])
    have hv := he x hx hu
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hw).2,(abs_le.mp hv).1],
      by linarith [(abs_le.mp hw).1,(abs_le.mp hv).2]⟩
  have h1 := abs_le.mp (hh (R^5) ht (by linarith))
  have h2 := abs_le.mp (hh (2*R^5) (by positivity) (by linarith))
  have h3 := abs_le.mp (hh (3*R^5) (by positivity) (by linarith))
  have h4 := abs_le.mp (hh (4*R^5) (by positivity) le_rfl)
  have hn := (abs_le.mp (jetEval_bound h hs
    (show |-(R^5)| ≤ 4*R^5 by rw [abs_neg,abs_of_pos ht]; linarith))).2
  have hf : jetEval F (-(R^5)) = 10*jetEval F (R^5) - 20*jetEval F (2*R^5) +
      15*jetEval F (3*R^5) - 4*jetEval F (4*R^5) := cubic_reflection _ _ _ _ _
  rw [cubic_reflection]
  linarith only [hp,hn,hf,h1.2,h2.1,h3.2,h4.1]

open Lean in
run_cmd do
  for nm in #[``cubic_reflection,``jetEval_trunc,``jetEval_bound,``cubic_lower] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
