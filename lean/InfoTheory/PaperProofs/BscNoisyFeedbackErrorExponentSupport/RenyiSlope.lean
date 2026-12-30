import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Set
noncomputable section

def renyiLimit (p c : ℝ) := (1-p)*cosh (2*p*c) + p*cosh (2*(1-p)*c)

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hd (y : ℝ) : HasDerivAt (fun t => t * cosh t - sinh t) (y*sinh y) y := by
    convert (((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)) using 1
    ring
  have hm : MonotoneOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    have h : 0 ≤ y := (show y ∈ Ici 0 from interior_subset hy)
    exact mul_nonneg h (sinh_nonneg_iff.mpr h)
  simpa using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem log_one_shift_lower {r x : ℝ} (hr : 0 < r ∧ r ≤ 1/2) (hx : |x| ≤ r) :
    x-2*r^2 ≤ log (1+x) := by
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have hp : 0 < 1+x := by linarith [hr.2]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hh : (1+x)⁻¹ ≤ 1-x+2*r^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    have hh' : x^2 ≤ r^2 := by nlinarith [sq_abs x,abs_nonneg x]
    linarith only [hh',mul_le_mul_of_nonneg_right
      (show (1:ℝ)/2 ≤ 1+x by linarith [hr.2]) (sq_nonneg r)]
  linarith only [h,hh]

theorem renyi_shift {r c x y : ℝ} (hr : 0 < r ∧ r ≤ 1/2) (hc : 0 < c)
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    (1+x)^(1+c/r)/(1+y)^(1+c/r-1) ≤
      (1+x)*exp ((x-y)*c/r) * exp (2*c*r) := by
  have hp : 0 < 1+x := by linarith [(abs_le.mp hx).1,hr.2]
  have hq : 0 < 1+y := by linarith [(abs_le.mp hy).1,hr.2]
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := log_one_shift_lower hr hy
  rw [rpow_add hp, rpow_one,show 1+c/r-1 = c/r by ring,
    rpow_def_of_pos hp,rpow_def_of_pos hq,mul_div_assoc,mul_assoc,← exp_add,← exp_sub]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [exp_le_exp]
  have h₃ := mul_le_mul_of_nonneg_right (show log (1+x)-log (1+y) ≤ x-y+2*r^2 by linarith) (div_pos hc hr.1).le
  rw [sub_mul] at h₃
  refine h₃.trans_eq ?_
  have h₄ := hr.1
  field_simp

theorem renyi_limit_pos {p : ℝ} (hp : 0 < p ∧ p < 1) (c : ℝ) : 0 < renyiLimit p c :=
  add_pos (mul_pos (sub_pos.mpr hp.2) (cosh_pos _)) (mul_pos hp.1 (cosh_pos _))

theorem renyi_phi_upper {p q c : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hr : 0 < 1-2*q ∧ 1-2*q ≤ 1/2) (hc : 0 < c) :
    renyiPhi p q (1+c/(1-2*q)) ≤ renyiLimit p c * exp (4*c*(1-2*q)) := by
  let r := 1-2*q
  let a := 1-2*p
  have hr' : 0 < r ∧ r ≤ 1/2 := hr
  have ha : 0 < a := by unfold a; linarith [hp.2]
  have hb : a ≤ 1 := by unfold a; linarith [hp.1]
  have h₀ : 0 < 1-p := by linarith [hp.2]
  have hx : |a*r| ≤ r := by rw [abs_of_pos (mul_pos ha hr'.1)]; nlinarith [hr'.1]
  have hx' : |-(a*r)| ≤ r := by simpa using hx
  have hy : |r| ≤ r := (abs_of_pos hr'.1).le
  have hy' : |-r| ≤ r := by simpa using hy
  have h₁ := renyi_shift hr' hc hx hy
  have h₂ := renyi_shift hr' hc hx' hy'
  have h₃ := renyi_shift hr' hc hx hy'
  have h₄ := renyi_shift hr' hc hx' hy
  have h₅ := hr'.1
  rw [show (a*r-r)*c/r = -(2*p*c) by unfold a; field_simp; ring] at h₁
  rw [show (-(a*r)- -r)*c/r = 2*p*c by unfold a; field_simp; ring] at h₂
  rw [show (a*r- -r)*c/r = 2*(1-p)*c by unfold a; field_simp; ring] at h₃
  rw [show (-(a*r)-r)*c/r = -(2*(1-p)*c) by unfold a; field_simp; ring] at h₄
  simp only [← sub_eq_add_neg] at h₂ h₃ h₄
  have hA := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0 ≤ (1-p)/2 by positivity)
  have hB := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (show 0 ≤ p/2 by linarith [hp.1])
  let X := 2*p*c
  let Y := 2*(1-p)*c
  have hX : 0 ≤ X := by unfold X; have := hp.1; positivity
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hu : (cosh X - a*r*sinh X) ≤ cosh X * exp (2*c*r) := by
    refine (sub_le_self _ (mul_nonneg (mul_pos ha h₅).le (sinh_nonneg_iff.mpr hX))).trans ?_
    exact le_mul_of_one_le_right (cosh_pos _).le (one_le_exp (by positivity))
  have hv : (cosh Y + a*r*sinh Y) ≤ cosh Y * exp (2*c*r) := by
    have hS := mul_le_mul_of_nonneg_left (sinh_le_mul_cosh hY) (mul_pos ha h₅).le
    have hT : a*r*Y ≤ 2*c*r := by
      have h := mul_le_mul_of_nonneg_right (show a*(1-p) ≤ 1 by nlinarith [hp.1]) (mul_pos hc h₅).le
      unfold Y
      linarith only [h]
    linarith only [hS,mul_le_mul_of_nonneg_right hT (cosh_pos Y).le,
      mul_le_mul_of_nonneg_left (add_one_le_exp (2*c*r)) (cosh_pos Y).le]
  have H := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hu h₀.le) (mul_le_mul_of_nonneg_left hv hp.1.le))
    (exp_pos (2*c*r)).le
  change renyiPhi p q (1+c/r) ≤ ((1-p)*cosh X + p*cosh Y) * exp (4*c*r)
  rw [show 4*c*r = 2*c*r+2*c*r by ring,exp_add]
  unfold renyiPhi
  unfold X Y at H ⊢
  simp only [cosh_eq,sinh_eq] at H ⊢
  unfold a r at *
  linarith only [H,hA,hB]
end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``renyi_phi_upper
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "renyi_phi_upper depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
