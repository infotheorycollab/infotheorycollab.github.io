import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.EchoIgnoring
import Mathlib.Tactic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m : ℕ}

abbrev Word (m : ℕ) := Fin m → Bool

def wordKernel (p : ℝ) (x y : Word m) := ∏ t, if y t = x t then 1-p else p

def midpointKernel (p : ℝ) (x z y : Word m) :=
  ∏ t, if x t = z t then (if y t = x t then 1-p else p) else 1/2

def wordDistance (x z : Word m) := ∑ t, if x t = z t then (0:ℕ) else 1

def bscB (p : ℝ) := -log (2*sqrt (p*(1-p)))

theorem word_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (x y : Word m) : 0 ≤ wordKernel p x y :=
  Finset.prod_nonneg fun _ _ => by split <;> linarith [hp.1,hp.2]

theorem word_mass (p : ℝ) (x : Word m) : ∑ y, wordKernel p x y = 1 := echo_kernel_sum _ _ _

theorem midpoint_nonneg {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (x z y : Word m) :
    0 ≤ midpointKernel p x z y :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith [hp.1,hp.2]

theorem midpoint_mass (p : ℝ) (x z : Word m) : ∑ y, midpointKernel p x z y = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun t b => if x t = z t then (if b = x t then 1-p else p) else 1/2)
  rw [Fintype.piFinset_univ] at h
  refine h.symm.trans (Finset.prod_eq_one ?_)
  intro t _
  cases x t <;> cases z t <;> norm_num [Fintype.sum_bool]

theorem word_overlap {p : ℝ} (hp : 0 < p ∧ p < 1) (x z y : Word m) :
    sqrt (wordKernel p x y * wordKernel p z y) =
      exp (-(wordDistance x z : ℝ)*bscB p)*midpointKernel p x z y := by
  have h : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have he : exp (-bscB p) = 2*sqrt (p*(1-p)) := by
    rw [bscB,neg_neg,exp_log (by positivity)]
  unfold wordKernel wordDistance midpointKernel
  rw [← Finset.prod_mul_distrib,sqrt_prod _ (by
    intro t _
    split_ifs <;> exact mul_nonneg (by linarith [hp.1,hp.2]) (by linarith [hp.1,hp.2]))]
  rw [neg_mul,neg_mul_eq_mul_neg, Nat.cast_sum,Finset.sum_mul, Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro t _
  have hp' := sub_nonneg.mpr hp.2.le
  cases x t <;> cases z t <;> cases y t <;>
    simp [he,sqrt_mul_self hp.1.le,sqrt_mul_self hp',mul_comm (1-p) p] <;> ring

theorem antipodal_overlap {p : ℝ} (hp : 0 < p ∧ p < 1) (l : ℕ) :
    ∑ y : Word l, sqrt (wordKernel p (fun _ => true) y * wordKernel p (fun _ => false) y) =
      exp (-(l:ℝ)*bscB p) := by
  simp_rw [word_overlap hp]
  rw [← Finset.mul_sum,midpoint_mass,mul_one]
  simp [wordDistance]

end
open Lean Elab Command in
run_cmd do
  for result in #[``word_nonneg,``word_mass,``midpoint_nonneg,``antipodal_overlap] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
