import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GVCenter

/-! Under the geometric-mean experiment the log likelihood ratio
has a subgaussian moment bound. This avoids parity and exact ties. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real
variable {p t : ℝ} {n : ℕ}

def bitW (p : ℝ) (x y : Bool) := if y=x then 1-p else p

def bitM (p : ℝ) (x z y : Bool) := if x=z then bitW p x y else 1/2

def affinity (p : ℝ) (x z : Word n) := exp (-(wordDistance x z : ℝ)*bscB p)

theorem bit_pos (hp : 0 < p ∧ p < 1) (x y : Bool) : 0 < bitW p x y := by
  unfold bitW
  split <;> linarith [hp.1,hp.2]

theorem kernel_pos (hp : 0 < p ∧ p < 1) (x y : Word n) : 0 < wordKernel p x y :=
  Finset.prod_pos fun _ _ => bit_pos hp _ _

theorem bit_moment (hp : 0 < p ∧ p < 1) (x z : Bool) (t : ℝ) :
    ∑ y, bitM p x z y * exp (t*(log (bitW p x y)-log (bitW p z y))) ≤
      exp ((t*gvSlope p)^2/2) := by
  have h := cosh_le_exp_half_sq (t*gvSlope p)
  have hp' := sub_pos.mpr hp.2
  rw [gvSlope,log_div hp'.ne' hp.1.ne'] at h ⊢
  rw [cosh_eq] at h
  have he : t*(log p-log (1-p)) = -(t*(log (1-p)-log p)) := by ring
  cases x <;> cases z <;>
    norm_num [bitW,bitM,Fintype.sum_bool,he] <;>
    first | linarith only [h] | positivity

theorem midpoint_moment (hp : 0 < p ∧ p < 1) (x z : Word n) (t : ℝ) :
    ∑ y, midpointKernel p x z y * exp (t*(log (wordKernel p x y)-log (wordKernel p z y))) ≤
      exp (n*((t*gvSlope p)^2/2)) := by
  let f := fun (k : Fin n) (b : Bool) => bitM p (x k) (z k) b *
    exp (t*(log (bitW p (x k) b)-log (bitW p (z k) b)))
  have he (y : Word n) :
      midpointKernel p x z y * exp (t*(log (wordKernel p x y)-log (wordKernel p z y))) =
      ∏ k, f k (y k) := by
    have hl (u : Word n) : log (wordKernel p u y) = ∑ k, log (bitW p (u k) (y k)) := by
      exact log_prod (fun k _ => (bit_pos hp (u k) (y k)).ne')
    rw [midpointKernel,hl,hl,← Finset.sum_sub_distrib,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
    rfl
  have hh := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at hh
  simp_rw [he]
  rw [← hh,exp_nat_mul]
  have hh' : (∏ _i : Fin n, exp ((t*gvSlope p)^2/2)) = exp ((t*gvSlope p)^2/2)^n := by simp
  rw [← hh']
  refine Finset.prod_le_prod₀ ?_ (fun i _ => bit_moment hp (x i) (z i) t)
  intro i _
  refine Finset.sum_nonneg fun b _ => mul_nonneg ?_ (exp_pos _).le
  unfold bitM
  split
  · exact (bit_pos hp _ _).le
  norm_num

def tailCost (p t a : ℝ) := (t*gvSlope p)^2/2-2*a*t

theorem slack_pos (p : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ tailCost p t a < 0 := by
  let t := a/(1+(gvSlope p)^2)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(1+(gvSlope p)^2) = a := div_mul_cancel₀ _ (by positivity)
  refine ⟨t,ht,?_⟩
  unfold tailCost
  nlinarith only [mul_pos ht ha, sq_nonneg t,congrArg (fun x => t*x) he]

def excess (p t a : ℝ) (x z y : Word n) :=
  affinity p x z * (midpointKernel p x z y *
    exp (t*(log (wordKernel p x y)-log (wordKernel p z y)))) * exp (-2*(n:ℝ)*a*t)

theorem excess_nonneg (hp : 0 < p ∧ p < 1) (t a : ℝ) (x z y : Word n) :
    0 ≤ excess p t a x z y :=
  mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg
    (midpoint_nonneg ⟨hp.1.le,hp.2.le⟩ x z y) (exp_pos _).le)) (exp_pos _).le

theorem total_excess (hp : 0 < p ∧ p < 1) (t a : ℝ) (x z : Word n) :
    ∑ y, excess p t a x z y ≤ affinity p x z * exp (n*tailCost p t a) := by
  unfold excess
  rw [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (midpoint_moment hp x z t) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,tailCost]
  congr 1
  ring

theorem pointwise_tail (hp : 0 < p ∧ p < 1) (ht : 0 < t) (a : ℝ) (x z y : Word n) :
    sqrt (wordKernel p x y * wordKernel p z y) ≤
      exp (n*a)*wordKernel p z y + excess p t a x z y := by
  have hx := kernel_pos hp x y
  have hz := kernel_pos hp z y
  by_cases h : log (wordKernel p x y)-log (wordKernel p z y) ≤ 2*n*a
  · refine le_add_of_le_of_nonneg ?_ (excess_nonneg hp _ _ _ _ _)
    rw [← log_le_log_iff (sqrt_pos.mpr (mul_pos hx hz)) (mul_pos (exp_pos _) hz),
      log_sqrt (mul_nonneg hx.le hz.le),log_mul hx.ne' hz.ne',log_mul (exp_pos _).ne' hz.ne',log_exp]
    linarith only [h]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [word_overlap hp,excess,← mul_assoc, mul_assoc _ (exp _) (exp _),← exp_add]
  refine le_mul_of_one_le_right (mul_nonneg (exp_pos _).le
    (midpoint_nonneg ⟨hp.1.le,hp.2.le⟩ _ _ _)) (one_le_exp ?_)
  linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) ht.le]

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``bit_pos,``kernel_pos,``bit_moment,``midpoint_moment,``slack_pos,
      ``excess_nonneg,``total_excess,``pointwise_tail] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
