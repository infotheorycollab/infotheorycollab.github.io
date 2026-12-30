import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.WordOverlap

/-! A weighted square identity for the pair experiment. The posterior
second-moment approach is inspired by "When the pair bound gives the decoding
exponent", https://itsdavis.com/solved-conjectures/results/bsc-reliability/proof/
(December 2026). Here the weights are arbitrary and no tie event is used. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
namespace Posterior
open Real
variable {M : ℕ}

def sign (x : Bool) : ℝ := if x then 1 else -1

def score (x y : Bool) (a : ℝ) := (if x=y then 0 else 2*a-1/2) - a^2

theorem score_pair (x y : Bool) (a b : ℝ) :
    score x y a + score y x b =
      -(sign x*(a-1/2)-sign y*(b-1/2))^2 - 2*(sign x*a)*(sign y*b) := by
  cases x <;> cases y <;> norm_num [score,sign] <;> ring

theorem square_bound (x : Fin M → Bool) (w f : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, ∑ j, w i*w j*score (x i) (x j) (f i)) ≤ 0 := by
  let g := fun i => w i*(sign (x i)*f i)
  have he (i j) : w i*w j*score (x i) (x j) (f i) + w j*w i*score (x j) (x i) (f j) ≤
      -2*g i*g j := by
    rw [mul_comm (w j) (w i),← mul_add,score_pair,mul_sub]
    have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i) (hw j))
      (neg_nonpos.mpr (sq_nonneg (sign (x i)*(f i-1/2)-sign (x j)*(f j-1/2))))
    dsimp [g]
    linarith only [hh]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at ht
  rw [Finset.sum_comm (f:=fun i j => w j*w i*score (x j) (x i) (f j))] at ht
  linarith only [ht,sq_nonneg (∑ i, g i)]

theorem charge_winner (x : Fin M → Bool) (w f : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (u : Fin M) :
    (∑ i, ∑ j, if i=j then 0 else w i*w j*score (x i) (x j) (f i)) ≤
      (∑ i, if u ≠ i then (w i)^2 else 0) +
        ∑ i, ∑ j, if i=j then 0 else if u=i then w i*w j else 0 := by
  let g := fun i => if u=i then 0 else f i
  have he (i j) :
      (if i=j then 0 else w i*w j*score (x i) (x j) (f i)) ≤
        w i*w j*score (x i) (x j) (g i) +
        (if i=j then (if u ≠ i then (w i)^2 else 0) else 0) +
        (if i=j then 0 else if u=i then w i*w j else 0) := by
    by_cases h : i=j
    · subst j
      by_cases hu : u=i
      · simp [score,g,hu]
      simp only [g,ite_eq_right hu,score,↓reduceIte,hu,ne_eq,not_false_eq_true]
      have hh : (f i)^2 ≤ 1 := by nlinarith [(hf i).1,(hf i).2]
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (w i))]
    by_cases hu : u=i
    · simp only [g,h,hu,↓reduceIte,add_zero]
      have hs : score (x i) (x j) (f i) ≤ score (x i) (x j) 0 + 1 := by
        unfold score
        split <;> nlinarith [sq_nonneg (f i-1),sq_nonneg (f i)]
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hs (mul_nonneg (hw i) (hw j))
    simp [g,h,hu]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at ht
  exact ht.trans (add_le_add_left (add_le_of_nonpos_left (square_bound x w g hw)) _)

end Posterior
end
open Lean Elab Command Posterior in
run_cmd do
  for result in #[``score_pair,``square_bound,``charge_winner] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
