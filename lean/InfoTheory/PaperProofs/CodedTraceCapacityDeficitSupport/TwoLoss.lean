import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoPrior

/-! Unnormalized conditional entropy of four nonnegative masses. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel
noncomputable section

def loss (a b c d : ℝ) :=
  negPLogP a + negPLogP b + negPLogP c + negPLogP d - negPLogP (a+b+c+d)

def mergeLoss (a c : ℝ) := negPLogP a + negPLogP c - negPLogP (a+c)

theorem loss_scale {a b c d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    loss (s*a) (s*b) (s*c) (s*d) = s * loss a b c d := by
  unfold loss
  rw [← mul_add,← mul_add,← mul_add, negPLogP_mul hs ha,negPLogP_mul hs hb,
    negPLogP_mul hs hc,negPLogP_mul hs hd,negPLogP_mul hs (by positivity)]
  ring

theorem halves {c : ℝ} (hc : 0 ≤ c) :
    negPLogP (c/2) + negPLogP (c/2) = negPLogP c + c := by
  have hp : negPLogP (1/2) = 1/2 := by
    norm_num [negPLogP,log2,Real.log_div]
  rw [show c/2=c*(1/2) by ring,negPLogP_mul hc (by norm_num),hp]
  ring

theorem loss_three {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    loss a (c/2) (c/2) 0 = mergeLoss a c + c := by
  unfold loss mergeLoss
  rw [show a + c/2 + c/2 + 0 = a+c by ring, negPLogP_zero]
  linarith [halves hc]

theorem loss_symmetric {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    loss (a/2) ((1-a)/2) ((1-a)/2) (a/2) = 1 + binaryEntropy a := by
  unfold loss binaryEntropy
  rw [show a/2 + (1-a)/2 + (1-a)/2 + a/2 = 1 by ring]
  have hone : negPLogP 1 = 0 := by simp [negPLogP, log2]
  linarith [halves ha.1,halves (sub_nonneg.mpr ha.2)]

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)

def totalLoss (T : ℕ) (a b c d : ℝ) :=
  let W := traceDMC q hq hq' T 2
  ∑ y, loss (a * W.trans (word false false) y) (b * W.trans (word false true) y)
    (c * W.trans (word true false) y) (d * W.trans (word true true) y)

theorem totalLoss_scale (T : ℕ) {a b c d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    totalLoss q hq hq' T (s*a) (s*b) (s*c) (s*d) = s * totalLoss q hq hq' T a b c d := by
  unfold totalLoss
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [mul_assoc]
  exact loss_scale (mul_nonneg ha (DMC.nonneg _ _ _)) (mul_nonneg hb (DMC.nonneg _ _ _))
    (mul_nonneg hc (DMC.nonneg _ _ _)) (mul_nonneg hd (DMC.nonneg _ _ _)) hs

theorem totalLoss_zero (a b c d : ℝ) :
    totalLoss q hq hq' 0 a b c d = loss a b c d := by
  simp [totalLoss,traceDMC]

theorem two_mutualInfo (T : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (traceDMC q hq hq' T 2).mutualInfo (twoPrior a ha) =
    1 + binaryEntropy a - totalLoss q hq hq' T (a/2) ((1-a)/2) ((1-a)/2) (a/2) := by
  let P := twoPrior a ha
  let W := traceDMC q hq hq' T 2
  have he : shannonEntropy P = 1 + binaryEntropy a := by
    rw [← loss_symmetric ha,shannonEntropy,two_sum]
    simp [P,twoPrior,word,loss,show a/2+(1-a)/2+(1-a)/2+a/2 = 1 by ring,
      show negPLogP 1 = 0 by simp [negPLogP,log2]]
  change mutualInfo (W.joint P) = _
  rw [mutualInfo,Known.shannonEntropy_joint_fst, he, show ∀ x y z : ℝ, x + y - z = x - (z-y) by intros; ring]
  congr 1
  rw [shannonEntropy,shannonEntropy,Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ x, negPLogP (P.pmf x * W.trans x y)) -
    negPLogP (∑ x, P.pmf x * W.trans x y) = _
  rw [two_sum,two_sum]
  simp [P,twoPrior,word,W,loss]

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``loss_scale,``halves,``loss_three,``loss_symmetric,
      ``totalLoss_scale,``totalLoss_zero,``two_mutualInfo] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
