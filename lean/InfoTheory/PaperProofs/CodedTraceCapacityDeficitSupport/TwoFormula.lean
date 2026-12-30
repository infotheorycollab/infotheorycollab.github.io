import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoBinomial

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge
noncomputable section

def mixedMass (q : ℝ) (T : ℕ) := (2*q-q^2)^T - 2*q^T + q^(2*T)
def weight (a : ℝ) (k : ℕ) := a * 2^k + (1-a)
def entropyThree (x y z : ℝ) := negPLogP x + negPLogP y + negPLogP z

/-- The sum is indexed by k+1 in {1,...,T}. -/
def twoFormula (q : ℝ) (T : ℕ) (a : ℝ) :=
  (1-q^(2*T)) * (1 + binaryEntropy a) - (1-a) * mixedMass q T -
  2 * ∑ k ∈ Finset.range T, ((T.choose (k+1):ℝ) * q^(2*T-(k+1)) * (1-q)^(k+1)) *
    weight a k * entropyThree (a * 2^k / weight a k)
      ((1-a)/(2*weight a k)) ((1-a)/(2*weight a k))

theorem weighted_entropy_three {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    weight a k * entropyThree (a * 2^k / weight a k)
      ((1-a)/(2*weight a k)) ((1-a)/(2*weight a k)) =
    mergeLoss (2^k * a) (1-a) + (1-a) := by
  have ha₀ := ha.1
  have hc := sub_nonneg.mpr ha.2
  have hw : 0 < weight a k := by
    unfold weight
    linarith [le_mul_of_one_le_right ha₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))]
  let w := weight a k
  let x := a * 2^k / w
  let y := (1-a)/(2*w)
  have hx : 0 ≤ x := div_nonneg (by positivity) hw.le
  have hy : 0 ≤ y := div_nonneg hc (mul_nonneg (by norm_num) hw.le)
  have hw' : 0 < w := hw
  have he : x + y + y + 0 = 1 := by
    unfold x y
    field_simp
    unfold w weight
    ring
  have h₁ : w * x = 2^k * a := by unfold x; field_simp
  have h₂ : w * y = (1-a)/2 := by unfold y; field_simp
  have h := loss_scale hx hy hy (le_refl (0:ℝ)) hw'.le
  rw [h₁,h₂,mul_zero,loss_three hc] at h
  rw [h]
  change w * entropyThree x y y = _
  unfold loss entropyThree
  rw [he,negPLogP_zero,show negPLogP 1 = 0 by simp [negPLogP,log2]]
  ring

theorem sum_coeff_pos_indices (q : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, traceCoeff q T (k+1) = q^T - (q^2)^T := by
  have h := traceSum_one q T
  rw [traceSum_split] at h
  simp only [mul_one] at h
  linarith

def singletonLoss (q : ℝ) (T : ℕ) (a : ℝ) :=
  ∑ k ∈ Finset.range T, traceCoeff q T (k+1) * mergeLoss (2^k*a) (1-a)

theorem twoFormula_expand (q : ℝ) (T : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    twoFormula q T a =
      (1-(q^2)^T)*(1+binaryEntropy a) - (1-a)*((2*q-q^2)^T-(q^2)^T) -
      2*singletonLoss q T a := by
  have he (k : ℕ) (hk : k ∈ Finset.range T) :
      ((T.choose (k+1):ℝ) * q^(2*T-(k+1)) * (1-q)^(k+1)) *
        weight a k * entropyThree (a * 2^k / weight a k)
        ((1-a)/(2*weight a k)) ((1-a)/(2*weight a k)) =
      traceCoeff q T (k+1) * mergeLoss (2^k*a) (1-a) + traceCoeff q T (k+1) * (1-a) := by
    rw [mul_assoc _ (weight a k),weighted_entropy_three ha,
      traceCoeff_printed q T (k+1) (Finset.mem_range.mp hk),mul_add]
  unfold twoFormula mixedMass singletonLoss
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.sum_mul,sum_coeff_pos_indices,
    pow_mul]
  ring

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)

private theorem closed_loss (T : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    totalLoss q hq hq' T (a/2) ((1-a)/2) ((1-a)/2) (a/2) =
      (1-a) * (2*q-q^2)^T + 2 * mergeSum q T (a/2) (1-a) +
      (q^2)^T * (1 + binaryEntropy a - (1-a) - 2*mergeLoss (a/2) (1-a)) := by
  induction T with
  | zero =>
    rw [totalLoss_zero,loss_symmetric ha]
    simp [mergeSum,traceSum,traceCoeff]
  | succ T ih =>
    have hp := ha.1
    have hc := sub_nonneg.mpr ha.2
    have hx : 0 ≤ a/2 := by positivity
    have hy : 0 ≤ (1-a)/2 := by positivity
    obtain ⟨h₁,h₂⟩ := two_three_loss q hq hq' T (by positivity : 0 ≤ 2*(a/2)) hc
    rw [totalLoss_step q hq hq' T hx hy hy hx,ih,h₁,h₂,mergeSum_step,pow_succ,pow_succ]
    ring

theorem two_exact (T : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (traceDMC q hq hq' T 2).mutualInfo (twoPrior a ha) = twoFormula q T a := by
  have h : mergeSum q T (a/2) (1-a) =
      singletonLoss q T a + (q^2)^T * mergeLoss (a/2) (1-a) := by
    rw [mergeSum,traceSum_split,singletonLoss]
    simp only [pow_zero,one_mul,pow_succ,show ∀ z : ℝ, z * 2 * (a/2) = z*a by intro z; ring]
  rw [two_mutualInfo q hq hq' T ha,closed_loss q hq hq' T ha,h,twoFormula_expand q T ha]
  ring

/-- Theorem 3(a), including existence of a maximizer. -/
theorem two_capacity (T : ℕ) :
    traceCapacity q hq hq' T ≤ (traceDMC q hq hq' T 2).capacity / 2 ∧
    IsGreatest (twoFormula q T '' Set.Icc (0:ℝ) 1) (traceDMC q hq hq' T 2).capacity := by
  refine ⟨by simpa using traceCapacity_le_block q hq hq' T (by decide : 0 < 2),?_,?_⟩
  · obtain ⟨a,ha,h⟩ := two_symmetric_max q hq hq' T
    exact ⟨a,ha,(two_exact q hq hq' T ha).symm.trans h⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [← two_exact q hq hq' T ha]
    exact Known.mutualInfo_le_capacity _ _

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``weighted_entropy_three,``sum_coeff_pos_indices,
      ``twoFormula_expand,``two_exact,``two_capacity] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
