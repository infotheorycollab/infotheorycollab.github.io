import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoFormula

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

private theorem mergeLoss_double {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    mergeLoss x c ≤ mergeLoss (2*x) c := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  have hp : 0 < x+c := by positivity
  let r := x/(x+c)
  let s := c/(x+c)
  have hr : 0 ≤ r := div_nonneg hx hp.le
  have hs : 0 ≤ s := div_nonneg hc hp.le
  have hsum : r+s=1 := by unfold r s; field_simp
  have ht : 0 ≤ 2*x+c := by positivity
  have h₁ := Real.concaveOn_negMulLog.2 hx ht hs hr ((add_comm s r).trans hsum)
  have h₂ := Real.concaveOn_negMulLog.2 hx ht hr hs hsum
  have h₃ : s*x + r*(2*x+c) = 2*x := by unfold s r; field_simp; ring
  have h₄ : r*x + s*(2*x+c) = x+c := by unfold s r; field_simp; ring
  simp only [smul_eq_mul,h₃,h₄] at h₁ h₂
  unfold mergeLoss
  rw [Known.negPLogP_eq_negMulLog hx, Known.negPLogP_eq_negMulLog hp.le,
    Known.negPLogP_eq_negMulLog ht,Known.negPLogP_eq_negMulLog (by positivity : 0 ≤ 2*x)]
  have he : Real.negMulLog x + Real.negMulLog (2*x+c) ≤
      Real.negMulLog (2*x) + Real.negMulLog (x+c) := by
    linarith [congrArg (fun z => z * (Real.negMulLog x + Real.negMulLog (2*x+c))) hsum]
  have hl := div_le_div_of_nonneg_right he (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  rw [add_div,add_div] at hl
  linarith

theorem mergeLoss_upper_step {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    mergeLoss (2*x) c ≤ mergeLoss x c + c := by
  have h := midpoint_entropy x (x+c) hx (by positivity)
  rw [show x+(x+c)=2*x+c by ring] at h
  have h₁ := halves (by positivity : 0 ≤ 2*x)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁
  unfold mergeLoss
  linarith [halves (by positivity : 0 ≤ 2*x+c)]

theorem mergeLoss_bounds {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    binaryEntropy a ≤ mergeLoss (2^k*a) (1-a) ∧
    mergeLoss (2^k*a) (1-a) ≤ binaryEntropy a + k*(1-a) := by
  have hp := ha.1
  have hc := sub_nonneg.mpr ha.2
  induction k with
  | zero =>
    simp [mergeLoss,binaryEntropy,show negPLogP 1 = 0 by simp [negPLogP,log2]]
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    exact ⟨ih.1.trans (mergeLoss_double (by positivity) hc),
      (mergeLoss_upper_step (by positivity) hc).trans (by linarith [ih.2])⟩

theorem singleton_bounds {q a : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
    (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (q^T-(q^2)^T) * binaryEntropy a ≤ singletonLoss q T a ∧
    singletonLoss q T a ≤ (q^T-(q^2)^T) * (binaryEntropy a + T*(1-a)) := by
  have hr := sub_nonneg.mpr hq'
  have hc := sub_nonneg.mpr ha.2
  rw [← sum_coeff_pos_indices,Finset.sum_mul,Finset.sum_mul,singletonLoss]
  constructor
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mergeLoss_bounds ha k).1
      (by unfold traceCoeff; positivity)
  · apply Finset.sum_le_sum
    intro k hk
    apply mul_le_mul_of_nonneg_left _ (by unfold traceCoeff; positivity)
    exact (mergeLoss_bounds ha k).2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hk).le) hc) _)

private theorem entropy_three_quarters : binaryEntropy (3/4) < 1 := by
  rw [Known.binaryEntropy_eq_binEntropy_div (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num),
    div_lt_one (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact Real.binEntropy_lt_log_two.mpr (by norm_num)

private theorem entropy_decreases {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (h : 3/4 < a) :
    binaryEntropy a ≤ binaryEntropy (3/4) := by
  rw [Known.binaryEntropy_eq_binEntropy_div ha.1 ha.2,
    Known.binaryEntropy_eq_binEntropy_div (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)]
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictAntiOn ⟨by norm_num,by norm_num⟩
      ⟨by norm_num; linarith,ha.2⟩ h).le (Real.log_pos (by norm_num : (1:ℝ)<2)).le

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1)
include hq hq'

theorem two_gap_strong (T : ℕ) (hT : 0 < T) :
    (traceDMC q hq.le hq'.le T 2).capacity / 2 ≤
      (1-q^T) - min ((1-q^T)^2*(1-binaryEntropy (3/4))) (((2*q-q^2)^T-(q^2)^T)/4)/2 := by
  obtain ⟨a,ha,he⟩ := (two_capacity q hq.le hq'.le T).2.1
  rw [← he,twoFormula_expand q T ha]
  have hc := sub_nonneg.mpr ha.2
  have hs := (singleton_bounds hq.le hq'.le T ha).1
  have hp : 0 < (2*q-q^2)^T-(q^2)^T :=
    sub_pos.mpr (pow_lt_pow_left₀ (by nlinarith) (sq_nonneg _) hT.ne')
  have hpow : (q^2)^T = (q^T)^2 := by rw [← pow_mul, Nat.mul_comm,pow_mul]
  have h := mul_nonneg (sq_nonneg (1-q^T)) (sub_nonneg.mpr (Known.binaryEntropy_le_one ha.1 ha.2))
  rcases le_or_gt a (3/4) with hh|hh
  · have hm := min_le_right ((1-q^T)^2*(1-binaryEntropy (3/4)))
      (((2*q-q^2)^T-(q^2)^T)/4)
    have hu := mul_le_mul_of_nonneg_right (show 1/4 ≤ 1-a by linarith) hp.le
    rw [hpow] at hs hm hu ⊢
    linarith
  · have hm := min_le_left ((1-q^T)^2*(1-binaryEntropy (3/4)))
      (((2*q-q^2)^T-(q^2)^T)/4)
    have hu := mul_nonneg hc hp.le
    have he' := mul_le_mul_of_nonneg_left (entropy_decreases ha hh) (sq_nonneg (1-q^T))
    rw [hpow] at hs hm hu ⊢
    linarith

theorem two_strict (T : ℕ) (hT : 0 < T) :
    (traceDMC q hq.le hq'.le T 2).capacity / 2 < 1-q^T := by
  apply (two_gap_strong q hq hq' T hT).trans_lt
  have hs := sub_pos.mpr (pow_lt_one₀ hq.le hq' hT.ne')
  have he := sub_pos.mpr entropy_three_quarters
  have hp : 0 < (2*q-q^2)^T-(q^2)^T :=
    sub_pos.mpr (pow_lt_pow_left₀ (by nlinarith) (sq_nonneg _) hT.ne')
  exact sub_lt_self _ (half_pos (lt_min (by positivity) (by positivity)))

theorem two_gap (T : ℕ) (hT : 2 ≤ T) :
    0 < mixedMass q T ∧ traceCapacity q hq.le hq'.le T ≤
      (1-q^T) - min ((1-q^T)^2*(1-binaryEntropy (3/4))) (mixedMass q T/4)/2 := by
  refine ⟨mixedTraceMass_pos hq hq' hT, (two_capacity q hq.le hq'.le T).1.trans
    ((two_gap_strong q hq hq' T (by omega)).trans ?_)⟩
  have hp : (q^2)^T ≤ q^T := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
  unfold mixedMass
  rw [pow_mul]
  gcongr
  linarith

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``mergeLoss_upper_step,``mergeLoss_bounds,``singleton_bounds,
      ``two_gap_strong,``two_strict,``two_gap] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
