import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TwoBinomial

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge
noncomputable section

def opposite (b : Bool) := word b (!b)
def oppositePair : Unit × Bool ↪ TwoWord :=
  ⟨fun z => opposite z.2, by
    rintro ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩ h
    have h' : a=b := congrFun h 0
    rw [h']⟩

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)

theorem opposite_info (T : ℕ) (P : ProbDist Bool) :
    (rowChannel (traceDMC q hq hq' T 2) opposite).mutualInfo P =
      (1 - (2*q-q^2)^T) * shannonEntropy P := by
  let W := traceDMC q hq hq' T 2
  let B := rowChannel W opposite
  have h (t : ℕ) : totalLoss q hq hq' t 0 (P.pmf false) (P.pmf true) 0 =
      (2*q-q^2)^t * shannonEntropy P := by
    induction t with
    | zero =>
      have hs := P.sum_one
      rw [Fintype.sum_bool,add_comm] at hs
      rw [totalLoss_zero,loss,shannonEntropy,Fintype.sum_bool,zero_add,add_zero,hs,
        show negPLogP 1 = 0 by simp [negPLogP,log2],negPLogP_zero]
      ring
    | succ t ih =>
      rw [totalLoss_step q hq hq' t le_rfl (P.nonneg _) (P.nonneg _) le_rfl,
        mul_zero,ih,pow_succ]
      ring
  change mutualInfo (B.joint P) = _
  rw [mutualInfo,Known.shannonEntropy_joint_fst,
    show ∀ x y z : ℝ, x + y - z = x - (z-y) by intros; ring,
    sub_mul,one_mul,← h T]
  congr 1
  rw [shannonEntropy,shannonEntropy,Fintype.sum_prod_type,Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ x, negPLogP (P.pmf x * B.trans x y)) -
    negPLogP (∑ x, P.pmf x * B.trans x y) = _
  rw [Fintype.sum_bool,Fintype.sum_bool,add_comm (negPLogP _),add_comm (P.pmf true * _)]
  simp only [loss,zero_mul,negPLogP_zero,zero_add,add_zero]
  rfl

theorem opposite_capacity (T : ℕ) :
    (rowChannel (traceDMC q hq hq' T 2) opposite).capacity = 1 - (2*q-q^2)^T := by
  have hl : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  apply Known.capacity_eq_of_le_of_eq _ _ ProbDist.uniform
  · rw [opposite_info,Known.shannonEntropy_uniform,Fintype.card_bool,Nat.cast_ofNat,hl,mul_one]
  · intro P
    rw [opposite_info]
    have he := shannonEntropy_le_log2_card P
    rw [Fintype.card_bool,Nat.cast_ofNat,hl] at he
    exact mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ (by nlinarith) (by nlinarith))) he

def pairUpper (x : ℝ) := 1 + log2 (1 - (1 - (2:ℝ)^(-x))/2) / 2

theorem two_pair_bound (T : ℕ) :
    traceCapacity q hq hq' T ≤ (traceDMC q hq hq' T 2).capacity / 2 ∧
    (traceDMC q hq hq' T 2).capacity / 2 ≤ pairUpper ((2*q-q^2)^T) := by
  obtain ⟨h₁,h₂,_⟩ := trace_pair_deficit q hq hq' T (by decide : 0 < 2) oppositePair
  rw [Fintype.sum_unique] at h₂
  change _ ≤ 1 + log2 (1 - (2 - (2:ℝ) ^
    (rowChannel (traceDMC q hq hq' T 2) opposite).capacity) / 2^2) / (↑(2:ℕ):ℝ) at h₂
  rw [opposite_capacity,sub_eq_add_neg 1 ((2*q-q^2)^T),Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_one] at h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  refine ⟨h₁,h₂.trans_eq ?_⟩
  unfold pairUpper
  congr 3
  ring

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``opposite_info,``opposite_capacity,``two_pair_bound] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
