import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateBinary

/-! A scalar rational witness simultaneously certifies feasibility
and upper bounds on both coupling minima. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
open Real

structure Witness where
  bias : ℚ
  u : ℚ
  pos : ℚ
  neg : ℚ
  t : ℚ
  eqY : Binary
  eqPos : Binary
  eqNeg : Binary
  neY : Binary
  nePos : Binary
  neNeg : Binary

namespace Witness

variable (w : Witness)

def feasible : Bool :=
  decide (0 ≤ w.bias ∧ w.bias < 1 ∧ 0 ≤ w.u ∧ w.u ≤ 1 ∧
    -1 ≤ w.pos ∧ w.pos ≤ 1 ∧ -1 ≤ w.neg ∧ w.neg ≤ 1 ∧
    w.u*w.pos+(1-w.u)*w.neg = w.bias ∧
    w.u*|w.pos|+(1-w.u)*|w.neg| ≤ (1+w.bias^2)/2 ∧ |w.t| ≤ (1-w.bias^2)/2)

def check (p q : ℚ) : Bool :=
  w.feasible && w.eqY.check w.u (1-p) &&
    w.eqPos.check ((1+w.pos)/2) (1-q) && w.eqNeg.check ((1+w.neg)/2) q &&
    w.neY.check (1/2) (1-p) && w.nePos.check ((1+(w.bias+w.t))/2) (1-q) &&
    w.neNeg.check ((1+(w.bias-w.t))/2) q

def agree : ℚ :=
  w.eqY.cost w.u + w.u*w.eqPos.cost ((1+w.pos)/2) +
    (1-w.u)*w.eqNeg.cost ((1+w.neg)/2)

def disagree : ℚ :=
  w.neY.cost (1/2) + (w.nePos.cost ((1+(w.bias+w.t))/2) +
    w.neNeg.cost ((1+(w.bias-w.t))/2))/2

def cost (f : ℚ) := (1-f)*w.agree + f*w.disagree

theorem admissible (h : w.feasible = true) :
    (w.bias:ℝ) ∈ Set.Ico (0:ℝ) 1 ∧ ((w.u:ℝ),(w.pos:ℝ),(w.neg:ℝ)) ∈ agreeSet w.bias ∧
      |(w.t:ℝ)| ≤ (1-(w.bias:ℝ)^2)/2 := by
  simp only [feasible,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h
  refine ⟨⟨?_,?_⟩,⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,?_,?_⟩,?_⟩ <;>
    try simp only [Set.mem_setOf_eq]
  all_goals norm_cast <;> assumption

theorem objectives {p q : ℚ} (h : w.check p q = true) :
    w.feasible = true ∧
    agreeObj p (1-2*(q:ℝ)) (w.u,w.pos,w.neg) ≤ (w.agree:ℝ) ∧
    disagreeObj p (1-2*(q:ℝ)) w.bias w.t ≤ (w.disagree:ℝ) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have a := Binary.bound h₁
  have b := Binary.bound h₂
  have c := Binary.bound h₃
  have d := Binary.bound h₄
  have e := Binary.bound h₅
  have f := Binary.bound h₆
  have hu : 0 ≤ (w.u:ℝ) ∧ (w.u:ℝ) ≤ 1 := (w.admissible h₀).2.1.1.1
  refine ⟨h₀,?_⟩
  simp only [agreeObj,disagreeObj,biasCost,agree,disagree,
    show (1+(1-2*(q:ℝ)))/2=1-q by ring,show (1+ -(1-2*(q:ℝ)))/2=q by ring]
  push_cast at a b c d e f ⊢
  exact ⟨add_le_add (add_le_add a (mul_le_mul_of_nonneg_left b hu.1))
    (mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hu.2)),
    add_le_add d (div_le_div_of_nonneg_right (add_le_add e f) (by norm_num))⟩

end Witness
open Lean Elab Command in
run_cmd do
  for result in #[``Witness.admissible,``Witness.objectives] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
