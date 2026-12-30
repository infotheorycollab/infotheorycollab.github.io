import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunCylinders

/-! Split the reverse entropy increment at the first change of symbol. Scaling all three cylinder probabilities cancels the common continuation entropy. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

def cost (X : StationaryLaw) (w : List Bool) :=
  negMulLog (X.prob (false::w)) + negMulLog (X.prob (true::w)) - negMulLog (X.prob w)

def decision (p : RunLaw) (k : ℕ) :=
  negMulLog (p.mass k) + negMulLog (p.tail (k+1)) - negMulLog (p.tail k)

theorem decision_cost (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    cost X (runPrefix a k ++ ((!a)::w)) =
      decision p k * X.prob (runPrefix a 0 ++ ((!a)::w)) := by
  obtain ⟨f,hf,he⟩ := h.factor
  rw [cost,decision,he a 0 w,p.tail_zero,one_mul]
  have ht := he a (k+1) w
  rw [runPrefix_step,List.cons_append] at ht
  have hzero := (X.consistent.2 (runPrefix a k ++ ((!a)::w))).1
  rw [he a k w,p.tail_step k,add_mul] at hzero
  have hz : X.prob ((!a)::(runPrefix a k ++ ((!a)::w))) =
      p.mass k * (f (!a) w/(2*μ)) := by
    cases a <;> simp only [Bool.not_false,Bool.not_true] at * <;> linarith
  have hb := he a k w
  cases a <;> simp only [Bool.not_false,Bool.not_true] at * <;>
    rw [hz,ht,hb,negMulLog_mul,negMulLog_mul,negMulLog_mul,p.tail_step k] <;> ring

theorem decision_sum (h : Residual X p μ) (a : Bool) (k n : ℕ) :
    (∑ x : Word n, cost X (runPrefix a k ++ ((!a)::List.ofFn x))) =
      decision p k / (2*μ) := by
  simp_rw [decision_cost h,← mul_sum]
  have he := X.marginal_right n (runPrefix a 0 ++ [!a])
  rw [h.first,p.tail_zero] at he
  simp only [List.append_assoc,List.singleton_append] at he
  rw [he,← mul_div_assoc,mul_one]

theorem cost_sum (X : StationaryLaw) (n : ℕ) :
    X.H (n+1) - X.H n = ∑ x : Word n, cost X (List.ofFn x) := by
  rw [StationaryLaw.H,StationaryLaw.H,sum_cons n (fun w => -(X.prob w * log (X.prob w)))]
  simp only [cost,negMulLog_eq_neg,sum_sub_distrib]

open Lean in
run_cmd do
  for nm in #[``decision_cost,``decision_sum,``cost_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
